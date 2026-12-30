import Progred.PortableProjection

/-! Focused candidate acceptance used by the existing actual native
computed-projection authoring replay. The first fixture is not generated
by a test builder: it is the live graph the editor just authored. The
second, explicitly synthetic derivative swaps one real source subterm
for a composed helper/let/conditional and checks both native backends. -/

namespace Spike.PortableProjectionCheck

open Progred

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def getResult {α : Type} : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError e)

private def failed {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

private def requireSome {α : Type} (v : Option α) (message : String) : IO α :=
  match v with
  | some a => pure a
  | none => throw (IO.userError message)

private def invoke (id : CellId) (args : List Value) : IO Value := do
  let f ← requireSome (Builtin.function? id) "Test fixture builtin missing"
  check (f.params.length == args.length) "Test fixture wrong builtin arity"
  return Value.ofKind Kinds.call ((Kinds.function,.cell id) :: (f.params.map Prod.fst).zip args)

private def natId := cell! "8be94c0287981cd16f6d25f77b85e93c"
private def addId := cell! "6f49af7620696d771b7a9d00550795aa"
private def lessId := cell! "52f0e07d1cfc16566cca1312eea62a61"
private def ifId := cell! "640c5b08f987c238366e77fee5743ebb"
private def applyId := cell! "0a9476d5a650dcefa2fff41d0cd05fa6"
private def rangeId := cell! "9111cd7fd2e79bff65af8a17bd502b43"

private def expected (minutes : CellId) (n : Nat) : Value :=
  Progred.Prelude.column [Progred.Prelude.part minutes.hex,
    Progred.Prelude.faint "Total including 5 min buffer", Progred.Prelude.words (toString n)]

/-- Each source is decoded once into the candidate typed representation.
Exact Value parity is checked independently against stock Skinny lowering
and candidate native lowering. The metered evaluation has no compiler
effect; native execution here is only the explicit parity oracle. -/
private unsafe def compareBackends (rt : Run.Runtime) (doc : Document)
    (kind fn minutes : CellId) (records : List (Value × Nat)) :
    IO PortableProjection.Plan := do
  let plan ← getResult (PortableProjection.decodeProjection doc kind)
  let (commands,term) ← getResult plan.nativeSyntax
  let .ok lowered ← rt.function commands term |
    throw (IO.userError "Candidate typed native lowering rejected")
  -- Use the ordinary projection API, not an independently recoded oracle.
  let .ok (originalCommands,originalTerm) := Skinny.function doc Builtin.library (.cell fn) |
    throw (IO.userError "Ordinary Skinny projection rejected")
  let .ok original ← rt.function originalCommands originalTerm |
    throw (IO.userError "Ordinary Skinny projection native execution rejected")
  for (record,n) in records do
    let computed ← getResult (plan.evaluate record)
    check (computed == expected minutes n && lowered record == computed && original record == computed &&
      (Node.read computed).isSome)
      s!"Portable typed IR, bounded evaluation and ordinary native result differ ({n})"
  return plan

private def changedSource (doc : Document) (fn : CellId) (source : Value)
    (path : TreePath) (replacement : Value) : IO Document := do
  let next ← requireSome (source.set path replacement) "Actual authored source path no longer exists"
  return {doc with cells := doc.cells.insert fn next}

unsafe def checkActual (rt : Run.Runtime) (doc : Document)
    (kind fn binder minutes : CellId) (addPath countPath fieldPath partPath : TreePath)
    (left right : Value) : IO Unit := do
  check PortableProjection.contractsConsistent "Portable primitive registry drifted from actual Builtin"
  check (left.field? minutes == some (.u64 30) && right.field? minutes == some (.u64 45))
    "Portable acceptance must receive the actual independently edited records"
  let source ← requireSome (doc.definition? fn) "Actual native lambda missing"
  let count ← requireSome (source.at? countPath) "Actual native count expression missing"
  let field ← requireSome (source.at? fieldPath) "Actual native field expression missing"
  let plan ← compareBackends rt doc kind fn minutes [(left,35),(right,50)]
  let helper ← CellId.new
  let param ← CellId.new
  let adjusted ← CellId.new
  let unknown ← CellId.new
  let fresh := [helper,param,adjusted,unknown]
  check (fresh.eraseDups == fresh && fresh.all (fun id => (doc.definition? id).isNone &&
    !(Builtin.library.any (fun p => p.1 == id)))) "Test's new cells must be genuinely fresh"

  -- An acyclic named helper composed from the same actual graph language:
  -- n : Nat ↦ let adjusted := n + 7; if n < 40 then adjusted else adjusted + 1.
  let rhs ← invoke addId [.cell param,.u64 7]
  let compareN ← invoke lessId [.cell param,.u64 40]
  let extra ← invoke addId [.cell adjusted,.u64 1]
  let conditional ← invoke ifId [compareN,.cell adjusted,extra]
  let letBody := Value.ofKind Kinds.let_ [
    (Kinds.binding,.cell adjusted),(Kinds.value,rhs),(Kinds.body,conditional)]
  let helperSource := Value.ofKind Kinds.lambda [
    (Kinds.name,.text "buffer"),(Kinds.params,Value.listOf [.cell param]),
    (Kinds.returns,.cell natId),(Kinds.body,letBody)]
  let paramSource : Value := .record (Ordered.ofList [(Kinds.name,.text "n"),(Kinds.type_,.cell natId)])
  let adjustedSource : Value := .record (Ordered.ofList [(Kinds.name,.text "adjusted"),(Kinds.type_,.cell natId)])
  let helperDoc := {doc with cells := ((doc.cells.insert helper helperSource).insert param paramSource).insert adjusted adjustedSource}
  let directCall := Value.ofKind Kinds.call [(Kinds.function,.cell helper),(param,count)]
  let composed ← changedSource helperDoc fn source addPath directCall
  let _ ← compareBackends rt composed kind fn minutes [(left,37),(right,53)]
  let explicitApply ← invoke applyId [.cell helper,count]
  let applied ← changedSource helperDoc fn source addPath explicitApply
  let _ ← compareBackends rt applied kind fn minutes [(left,37),(right,53)]
  check (doc.definition? fn == some source && (doc.definition? helper).isNone)
    "Synthetic helper parity must not mutate the real editor graph"

  IO.println "Portable candidate positive parity passed: actual native graph, direct named helper and explicit application"
  let refuse (name : String) (candidate : Document) : IO Unit := do
    match PortableProjection.decodeProjection candidate kind with
    | .error reason => IO.println s!"Portable rejection {name}: {reason}"
    | .ok accepted =>
      let detail := match accepted.evaluate left with
        | .error reason => "bounded runtime rejected it: " ++ reason
        | .ok _ => "bounded runtime returned a layout"
      throw (IO.userError s!"Unsupported graph unexpectedly became portable ({name}); {detail}")
  let wrongType ← changedSource doc fn source addPath (.text "Not Nat")
  refuse "wrong typed primitive argument" wrongType
  let wrongVariable ← changedSource doc fn source addPath (.cell binder)
  refuse "wrong typed lexical variable" wrongVariable
  let wrongReturn ← changedSource doc fn source [.key Kinds.body] (.text "Not Value")
  refuse "wrong typed projection result" wrongReturn
  let wrongList ← invoke Builtin.Layout.column [Value.listOf [.text "Not Value"]]
  let wrongListDoc ← changedSource doc fn source [.key Kinds.body] wrongList
  refuse "wrong typed list item" wrongListDoc
  let wrongHelper ← requireSome (helperSource.set [.key Kinds.body] (.text "Not Nat")) "Wrong helper result fixture"
  refuse "wrong typed helper result" {composed with cells := composed.cells.insert helper wrongHelper}
  let wrongCondition ← invoke ifId [compareN,.cell adjusted,.text "Not Nat"]
  let wrongBranch ← requireSome (helperSource.set [.key Kinds.body,.key Kinds.body] wrongCondition) "Wrong branch fixture"
  refuse "wrong typed conditional branch" {composed with cells := composed.cells.insert helper wrongBranch}
  let wrongBinding ← requireSome (helperSource.set [.key Kinds.body,.key Kinds.value] (.text "Not Nat")) "Wrong let fixture"
  refuse "wrong typed let binding" {composed with cells := composed.cells.insert helper wrongBinding}
  let wrongLabel ← changedSource doc fn source partPath (.cell unknown)
  refuse "undeclared label" wrongLabel
  refuse "missing binder" {doc with cells := doc.cells.erase binder}
  let missingArg ← changedSource helperDoc fn source addPath
    (Value.ofKind Kinds.call [(Kinds.function,.cell helper)])
  refuse "missing helper argument" missingArg
  let selfCall := Value.ofKind Kinds.call [(Kinds.function,.cell helper),(param,.cell param)]
  let recursiveSource ← requireSome (helperSource.set [.key Kinds.body] selfCall) "Recursive test fixture"
  refuse "recursive helper" {composed with cells := composed.cells.insert helper recursiveSource}
  refuse "shadowed builtin" {doc with cells := doc.cells.insert Builtin.Layout.column (Builtin.kind "shadow" [])}
  let unboundedRange ← invoke rangeId [.u64 1000000]
  let unbounded ← changedSource doc fn source addPath unboundedRange
  refuse "unsupported unbounded range" unbounded
  let shortPlan := {plan with limits := {plan.limits with evalWork := 1}}
  let smallNatPlan := {plan with limits := {plan.limits with maxNat := 40}}
  check (failed (PortableProjection.decodeProjection doc kind {decodeWork := 1}) &&
    failed (PortableProjection.decodeProjection doc kind {depth := 2}) &&
    failed (shortPlan.evaluate left) &&
    failed (smallNatPlan.evaluate right))
    "Portable decoding/evaluation work, structural depth and numeric bound must fail explicitly"
  check (failed (plan.evaluate (.record .nil))) "Portable evaluation must not use the wrong record kind"
  let large ← requireSome (right.set [.key minutes] (.text (String.ofList (List.replicate 160000 'x'))))
    "Resource test record"
  check (failed (plan.evaluate large)) "Input bytes must consume the same bounded evaluation budget"

  -- Returning a Value from the consumer is not permission to interpret it
  -- as an arbitrary layout. Even a real static Node cannot target some
  -- undeclared field or inject a new kind of control through data.
  let rawLayoutDoc ← changedSource doc fn source [.key Kinds.body] field
  let rawPlan ← getResult (PortableProjection.decodeProjection rawLayoutDoc kind)
  let injected := Progred.Prelude.part unknown.hex
  let injectedRecord ← requireSome (left.set [.key minutes] injected) "Output guard test record"
  check ((Node.read injected).isSome && failed (rawPlan.evaluate injectedRecord))
    "A consumer data value cannot smuggle an undeclared editable part"
  let drawing := Value.ofKind Kinds.call [
    (Kinds.function,.cell Builtin.Layout.drawing),
    (Builtin.Layout.drawingWidth,.u64 1),(Builtin.Layout.drawingHeight,.u64 1),
    (Builtin.Layout.drawingShapes,Value.listOf [])]
  let drawingRecord ← requireSome (left.set [.key minutes] drawing) "Output drawing injection fixture"
  check ((Node.read drawing).isSome && failed (rawPlan.evaluate drawingRecord))
    "A consumer value cannot introduce an unmetered drawing/control"
  check (failed (rawPlan.evaluate left))
    "A non-layout Value cannot be displayed as a portable layout"
  IO.println "Portable projection phase 1: actual native graph, exact shared IR/native and bounded output, acyclic helper/let/application/conditional, stable identities, unsupported/recursive/arity/type/label/shadow and resource/output guards passed"

end Spike.PortableProjectionCheck
