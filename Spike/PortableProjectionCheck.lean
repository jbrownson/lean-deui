import Progred.PortableProjection
import Progred.PortableOwnership
import Progred.LibraryAttach
import Progred.GraphClosure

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
private def equalsId := cell! "5a3d7f2620768e2f4091ea5a3c5945b9"
private def notId := cell! "7cdb7721dd7cdab5a936c6c7f3f48f3e"
private def showId := cell! "c8347cfca879562783d426f91328b1b8"
private def countId := cell! "a8e0ae90f569e8485cf51e759233a475"
private def contentId := cell! "1f69ef36f064749137baf0e16c170696"
private def hasFieldId := cell! "924634389f1d340bd74978caba8585e2"
private def elementsId := cell! "c61b2a9658bc2efe71baaf6fa617adec"
private def lengthId := cell! "9ce08ff224e0b963a8b060cd1258c5d5"

private def rejectedFor {α : Type} (result : Except String α) (part : String) : Bool :=
  match result with
  | .ok _ => false
  | .error reason => reason.contains part

private def expected (minutes : CellId) (n : Nat) : Value :=
  Progred.Prelude.column [Progred.Prelude.part minutes.hex,
    Progred.Prelude.faint "Total including 5 min buffer", Progred.Prelude.words (toString n)]

/-- Each source is decoded once into the candidate typed representation.
Exact Value parity is checked independently against stock Skinny lowering
and candidate native lowering. The metered evaluation has no compiler
effect; native execution here is only the explicit parity oracle. -/
private unsafe def compareValues (rt : Run.Runtime) (doc : Document)
    (kind fn : CellId) (records : List (Value × Value)) (limits : PortableProjection.Limits := {}) :
    IO (PortableProjection.Plan × PortableProjection.BatchResult) := do
  let plan ← getResult (PortableProjection.decodeProjection doc kind limits)
  let (commands,term) ← getResult plan.nativeSyntax
  let .ok lowered ← rt.function commands term |
    throw (IO.userError "Candidate typed native lowering rejected")
  -- Use the ordinary projection API, not an independently recoded oracle.
  let .ok (originalCommands,originalTerm) := Skinny.function doc Builtin.library (.cell fn) |
    throw (IO.userError "Ordinary Skinny projection rejected")
  let .ok original ← rt.function originalCommands originalTerm |
    throw (IO.userError "Ordinary Skinny projection native execution rejected")
  let batch ← getResult (plan.evaluateBatch (records.map Prod.fst))
  check (batch.records == records.length && batch.values.length == records.length &&
    decide (batch.decodeWork ≤ limits.decodeWork ∧ batch.evalWork ≤ limits.evalWork ∧
      batch.totalWork ≤ limits.batchWork))
    "Portable ordered batch receipt exceeds bounded request"
  for ((record,want),computed) in records.zip batch.values do
    check (computed == want && lowered record == computed && original record == computed &&
      (Node.read computed).isSome)
      "Portable typed IR, bounded evaluation and ordinary native result differ"
  return (plan,batch)

private unsafe def compareBackends (rt : Run.Runtime) (doc : Document)
    (kind fn minutes : CellId) (records : List (Value × Nat)) :
    IO PortableProjection.Plan := do
  let (plan,_) ← compareValues rt doc kind fn (records.map fun (record,n) => (record,expected minutes n))
  return plan

private def changedSource (doc : Document) (fn : CellId) (source : Value)
    (path : TreePath) (replacement : Value) : IO Document := do
  let next ← requireSome (source.set path replacement) "Actual authored source path no longer exists"
  return {doc with cells := doc.cells.insert fn next}

/-- Additional independent representative cases for every previously
unexercised primitive contract. Use actual authored kind/binder/field
identities, and derived in-memory source/input variants; no document
mutation or new live editor claims. -/
private unsafe def checkAllContracts (rt : Run.Runtime) (doc : Document)
    (kind fn binder minutes gear stop : CellId) (source left right : Value) : IO Unit := do
  let a := [Progred.Prelude.words "α",Progred.Prelude.faint "β",Progred.Prelude.words "α"]
  let b := [Progred.Prelude.faint "zeta",Progred.Prelude.words "omega"]
  let rec1 ← requireSome (left.set [.key gear] (Value.listOf a)) "Portable ordered-list fixture"
  let rec1 ← requireSome (rec1.set [.key stop] (.text "Café ∑")) "Portable Unicode content fixture"
  let rec2 ← requireSome (right.set [.key gear] (Value.listOf b)) "Portable second list fixture"
  let rec2 ← requireSome (rec2.without [.key stop]) "Portable absent content fixture"
  let rec3 ← requireSome (rec2.without [.key gear]) "Portable absent elements fixture"
  let rec3 ← requireSome (rec3.set [.key stop] (.u64 7)) "Portable non-text content fixture"
  let rec3 ← requireSome (rec3.set [.key minutes] (.f64 30.0)) "Portable machine-number fixture"
  let rec4 ← requireSome (rec3.without [.key minutes]) "Portable absent count fixture"
  let rec5 ← requireSome (rec3.set [.key minutes] (.text "not a number")) "Portable wrong count input fixture"
  let words := Progred.Prelude.words
  let fieldMinutes ← invoke Builtin.Layout.field [.cell binder,.cell minutes]
  let fieldStop ← invoke Builtin.Layout.field [.cell binder,.cell stop]
  let fieldGear ← invoke Builtin.Layout.field [.cell binder,.cell gear]
  let count ← invoke countId [fieldMinutes]
  let equals ← invoke equalsId [count,.u64 30]
  let eqText ← invoke ifId [equals,.text "equal",.text "different"]
  let equalsBody ← invoke Builtin.Layout.words [eqText]
  let has ← invoke hasFieldId [.cell binder,.cell stop]
  let presentText ← invoke ifId [has,.text "present",.text "missing"]
  let hasBody ← invoke Builtin.Layout.words [presentText]
  let inverse ← invoke notId [has]
  let inverseText ← invoke ifId [inverse,.text "missing",.text "present"]
  let notBody ← invoke Builtin.Layout.words [inverseText]
  let firstClassNot ← invoke applyId [.cell notId,has]
  let firstClassText ← invoke ifId [firstClassNot,.text "missing",.text "present"]
  let firstClassBody ← invoke Builtin.Layout.words [firstClassText]
  let content ← invoke contentId [fieldStop]
  let contentBody ← invoke Builtin.Layout.words [content]
  let elements ← invoke elementsId [fieldGear]
  let elementBody ← invoke Builtin.Layout.column [elements]
  let length ← invoke lengthId [elements]
  let lengthBody ← invoke Builtin.Layout.words [(← invoke showId [length])]
  let countBody ← invoke Builtin.Layout.words [(← invoke showId [count])]
  let addBody ← invoke Builtin.Layout.words [(← invoke showId [(← invoke addId [count,.u64 0])])]
  let rowA ← invoke Builtin.Layout.words [.text "row"]
  let rowB ← invoke Builtin.Layout.part [.cell minutes]
  let rowC ← invoke Builtin.Layout.faint [.text "row detail"]
  let rowBody ← invoke Builtin.Layout.row [Value.listOf [rowA,rowB,rowC]]
  let indentBody ← invoke Builtin.Layout.indent [rowA]
  let centerBody ← invoke Builtin.Layout.center [rowA]
  let borderBody ← invoke Builtin.Layout.border [rowA]
  let probe (name : String) (body : Value) (cases : List (Value × Value)) : IO Unit := do
    let variant ← changedSource doc fn source [.key Kinds.body] body
    try
      let _ ← compareValues rt variant kind fn cases
      IO.println s!"Portable contract parity {name}: {cases.length} exact original/native/bounded cases"
    catch error =>
      throw (IO.userError s!"Portable contract {name}: {error}")
  probe "equalsNat" equalsBody [(rec1,words "equal"),(rec2,words "different"),(rec3,words "equal"),(rec4,words "different")]
  probe "hasField" hasBody [(rec1,words "present"),(rec2,words "missing"),(rec3,words "present")]
  probe "notBool" notBody [(rec1,words "present"),(rec2,words "missing"),(rec3,words "present")]
  probe "first-class notBool" firstClassBody [(rec1,words "present"),(rec2,words "missing")]
  probe "content" contentBody [(rec1,words "Café ∑"),(rec2,words ""),(rec3,words "")]
  probe "elements ordered repeated/missing" elementBody
    [(rec1,Progred.Prelude.column a),(rec2,Progred.Prelude.column b),(rec3,Progred.Prelude.column [])]
  probe "lengthValues" lengthBody [(rec1,words "3"),(rec2,words "2"),(rec3,words "0")]
  probe "count/showNat" countBody [(rec1,words "30"),(rec2,words "45"),(rec3,words "30"),(rec4,words "0"),(rec5,words "0")]
  probe "addNat" addBody [(rec1,words "30"),(rec4,words "0"),(rec5,words "0")]
  probe "row" rowBody [(rec1,Progred.Prelude.row [words "row",Progred.Prelude.part minutes.hex,Progred.Prelude.faint "row detail"])]
  probe "indent" indentBody [(rec1,Progred.Prelude.indent (words "row"))]
  probe "center" centerBody [(rec1,Progred.Prelude.center (words "row"))]
  probe "border" borderBody [(rec1,Progred.Prelude.border (words "row"))]
  let originalCovered := [addId,lessId,showId,Builtin.Layout.field,Builtin.Layout.part,countId,
    Builtin.Layout.column,Builtin.Layout.words,Builtin.Layout.faint]
  let addedCovered := [equalsId,notId,contentId,hasFieldId,elementsId,lengthId,
    Builtin.Layout.row,Builtin.Layout.indent,Builtin.Layout.center,Builtin.Layout.border]
  let covered := originalCovered ++ addedCovered
  check (covered.eraseDups == covered && covered.length == PortableProjection.primitives.length &&
    PortableProjection.primitives.all (fun p => covered.contains p.contract.id))
    "Primitive parity fixture coverage no longer matches all portable contracts"

  let contentDoc ← changedSource doc fn source [.key Kinds.body] contentBody
  let contentPlan ← getResult (PortableProjection.decodeProjection contentDoc kind {maxTextBytes := 16})
  let longText ← requireSome (rec1.set [.key stop] (.text (String.ofList (List.replicate 17 'x'))))
    "Portable oversized text fixture"
  check (rejectedFor (contentPlan.evaluate longText) "text size bound")
    "Content bytes must be checked before creating output text"
  let elementsDoc ← changedSource doc fn source [.key Kinds.body] elementBody
  let elementsPlan ← getResult (PortableProjection.decodeProjection elementsDoc kind {maxListEntries := 2})
  check (rejectedFor (elementsPlan.evaluate rec1) "list entry bound")
    "List elements must be bounded before materializing the output list"
  IO.println "Portable phase 2 all 19 primitive contracts: independent original/native/bounded exact representative cases, including ordered duplicates, absent fields, machine number and text defaults passed"

/-- One verified graph decode, a shared bounded closure/pass, ordered
atomic results and auditable receipts. Tests deliberately set limits
through a fresh checked decode, not by modifying a plan. -/
private def checkBatch (doc : Document) (kind minutes : CellId)
    (plan : PortableProjection.Plan) (left right : Value) : IO Unit := do
  let batch ← getResult (plan.evaluateBatch [left,right])
  let want := [expected minutes 35,expected minutes 50]
  check (batch.values == want && batch.records == 2 &&
    decide (0 < batch.decodeWork ∧ 0 < batch.evalWork ∧ batch.totalWork ≤ 300000))
    "Portable batch must preserve order and report shared positive work"
  let singleLeft ← getResult (plan.evaluate left)
  let singleRight ← getResult (plan.evaluate right)
  check ([singleLeft,singleRight] == want) "Singleton API disagrees with ordered batch"
  let reversed ← getResult (plan.evaluateBatch [right,left])
  check (reversed.values == want.reverse) "Portable batch changed input order"
  let repeated ← getResult (plan.evaluateBatch [left,left,right])
  check (repeated.values == [singleLeft,singleLeft,singleRight] && repeated.records == 3)
    "Portable batch silently deduplicated equal records"
  let empty ← getResult (plan.evaluateBatch [])
  check (empty.records == 0 && empty.values.isEmpty && empty.evalWork == 0 &&
    empty.decodeWork == batch.decodeWork) "Portable empty batch still consumed record evaluation work"
  let exact ← getResult (PortableProjection.decodeProjection doc kind {batchWork := batch.totalWork})
  let exactBatch ← getResult (exact.evaluateBatch [left,right])
  check (exactBatch.values == want && exactBatch.totalWork == batch.totalWork)
    "Portable aggregate budget did not permit exact-fit identical work"
  let tight ← getResult (PortableProjection.decodeProjection doc kind {batchWork := batch.totalWork-1})
  let tightLeft ← getResult (tight.evaluate left)
  let tightRight ← getResult (tight.evaluate right)
  check (tightLeft == singleLeft && tightRight == singleRight && failed (tight.evaluateBatch [left,right]))
    "One shared aggregate budget must fail a two-record batch that each record separately fits"
  let evalTight ← getResult (PortableProjection.decodeProjection doc kind {evalWork := batch.evalWork-1})
  check (failed (evalTight.evaluateBatch [left,right])) "Evaluation budget reset per record"
  let decodeExact ← getResult (PortableProjection.decodeProjection doc kind {decodeWork := batch.decodeWork})
  let decodeBatch ← getResult (decodeExact.evaluateBatch [left,right])
  check (decodeBatch.values == want && decodeBatch.decodeWork == batch.decodeWork &&
    failed (PortableProjection.decodeProjection doc kind {decodeWork := batch.decodeWork-1}))
    "Decode accounting did not enforce the exact source-work boundary"
  let singleOnly ← getResult (PortableProjection.decodeProjection doc kind {maxRecords := 1})
  check (failed (singleOnly.evaluateBatch [left,right]) &&
    rejectedFor (plan.evaluateBatch (List.replicate 65 left)) "batch record bound")
    "Portable batch record count must be capped before traversal"
  check (failed (plan.evaluateBatch [left,.record .nil])) "Portable batch published a partial prefix"
  let after ← getResult (plan.evaluateBatch [left,right])
  check (after.values == want && after.totalWork == batch.totalWork)
    "Failed immutable batch changed subsequent answers"
  let invalid : List PortableProjection.Limits := [
    {depth := 129},{decodeWork := 150001},{evalWork := 150001},{batchWork := 300001},
    {maxRecords := 65},{maxListEntries := 1025},{maxTextBytes := 16385},{maxNat := 2^128+1}]
  for limits in invalid do
    check (rejectedFor (PortableProjection.decodeProjection doc kind limits) "fixed host profile")
      "Host-facing caller bypassed a hard cap"
  IO.println s!"Portable phase 2 shared ordered batch: decode {batch.decodeWork}, eval {batch.evalWork}, total {batch.totalWork} work units; exact-fit, one-less, count, cap and atomic guards passed"

/-- The actual source graph remains the fixture, but mark and invalid
source variants here are deliberately synthetic. Verify ownership and
native conversion guards first, before exposing the local profile or
altering the ordinary editor's job scheduler. -/
private unsafe def checkOwnership (rt : Run.Runtime) (doc : Document)
    (kind fn binder minutes gear stop : CellId) (source left right : Value) : IO Unit := do
  let definition ← requireSome (doc.definition? kind) "Portable ownership kind definition missing"
  let marked ← requireSome (definition.set [.key Kinds.projectionProfile] (.cell Kinds.portableProjectionV1))
    "Portable ownership synthetic marker"
  let markedDoc := {doc with cells := doc.cells.insert kind marked}
  let scope := PortableOwnership.classify markedDoc Builtin.library
  let owned ← requireSome (scope.snapshot? kind) "Portable ownership snapshot missing"
  check (scope.hasProfiles && scope.problem.isNone && owned.problem.isNone &&
    owned.profile == .cell Kinds.portableProjectionV1 &&
    owned.source.root.isNone &&
    owned.source.cells.toList == (Model.reach markedDoc [kind]).toList &&
    [kind,fn,binder,minutes,gear,stop].all scope.owns)
    "Portable owner must include exact existing reachable cells, not just successfully decoded syntax"
  let plan ← getResult (PortableProjection.decodeProjection owned.source kind)
  let batch ← getResult (plan.evaluateBatch [left,right])
  check (batch.values == [expected minutes 35,expected minutes 50])
    "Checked plan from exact owned source must not use the ambient document"
  let blockedNative {α : Type} (r : Except Skinny.Failure α) : Bool :=
    match r with
    | .error reason => reason.message.contains "portable-owned cell"
    | .ok _ => false
  let completionTerm := Lean.Unhygienic.run
    ((Skinny.term markedDoc Builtin.library [] none (.cell fn)).run {numberNodes := false}).run
  check (blockedNative (Skinny.function markedDoc Builtin.library (.cell fn)) &&
    blockedNative (Skinny.convert markedDoc Builtin.library (.cell fn)) &&
    blockedNative (Skinny.functionWithScope scope (.cell fn)) &&
    blockedNative (Skinny.layerWithScope scope (.cell fn)) &&
    blockedNative completionTerm)
    "Ordinary native conversion and direct completion term paths must reject actual portable source resolution"

  let ids ← [0,1,2,3,4,5].mapM fun _ => CellId.new
  let [wrapper,unrelated,param,badEval,unknown,peerKind] := ids | throw (IO.userError "Fresh test IDs")
  check (ids.eraseDups == ids && ids.all (fun id => (doc.definition? id).isNone &&
    !(Builtin.library.any (fun p => p.1 == id)))) "Ownership test fresh IDs"
  let shared := PortableOwnership.classify {markedDoc with cells := markedDoc.cells.insert peerKind marked} Builtin.library
  check (shared.snapshots.length == 2 && shared.owns kind && shared.owns peerKind && shared.owns fn)
    "Two source kinds sharing one real helper must preserve each owner and union the protected identities"
  let protectedCall := Value.ofKind Kinds.call [(Kinds.function,.cell fn),(binder,.u64 0)]
  check (blockedNative (Skinny.convertWithScope scope protectedCall))
    "Ordinary native call target resolution must also reject portable-owned identity"
  let wrap := Value.ofKind Kinds.valueWrapper [(Kinds.name,.text "indirect"),(Kinds.value,.cell fn)]
  let indirect := {markedDoc with cells := markedDoc.cells.insert wrapper wrap}
  check (blockedNative (Skinny.convert indirect Builtin.library (.cell wrapper)))
    "Indirect native lookup through ordinary wrapper cannot bypass source protection"

  -- A label used as data is not a semantic lookup of its owned cell.
  let partExpr ← invoke Builtin.Layout.part [.cell minutes]
  check ((Skinny.convert markedDoc Builtin.library partExpr).isOk)
    "A shared field identity passed as a label must not be treated as a native executable dependency"

  -- Same display name, distinct identity, unrelated local native positive
  -- control. Ordinary Skinny and rt.function still work for this source.
  let ordinaryBody ← invoke Builtin.Layout.words [.text "ordinary"]
  let ordinary := Value.ofKind Kinds.lambda [
    (Kinds.name,(source.field? Kinds.name).getD (.text "routeLayout")),
    (Kinds.params,Value.listOf [.cell param]),(Kinds.returns,.cell (cell! "b10000144026143f1a60fb665f5d0014")),
    (Kinds.body,ordinaryBody)]
  let parameter : Value := .record (Ordered.ofList [
    (Kinds.name,.text "ordinary record"),(Kinds.type_,.cell (cell! "b10000144026143f1a60fb665f5d0014"))])
  let ordinaryDoc := {indirect with cells := (indirect.cells.insert unrelated ordinary).insert param parameter}
  let ordinaryScope := PortableOwnership.classify ordinaryDoc Builtin.library
  check (!ordinaryScope.owns unrelated && !ordinaryScope.owns param && ordinaryScope.owns fn)
    "Same-name unrelated ordinary source was accidentally protected"
  let .ok (commands,term) := Skinny.functionWithScope ordinaryScope (.cell unrelated) |
    throw (IO.userError "Unrelated ordinary native function rejected by shared ownership guard")
  let .ok original ← rt.function commands term |
    throw (IO.userError "Unrelated ordinary native runtime failed")
  check (original left == Progred.Prelude.words "ordinary")
    "Shared policy must not disable ordinary native projections en masse"
  let borrowedType ← requireSome (parameter.set [.key Kinds.type_] (.cell fn)) "Protected parameter type fixture"
  let typeScope := PortableOwnership.classify {ordinaryDoc with cells := ordinaryDoc.cells.insert param borrowedType} Builtin.library
  check (blockedNative (Skinny.functionWithScope typeScope (.cell unrelated)))
    "Ordinary parameter type resolution cannot bypass the same ownership guard"

  -- A malformed portable helper still belongs to protected source; even
  -- a closed evaluation (which needs no native cell lookup) must be
  -- excluded by owner-aware expression discovery before auto jobs.
  let forbidden := Value.ofKind Kinds.evaluation [(Kinds.expression,.u64 999)]
  let badSource ← requireSome (source.set [.key Kinds.body] forbidden) "Invalid source fixture"
  let permitted := Value.ofKind Kinds.evaluation [(Kinds.expression,.u64 17)]
  let invalid := {ordinaryDoc with cells := (ordinaryDoc.cells.insert fn badSource).insert badEval permitted}
  let invalidScope := PortableOwnership.classify invalid Builtin.library
  let invalidOwned ← requireSome (invalidScope.snapshot? kind) "Invalid source lost ownership"
  let expressions ← getResult invalidScope.guardedExpressions
  check (invalidScope.owns fn && invalidScope.owns binder &&
    failed (PortableProjection.decodeProjection invalidOwned.source kind) &&
    expressions.contains (.u64 17) && !(expressions.contains (.u64 999)) &&
    blockedNative (Skinny.functionWithScope invalidScope (.cell fn)))
    "Unsupported nested evaluation must stay source-owned while unrelated ordinary evaluation is discovered"

  let unknownDefinition ← requireSome (marked.set [.key Kinds.projectionProfile] (.text "unknown"))
    "Unknown profile fixture"
  let unknownScope := PortableOwnership.classify {markedDoc with cells := markedDoc.cells.insert kind unknownDefinition} Builtin.library
  let unknownOwned ← requireSome (unknownScope.snapshot? kind) "Unknown marker lost source ownership"
  check (unknownOwned.problem.isSome && unknownScope.owns fn &&
    blockedNative (Skinny.functionWithScope unknownScope (.cell fn)))
    "Malformed profile is a protected declaration, not native fallback"
  let recursiveSource ← requireSome (source.set [.key Kinds.body] (.cell fn)) "Cycle fixture"
  let recurrent := PortableOwnership.classify {markedDoc with cells := markedDoc.cells.insert fn recursiveSource} Builtin.library
  let recurrentOwned ← requireSome (recurrent.snapshot? kind) "Raw cyclic source should still be owned"
  check (recurrent.owns fn && recurrent.owns binder &&
    failed (PortableProjection.decodeProjection recurrentOwned.source kind))
    "Ownership must terminate and keep a recursive source protected"

  let borrowedSource ← requireSome (source.set [.key Kinds.body] (.cell unknown)) "Borrowed source fixture"
  let borrowed := {markedDoc with cells := markedDoc.cells.insert fn borrowedSource}
  let borrowedScope := PortableOwnership.classify borrowed ((unknown,.u64 99)::Builtin.library)
  let borrowedOwned ← requireSome (borrowedScope.snapshot? kind) "Borrowed source lost ownership"
  check (borrowedOwned.problem.isSome && borrowedScope.owns fn && !borrowedScope.owns unknown &&
    (borrowedOwned.source.definition? unknown).isNone &&
    failed (PortableProjection.decodeProjection borrowedOwned.source kind) &&
    blockedNative (Skinny.functionWithScope borrowedScope (.cell fn)))
    "Portable source cannot borrow an otherwise available ambient library cell"
  let legacy := PortableOwnership.classify doc ((kind,marked)::Builtin.library)
  check (legacy.problem.isSome && (match Skinny.convertWithScope legacy (.u64 1) with
    | .error _ => true | .ok _ => false))
    "A marker passed through legacy loaded data cannot grant native execution"
  let inline := PortableOwnership.classify {doc with root := some (Value.listOf [marked])} Builtin.library
  check (failed inline.guardedExpressions)
    "An observed malformed inline profile must stop ordinary expression discovery"
  let inlineRoot := PortableOwnership.classify {doc with root := some marked} Builtin.library
  check (inlineRoot.problem.isSome) "A root inline declaration cannot grant portable policy"

  let hugeSource ← requireSome (source.set [.key Kinds.body]
    (.text (String.ofList (List.replicate 310000 'x')))) "Ownership budget fixture"
  let hugeDoc := {markedDoc with cells := markedDoc.cells.insert fn hugeSource}
  let hugeScope := PortableOwnership.classify hugeDoc Builtin.library
  check (hugeScope.problem.isSome && hugeScope.snapshots.isEmpty &&
    failed (hugeScope.nativeLookup unrelated) && failed hugeScope.guardedExpressions &&
    (match Skinny.convertWithScope hugeScope (.u64 1) with | .error _ => true | .ok _ => false))
    "Incomplete ownership cannot install a partial native policy"

  let staticKind ← requireSome (marked.set [.key Kinds.projection] (Progred.Prelude.words "static"))
    "Static profile refusal fixture"
  let staticDoc := {doc with cells := doc.cells.insert kind staticKind}
  let staticSource : Document := {cells := Model.reach staticDoc [kind]}
  let plainKind ← requireSome (staticKind.without [.key Kinds.projectionProfile]) "Plain static counterpart"
  let plainDoc := {doc with cells := doc.cells.insert kind plainKind}
  let plainSource : Document := {cells := Model.reach plainDoc [kind]}
  check ((LibraryAttach.validate plainSource).isOk &&
    rejectedFor (LibraryAttach.validate staticSource) "Portable projection profiles")
    "The identical static layout remains attachable only without a portable marker"
  IO.println "Portable phase 3A ownership/guard: exact closure and invalid source ownership, direct/indirect native refusal, passive labels, unrelated native positive, legacy/inline and static rejection passed"

unsafe def checkActual (rt : Run.Runtime) (doc : Document)
    (kind fn binder minutes gear stop : CellId) (addPath countPath fieldPath partPath : TreePath)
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
  let shortPlan ← getResult (PortableProjection.decodeProjection doc kind {evalWork := 1})
  let smallNatPlan ← getResult (PortableProjection.decodeProjection doc kind {maxNat := 40})
  let additionBound ← getResult (PortableProjection.decodeProjection doc kind {maxNat := 45})
  check (failed (PortableProjection.decodeProjection doc kind {decodeWork := 1}) &&
    failed (PortableProjection.decodeProjection doc kind {depth := 2}) &&
    failed (shortPlan.evaluate left) &&
    failed (smallNatPlan.evaluate right) &&
    failed (additionBound.evaluate right))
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
  checkAllContracts rt doc kind fn binder minutes gear stop source left right
  checkBatch doc kind minutes plan left right
  checkOwnership rt doc kind fn binder minutes gear stop source left right
  IO.println "Portable projection phase 1: actual native graph, exact shared IR/native and bounded output, acyclic helper/let/application/conditional, stable identities, unsupported/recursive/arity/type/label/shadow and resource/output guards passed"

end Spike.PortableProjectionCheck
