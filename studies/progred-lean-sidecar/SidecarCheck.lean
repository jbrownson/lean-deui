import Progred.LeanSidecar
import Progred.LeanAuthoritative.Capture
import Lean.Meta.Eval

open Lean Progred Lean.Elab Lean.Meta
open Progred.LeanSyntax Progred.LeanCompile Progred.LeanAuthoritative

def sameDoc (a b : Document) : Bool :=
  equal a.root b.root && a.cells.toList == b.cells.toList

def setTree (v : Value) (p : TreePath) (x : Value) : IO Value :=
  match v.set p x with
  | some w => pure w
  | none => throw (IO.userError "Missing graph field")

unsafe def evalNat (env : Environment) : IO Nat := do
  let ictx := Parser.mkInputContext "" "<sidecar-query>"
  let (v,_) ← commandAction (cmdContext ictx 0) (Command.mkState env {} opts) <|
    Command.liftTermElabM do
      let e ← Term.elabTerm (mkIdent `interopValue) (some (mkConst ``Nat))
      Term.synthesizeSyntheticMVarsNoPostponing
      Meta.evalExpr Nat (mkConst ``Nat) (← instantiateMVars e)
  return v

partial def forgedSyntax (v : Value) : Except String Value := do
  match ← tagOf v with
  | ("ident",[info,raw,name,pre]) =>
    if (← decodeName name) == `Nat.succ then
      return tagged "ident" [info,raw,encodeName `Nat.pred,pre]
    return v
  | ("node",[info,k,args]) =>
    return tagged "node" [info,k,Value.listOf (← (← listOf args).mapM forgedSyntax)]
  | _ => return v

unsafe def prepare (input edited forged : System.FilePath) : IO Unit := do
  let doc ← loadGid input
  let m ← getOK (decodeEditor doc)
  let entries ← getOK (rootEntries doc)
  let some command := entries[1]? | throw (IO.userError "Missing actual declaration")
  let block ← getOK (defnOf doc command)
  let decorated ← setTree block [.key Kinds.name] (.text "My independent imported label")
  let custom ← CellId.new
  check (!doc.cells.contains custom) "Unexpected cell identity collision"
  let graph := {doc with cells := (doc.cells.insert command decorated).insert custom (Builtin.named "User projection metadata")}
  let decoded ← getOK (decodeEditor graph)
  assertCommands m.header m.commands decoded
  writeGid edited graph

  -- This is intentionally hostile metadata, not an ordinary editor write.
  -- Retain exact displayed source bytes and identifier raw spelling but
  -- replace the semantic identifier in fixed dotted Syntax; recompute the
  -- ordinary noncryptographic guard. Show the forged graph really decodes
  -- and compiles to a different value before testing sidecar rejection.
  let ast ← getOK (blockAst decorated)
  let ("command",[begin_,stx]) ← getOK (tagOf ast)
    | throw (IO.userError "Missing compiler command")
  let changed := tagged "command" [begin_,← getOK (forgedSyntax stx)]
  check (changed != ast) "No actual fixed dotted Syntax changed"
  let piece ← getOK (blockPieceValue decorated)
  let piece ← setTree piece [.key astKey,.key Kinds.sectionBody] (Value.listOf [changed])
  let piece ← setTree piece [.key astSealKey] (natVal (valueSeal changed).toNat)
  let forgedBlock ← setTree decorated [.key LeanData.syntaxTree,.key Kinds.sectionBody] (Value.listOf [piece])
  let bad := {graph with cells := graph.cells.insert command forgedBlock}
  let bogus ← getOK (decodeEditor bad)
  let some a := m.commands[0]? | throw (IO.userError "Missing original Syntax")
  let some b := bogus.commands[0]? | throw (IO.userError "Missing forged Syntax")
  check (bogus.decoded.source == m.decoded.source && bogus.moduleName == m.moduleName &&
    bogus.file == m.file && !b.stx.eqWithInfo a.stx)
    "Forged graph not actually same source/different Syntax"
  let good ← compileDecoded m
  let wrong ← compileDecoded bogus
  reportErrors wrong
  check (!good.messages.hasErrors && !wrong.messages.hasErrors) "Expected both actual compiler routes to elaborate"
  check ((← evalNat good.env) == 8 && (← evalNat wrong.env) == 6)
    "Forged same-source identifier did not change checked semantics"
  writeGid forged bad
  IO.println "Forged graph has identical source bytes, module and virtual filename, valid recomputed guards, but direct compiler evaluates 6 rather than 8."

unsafe def verify (original restored compact fresh : System.FilePath) : IO Unit := do
  let a ← loadGid original
  let b ← loadGid restored
  let c ← loadGid compact
  let n ← loadGid fresh
  check (sameDoc a b && sameDoc a c) "Restored graph, projection metadata or stable IDs differ"
  let ma ← getOK (decodeEditor a)
  let mb ← getOK (decodeEditor b)
  let mc ← getOK (decodeEditor c)
  let mn ← getOK (decodeEditor n)
  assertCommands ma.header ma.commands mb
  assertCommands ma.header ma.commands mc
  let as_ ← getOK (sourcePlan a)
  let fs_ ← getOK (sourcePlan n)
  check (!fs_.anchors.any as_.anchors.contains &&
    !fs_.activeEntries.any as_.activeEntries.contains &&
    mn.decoded.source != ma.decoded.source) "Fresh normal import reused stale identities"
  let checked ← compileDecoded mn
  check (!checked.messages.hasErrors && (← evalNat checked.env) == 9) "Fresh edited text did not compile"
  IO.println "Verified exact complete graph (including added metadata), decoded Syntax, stable identities, compact transport, and fresh identity capture/changed semantics for edited source."

unsafe def main (args : List String) : IO Unit := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  match args with
  | ["prepare",a,b,c] => prepare a b c
  | ["verify",a,b,c,d] => verify a b c d
  | _ => throw (IO.userError "SidecarCheck prepare INPUT DECORATED FORGED | verify ORIGINAL RESTORED COMPACT FRESH")
