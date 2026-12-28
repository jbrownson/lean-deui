import Progred.LeanAuthoritative.Capture
import Progred.LeanCompilerStore

/-! Exact fixed-ID comparison of the transient index with the original
ordered lookup, actual repository compiler graphs and fail-closed guards.
Run with `LEAN_PATH=.lake/build/lib/lean lean --run ...` after building
the capture and compiler-store .oleans. No native test executable needed. -/
open Lean Progred Progred.LeanSyntax Progred.LeanCompile Progred.LeanAuthoritative

namespace AnchorIndexCheck

def sameDoc (a b : Document) : Bool := a.root == b.root && a.cells.toList == b.cells.toList

def sameSyntaxResult (a b : Except String Syntax) : Bool := match a,b with
  | .ok x,.ok y => x.eqWithInfo y
  | .error x,.error y => x == y
  | _,_ => false

def samePosResult (a b : Except String String.Pos.Raw) : Bool := match a,b with
  | .ok x,.ok y => x == y
  | .error x,.error y => x == y
  | _,_ => false

def sameValueResult (a b : Except String Value) : Bool := match a,b with
  | .ok x,.ok y => x == y
  | .error x,.error y => x == y
  | _,_ => false

def equivalentSyntax (d : Decoding) (v : Value) : IO Syntax := do
  let index := AnchorIndex.of d.anchors
  let old := decodeSyntaxWith d.source (decodePos d) v
  let new := decodeSyntaxWith d.source index.decodePos v
  check (sameSyntaxResult old new) "Indexed and ordered Syntax decoding differ"
  return ← getOK new

/-- Re-encode the full header and every command with both lookup paths,
    with exactly the original fixed identities, and independently decode
    both with all SourceInfo. Compare the whole stored compiler graph,
    including unchanged source chunks and metadata, not just source text.
    `roundTrip` is false only for a collapsed deletion suffix whose repeated
    coordinates cannot invert to the original chosen occurrence by position;
    even there both encode lookups must produce the exact same graph. -/
def fixedGraph (raw : Document) (roundTrip : Bool := true) : IO DecodedModule := do
  let m ← getOK (decodeDocument raw)
  let root ← getOK (rootOf raw)
  let header ← getOK (cellOf (← getOK (fieldOf root headerKey)))
  let storedHeader ← getOK (defnOf raw header)
  let d := m.decoded
  let index := AnchorIndex.of d.anchors
  let h ← equivalentSyntax d storedHeader
  check (h.eqWithInfo m.header) "Indexed actual header differs from complete decoded module"
  let oldHeader ← getOK (encodeSyntaxWith d.source (encodePos d.anchors) h)
  let newHeader ← getOK (encodeSyntaxWith d.source index.encodePos h)
  check (oldHeader == newHeader && (!roundTrip || newHeader == storedHeader)) "Header encoding/identity changed"
  let mut oldCells := raw.cells.insert header oldHeader
  let mut newCells := raw.cells.insert header newHeader
  let ids ← getOK (commandCells raw)
  check (ids.length == m.commands.size) "Fixed command identity count changed"
  for (id,cmd) in ids.zip m.commands.toList do
    let stored ← getOK (defnOf raw id)
    let ("command",[beginPos,stx]) ← getOK (tagOf stored) |
      throw (IO.userError "Expected actual fixed command AST")
    check (samePosResult (decodePos d beginPos) (index.decodePos beginPos)) "Command begin position changed"
    let value ← equivalentSyntax d stx
    check (value.eqWithInfo cmd.stx) "Indexed actual command differs from decoded module"
    let old ← getOK do return tagged "command" [← encodePos d.anchors cmd.beginPos,← encodeSyntaxWith d.source (encodePos d.anchors) value]
    let new ← getOK do return tagged "command" [← index.encodePos cmd.beginPos,← encodeSyntaxWith d.source index.encodePos value]
    check (old == new && (!roundTrip || new == stored)) "Fixed command graph differs"
    oldCells := oldCells.insert id old
    newCells := newCells.insert id new
  let oldDoc := {raw with cells := oldCells}
  let newDoc := {raw with cells := newCells}
  check (sameDoc oldDoc newDoc && (!roundTrip || sameDoc raw newDoc)) "Whole fixed-ID compiler graph differs"
  return m

private def expectError {α : Type} (actual : Except String α) (needle : String) : IO Unit :=
  match actual with
  | .ok _ => throw (IO.userError s!"Unexpected acceptance, expected {needle}")
  | .error message => check (message.contains needle) s!"Wrong negative: {message}"

private def rewriteOrder (doc : Document) (order : List Value) : IO Document := do
  let root ← getOK (rootOf doc)
  let section_ ← getOK (fieldOf root chunksKey)
  let items ← getOK (listOf (← getOK (fieldOf section_ Kinds.sectionBody)))
  let some sec := section_.setStep (.key Kinds.sectionBody) (Value.listOf ((Value.listOf order)::items.drop 1)) |
    throw (IO.userError "Missing order section")
  let some modified := root.setStep (.key chunksKey) sec |
    throw (IO.userError "Missing source-order field")
  return {doc with root := some modified}

private def deleteEntry (doc : Document) (id : CellId) : IO Document := do
  let .list entries ← getOK (fieldOf (← getOK (rootOf doc)) Kinds.entries) |
    throw (IO.userError "Expected actual notebook entries")
  let some (p,_) := entries.toList.find? (fun (_,v) => v == .cell id) |
    throw (IO.userError "Missing actual entry")
  let some edited := doc.delete [.key Kinds.entries,.element p] |
    throw (IO.userError "Could not remove actual occurrence")
  return edited

def compareAuthority (path : System.FilePath) : IO Unit := do
  let t ← IO.monoMsNow
  let doc ← loadGid path
  let raw ← getOK (toCompiler doc)
  let m ← fixedGraph raw
  checkByteExport m ⟨(← getOK (LeanData.exportBytes doc)).toArray⟩
  let plan ← getOK (sourcePlan doc)
  let a::b::rest := plan.anchors | throw (IO.userError "Need actual anchor pair")
  let dup ← rewriteOrder doc ((a::a::b::rest).map Value.cell)
  expectError (decodeEditor dup) "Duplicate/missing anchor order"
  let reversed ← rewriteOrder doc ((b::a::rest).map Value.cell)
  expectError (decodeEditor reversed) "Source anchors were reordered or omitted"
  let missing ← rewriteOrder doc ((a::rest).map Value.cell)
  expectError (decodeEditor missing) "Source anchors were reordered or omitted"
  IO.println s!"Actual {m.moduleName}: fixed-ID complete header + {m.commands.size} commands, all {plan.anchors.length} source anchors and {m.decoded.source.utf8ByteSize} bytes equal; duplicate, reordered, missing rejected; {(← IO.monoMsNow)-t}ms"

private def cid (n : Nat) : CellId := ⟨0,n.toUInt64⟩
private def lists (elements : List (Nat × CellId)) : Nat → List Anchors
  | 0 => [[]]
  | n+1 => elements.flatMap (fun e => (lists elements n).map (e::·))

def small : IO Unit := do
  let elements := [0,1,2].flatMap (fun p => [cid 1,cid 2,cid 3].map (fun c => (p,c)))
  let mut count := 0
  for len in [:5] do
    for anchors in lists elements len do
      let index := AnchorIndex.of anchors
      let d : Decoding := ⟨"λx",anchors⟩
      for p in [:4] do
        check (sameValueResult (encodePos anchors ⟨p⟩) (index.encodePos ⟨p⟩)) "Position first-match mismatch"
        check (samePosResult (decodePos d (.cell (cid (p+1)))) (index.decodePos (.cell (cid (p+1))))) "Identity first-match mismatch"
      check (samePosResult (decodePos d (.text "wrong")) (index.decodePos (.text "wrong"))) "Malformed cell error changed"
      count := count+1
  let d : Decoding := ⟨"λx",[(0,cid 1),(1,cid 2),(2,cid 3),(3,cid 4)]⟩
  let ident := fun a b => tagged "ident" [tagged "none",tagged "slice" [.cell (cid a),.cell (cid b)],encodeName `x,Value.listOf []]
  for v in [Value.text "bad",tagged "node" [tagged "none"], ident 1 2,ident 3 1,ident 1 5] do
    let old := decodeSyntaxWith d.source (decodePos d) v
    let new := decodeSyntax d v
    check (sameSyntaxResult old new) "Malformed Syntax/bounds/UTF8 error changed"
    match new with | .error _ => pure () | .ok _ => throw (IO.userError "Invalid Syntax accepted")
  expectError (decodeSyntax d (ident 1 2)) "UTF-8"
  let valid ← equivalentSyntax d (ident 1 3)
  check (sameValueResult (encodeSyntaxWith d.source (encodePos d.anchors) valid) (encodeSyntax d.source d.anchors valid)) "Valid Unicode slice encoding changed"
  IO.println s!"Exhaustive small anchor lists {count} (including duplicate offsets/IDs and arbitrary order), malformed unknown anchor, UTF-8 and invalid bounds parity"

unsafe def tail : IO Unit := do
  let retained := "def retainedValue : Nat := 6\ntheorem retainedLaw : retainedValue + 1 = 7 := rfl\n\n"
  let source := retained ++ "def disposableValue : Nat := Nat.succ retainedValue\n"
  let (header,commands) ← captureTrusted "TailRemoval.lean" source `TailRemoval
  let original ← getOK (toEditor (← makeDocument "TailRemoval.lean" `TailRemoval source header commands))
  let doc := (← LeanCompilerStore.detach original).graph
  let ids ← getOK (rootEntries doc)
  let some id := ids.dropLast.getLast? | throw (IO.userError "Missing trailing fixture declaration")
  let actual ← deleteEntry doc id
  let plan ← getOK (sourcePlan actual)
  let some (_,owned) := plan.removed | throw (IO.userError "Tail guard did not authorize actual original deletion")
  let raw ← getOK (toCompiler actual)
  let m ← fixedGraph raw false
  check (m.decoded.source == retained && !owned.isEmpty) "Tail deletion changed retained source"
  let positions := m.decoded.anchors.filter (fun (p,_) => p == retained.utf8ByteSize)
  check (positions.length > 1) "Expected distinct collapsed suffix identities at same byte position"
  let index := AnchorIndex.of m.decoded.anchors
  for (_,c) in positions do
    check (samePosResult (decodePos m.decoded (.cell c)) (index.decodePos (.cell c))) "Collapsed identity lookup changed"
  let compiled ← compileDecoded m
  requireNoErrors compiled.messages "Actual retained source direct compiler check failed"
  check (compiled.env.contains `retainedLaw && !(compiled.env.contains `disposableValue)) "Actual deleted declaration semantics differ"
  let some first := ids[1]? | throw (IO.userError "Missing negative control declaration")
  let invalid ← deleteEntry doc first
  expectError (decodeEditor invalid) "Unsupported structural edit"
  IO.println s!"Actual tail fixture: {positions.length} distinct identities collapsed at one byte boundary; original ordered semantics, retained direct proof, unsupported deletion rejected"

unsafe def main (args : List String) : IO Unit := do
  Lean.enableInitializersExecution
  Lean.initSearchPath (← Lean.findSysroot)
  match args with
  | ["--small"] => small
  | ["--tail"] => tail
  | paths => for p in paths do compareAuthority p

end AnchorIndexCheck

unsafe def main (args : List String) : IO Unit := AnchorIndexCheck.main args
