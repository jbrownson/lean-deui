import Progred.Outside
import Progred.LeanData
import Deui.WebWire
import Lean.Data.Json

/-! Source-reader host operations. Export uses the actual LeanData syntax
tree in the current document, never a duplicate source string. Browser
browsing/export does NOT elaborate or check the imported Lean source.
References are historical resolved-at-import links, not live resolution. -/
open Lean Progred Deui
namespace Progred.WasmSourceChecks

private def fileOf (doc : Document) : IO String := do
  let some root := doc.root | throw (IO.userError "Missing source document")
  let some file := (root.field? LeanData.sourceFile).bind Value.text?
    | throw (IO.userError "Not an imported Lean source document")
  return file

private def bytesOf (doc : Document) : IO (List UInt8) :=
  match LeanData.exportBytes doc with
  | .ok bytes => pure bytes
  | .error e => throw (IO.userError e)

private def refsOf (doc : Document) (id : CellId) : IO (List CellId) := do
  let some decl := doc.definition? id | throw (IO.userError "Missing source declaration")
  match decl.field? LeanData.references with
  | none => pure []
  | some (.list refs) =>
    refs.toList.mapM fun (_,v) =>
      match v with
      | .cell c => pure c
      | _ => throw (IO.userError "Malformed imported reference")
  | _ => throw (IO.userError "Malformed imported references")

/-- Exact binary bytes, including trivia, NUL, or non-UTF8 blob spelling.
The host can download those bytes without ever running the source. -/
def exportSource (doc : Document) : IO Json := do
  let file ← fileOf doc
  let bytes : List UInt8 ← bytesOf doc
  return Json.mkObj [
    ("file", toJson file), ("bytesHex", toJson (WebWire.hexBytes ⟨bytes.toArray⟩)),
    ("byteCount", toJson bytes.length), ("proofChecked", toJson false)]

/-- Read-only CI acceptance for the exact imported Toolpaths fixture. The
byte comparison with the pinned tracked file is performed outside Wasm.
The fold and focus facts are read from the actual model after browser
pointer/key input, not written by this check. -/
def check (m : Model) : IO Json := do
  let file ← fileOf m.doc
  let bytes : List UInt8 ← bytesOf m.doc
  let byteCount : Nat := List.length bytes
  let bytesHex : String := WebWire.hexBytes ⟨List.toArray bytes⟩
  let pieces ← match LeanData.documentPieces m.doc with
    | .ok p => pure p
    | .error e => throw (IO.userError e)
  let ids := pieces.map Prod.fst
  let nTheorems := (pieces.filter fun (_, p) => (LeanData.theoremParts? p).isSome).length
  let refs ← ids.mapM (refsOf m.doc)
  let nRefs := refs.foldl (fun n rs => n + rs.length) 0
  let nRefBlocks := (refs.filter (!·.isEmpty)).length
  let defaults := LeanData.initialFolds m.doc
  let closed := fun (p : Progred.Path) => (m.paneFolds.find? (·.1 == p)).any (·.2)
  let firstClosed := defaults.head?.any (fun (p,_) => closed p)
  let totalClosed := (defaults.filter fun (p,_) => closed p).length
  let proofPaths : List Progred.Path :=
    match m.doc.root.bind (·.field? Kinds.entries) with
    | some (.list entries) => entries.toList.filterMap fun (pos, entry) => do
      let .cell id := entry | none
      let record ← m.doc.definition? id
      let tree ← LeanData.blockPiece? record
      guard ((LeanData.theoremParts? tree).isSome)
      return [.key Kinds.entries, .element pos, .follow]
    | _ => []
  let proofClosed := fun p => Display.containerClosed m.seen.folds p
  let totalProofClosed := (proofPaths.filter proofClosed).length
  let firstProofClosed := proofPaths.head?.any proofClosed
  let firstProofSelected := m.selection.any (fun s => proofPaths.head? == some s.path)
  let focusCell : Option CellId := do
    let f ← m.focus
    let .cell c := f.place.start | none
    return c
  let selection := m.selectedCell.map CellId.hex
  return Json.mkObj [
    ("verified", toJson (file == "Progred/Toolpaths.lean" &&
      pieces.length == 25 && byteCount == 4787 && nTheorems == 4 && proofPaths.length == nTheorems &&
      nRefBlocks == 16 && nRefs == 28 && refs.all (fun rs => rs.all ids.contains))),
    ("file", toJson file), ("byteCount", toJson byteCount),
    ("bytesHex", toJson bytesHex),
    ("blocks", toJson pieces.length), ("theoremPartitions", toJson nTheorems), ("referenceBlocks", toJson nRefBlocks),
    ("importReferences", toJson nRefs), ("proofChecked", toJson false),
    ("initialFoldCount", toJson defaults.length), ("closedCount", toJson totalClosed),
    ("firstClosed", toJson firstClosed), ("selectedCell", toJson selection),
    ("proofClosedCount", toJson totalProofClosed), ("firstProofClosed", toJson firstProofClosed),
    ("firstProofSelected", toJson firstProofSelected),
    ("focusCell", toJson (focusCell.map CellId.hex)), ("trailCount", toJson m.trail.length)]
end Progred.WasmSourceChecks
