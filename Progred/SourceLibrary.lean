import Progred.Outside
import Progred.LeanData
import Lean.Data.Json

/-! Source-library metadata and navigation for imported Lean snapshots.
The entries and reference IDs are read from the actual document graph.
The source library does not elaborate Lean, create reference links or
alter the document. It deliberately uses the existing visit/back trail. -/
open Lean Progred
namespace Progred.SourceLibrary

structure Entry where
  id : CellId
  path : Progred.Path
  heading : String
  references : List CellId

/-- Fixed publication allowlist; arbitrary local source files aren't exposed
by a hosted source fixture. Toolpaths is the existing independently gated
source reader, not an implementation-module fixture. -/
def sourceFiles : List (String × String) :=
  [("editor-source-lean-data", "Progred/LeanData.lean"),
   ("editor-source-projection-fields", "Progred/ProjectionFields.lean"),
   ("editor-source-display", "Progred/Display.lean")]

def sourceFile (doc : Document) : Except String String := do
  let some root := doc.root | throw "No source document"
  let some file := (root.field? LeanData.sourceFile).bind Value.text?
    | throw "Document has no Lean source path"
  unless sourceFiles.any (fun (_, f) => f == file) do
    throw "Not an implementation source-library fixture"
  return file

private def references (record : Value) : Except String (List CellId) := do
  match record.field? LeanData.references with
  | none => pure []
  | some (.list rs) =>
    rs.toList.mapM fun (_, v) =>
      match v with
      | .cell id => pure id
      | _ => throw "Malformed imported reference"
  | _ => throw "Malformed imported references"

/-- Exact document order and occurrence paths. All recorded reference
targets must be real declaration cells in this module; compiler references
outside this module have never been fabricated as graph links. -/
def entries (doc : Document) : Except String (List Entry) := do
  let _ ← sourceFile doc
  let pieces ← LeanData.documentPieces doc
  let ids := pieces.map Prod.fst
  let some (.list items) := doc.root.bind (·.field? Kinds.entries)
    | throw "Source document has no ordered entries"
  let result ← items.toList.mapM fun (position, entry) => do
    let .cell id := entry | throw "Source entry is not a cell"
    let some record := doc.definition? id | throw "Missing source declaration"
    let some heading := (record.field? Kinds.name).bind Value.text?
      | throw "Missing declaration heading"
    let refs ← references record
    unless refs.all ids.contains do throw "Source reference leaves this module"
    return { id, path := [.key Kinds.entries, .element position, .follow],
             heading, references := refs : Entry }
  unless result.map (·.id) == ids do throw "Source entry order differs from syntax blocks"
  return result

/-- The picker derives its actual names and IDs from the live document,
not the host or a separately transcribed declaration index. -/
def outline (doc : Document) : Except String Json := do
  let file ← sourceFile doc
  let es ← entries doc
  let bytes ← LeanData.exportBytes doc
  let refCount := es.foldl (fun n e => n + e.references.length) 0
  let refBlocks := (es.filter (!·.references.isEmpty)).length
  let rows := es.map fun e => Json.mkObj [
    ("id", toJson e.id.hex), ("heading", toJson e.heading),
    ("references", toJson (e.references.map CellId.hex))]
  return Json.mkObj [
    ("file", toJson file), ("bytes", toJson bytes.length),
    ("blocks", toJson es.length), ("sameModuleReferences", toJson refCount),
    ("referenceBlocks", toJson refBlocks),
    ("entries", toJson rows), ("proofChecked", toJson false)]

/-- Live model state accompanies the live outline. The browser can display
its selected declaration and test Back without inventing identities. -/
def readingState (m : Model) : Except String Json := do
  let data ← outline m.doc
  let focused : Option CellId := do
    let f ← m.focus
    let .cell id := f.place.start | none
    return id
  return Json.mkObj [
    ("outline", data), ("focusCell", toJson (focused.map CellId.hex)),
    ("selectedCell", toJson (m.selectedCell.map CellId.hex)),
    ("trailCount", toJson m.trail.length), ("undoCount", toJson m.undo.length),
    ("redoCount", toJson m.redo.length), ("dirty", toJson m.dirty)]

/-- The familiar read-only visit operation; repeating the active target
does not create another Back entry. -/
def focusModel (w : Boxed.Window) (f : Display.Focus) : Model :=
  if w.m.focus == some f then w.m
  else Model.visit w.reading w.m ⟨some f, some f.path⟩ (w.m.here :: w.m.trail)

/-- A picked declaration navigates to its actual stored occurrence,
using the editor's existing visit/back semantics. Reject unknown IDs
instead of searching for similar text or constructing new identities. -/
def focus (w : Boxed.Window) (hex : String) : Except String Model := do
  let some id := CellId.ofHex? hex | throw "Invalid declaration ID"
  let es ← entries w.m.doc
  let some entry := es.find? (·.id == id) | throw "Declaration is no longer in this module"
  let some place := w.m.doc.location? entry.path | throw "Missing declaration location"
  let f : Display.Focus := ⟨entry.path, place⟩
  return focusModel w f

end Progred.SourceLibrary
