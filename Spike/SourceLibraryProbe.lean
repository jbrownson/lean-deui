import Progred.SourceLibrary
import Progred.LeanData
import Progred.Laws
import Deui.WebWire

open Progred Deui
namespace Progred.SourceLibraryProbe

/-- Every actual outline focus runs the standard proved view-only visit,
or returns the unmodified model for the same target. -/
theorem focusModel_readOnly (w : Boxed.Window) (f : Display.Focus) :
    let next := SourceLibrary.focusModel w f
    next.doc = w.m.doc ∧ next.undo = w.m.undo ∧ next.redo = w.m.redo ∧ next.dirty = w.m.dirty := by
  unfold SourceLibrary.focusModel
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · have h := Laws.visit_silent w.reading w.m ⟨some f, some f.path⟩ (w.m.here :: w.m.trail)
    exact ⟨h.doc, h.undo, h.redo, h.dirty⟩

private def require (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def get (result : Except String α) : IO α :=
  match result with
  | .ok value => pure value
  | .error e => throw (IO.userError e)

unsafe def main (args : List String) : IO Unit := do
  let [gidPath, sourcePath, output] := args |
    throw (IO.userError "Usage: source_library_probe SOURCE.gid SOURCE.lean EVIDENCE_DIR")
  let out : System.FilePath := output
  let original ← IO.FS.readBinFile sourcePath
  let .ok doc ← GidText.parse (← IO.FS.readFile gidPath) |
    throw (IO.userError "Could not read imported GID")
  let outlineJson ← get (SourceLibrary.outline doc)
  let entries ← get (SourceLibrary.entries doc)
  let source ← get (LeanData.exportBytes doc)
  require (source == original.data.toList) "Initial source bytes differ"
  let some entry := entries.find? (!·.references.isEmpty) |
    throw (IO.userError "No actual local references in module")
  let some targetId := entry.references.head? |
    throw (IO.userError "No actual reference target")
  let some target := entries.find? (·.id == targetId) |
    throw (IO.userError "Reference target absent from real outline")
  IO.FS.createDirAll out
  IO.FS.writeFile (out / "outline.json") (outlineJson.compress ++ "\n")
  let begin ← IO.monoMsNow
  let rt ← Run.Runtime.load
  let memo ← IO.mkRef []
  let projections ← IO.mkRef ({} : Outside.Projections)
  let clipboard ← Outside.Clipboard.inMemory
  let files ← Outside.Files.inMemory
  let give := Outside.edits rt (← IO.mkRef {}) memo projections files .none clipboard
  let m : Model := { doc, preset := .slim, folds := {left := LeanData.initialFolds doc}, file := some gidPath }
  let initial : Boxed.Window := { m := m.taken, d := ⟨1,1⟩, width := .ofDevice 1000, height := .ofDevice 1400 }
  let w := (← Outside.given give initial).1.sent
  let openMs := (← IO.monoMsNow) - begin
  let canonical := GidText.write w.m.doc w.m.library
  let checkReadOnly (after : Boxed.Window) : IO Unit := do
    require (!after.m.dirty && after.m.undo.length == w.m.undo.length &&
      after.m.redo.length == w.m.redo.length &&
      GidText.write after.m.doc after.m.library == canonical) "Reading changed graph or undo"
  checkReadOnly w
  let existing ← get (SourceLibrary.focus w entry.id.hex)
  let focused := (w.edited existing.emitted).settled.sent
  checkReadOnly focused
  require (focused.m.focus.any (fun f => f.place.start == .cell entry.id) &&
    focused.m.trail.length == w.m.trail.length + 1) "Outline did not focus actual source cell or preserve back trail"
  let repeated ← get (SourceLibrary.focus focused entry.id.hex)
  require (repeated.trail.length == focused.m.trail.length && repeated.focus == focused.m.focus)
    "Repeated outline selection added a duplicate Back entry"
  IO.FS.writeFile (out / "source-focused-scene.json") (WebWire.resetPacket focused.scene Editor.paper).compress
  let focusState ← get (SourceLibrary.readingState focused.m)
  IO.FS.writeFile (out / "focused-state.json") (focusState.compress ++ "\n")
  let link ← get (SourceLibrary.focus focused target.id.hex)
  let linked := (focused.edited link.emitted).settled.sent
  checkReadOnly linked
  require (linked.m.focus.any (fun f => f.place.start == .cell target.id) &&
    linked.m.trail.length == focused.m.trail.length + 1) "Actual same-module target did not focus"
  IO.FS.writeFile (out / "focused-scene.json") (WebWire.resetPacket linked.scene Editor.paper).compress
  let back := (linked.edited (Model.goBack linked.reading linked.m).emitted).settled.sent
  require (back.m.focus == focused.m.focus && back.m.trail.length == focused.m.trail.length)
    "Back did not return to original declaration"
  let home := (back.edited (Model.goBack back.reading back.m).emitted).settled.sent
  require (home.m.focus == w.m.focus && home.m.trail.length == w.m.trail.length &&
    (home.m.selection.map (·.path)) == (w.m.selection.map (·.path))) "Back did not return to module view"
  checkReadOnly home
  match SourceLibrary.focus home "00000000000000000000000000000000" with
  | .ok _ => throw (IO.userError "Outline accepted an invented ID")
  | .error _ => pure ()
  let after ← get (LeanData.exportBytes home.m.doc)
  require (after == source) "Reading altered source bytes"
  IO.println s!"Actual source library: {entries.length} declaration entries, {source.length} exact bytes, initialized in {openMs}ms"
  IO.println s!"Focused actual {entry.heading} then its stored local reference {target.heading}; Back returned twice; unknown ID rejected; GID and undo unchanged"
  IO.FS.writeFile (out / "verified.txt") "true\n"

end Progred.SourceLibraryProbe

unsafe def main (args : List String) : IO Unit := Progred.SourceLibraryProbe.main args
