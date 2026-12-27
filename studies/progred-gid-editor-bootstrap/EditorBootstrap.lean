import Spike.EditorBootstrapData
import Progred.Outside
import Spike.Script
import Spike.Shown
import Deui.WebWire

open Lean Progred Deui
open GidBootstrap EditorBootstrap
namespace EditorBootstrap

def sameDoc (a b : Document) : Bool :=
  equal a.root b.root && a.cells.toList == b.cells.toList

def visibleText (w : Boxed.Window) : String :=
  String.intercalate "\n" (w.presented.pieces.flatMap fun p => plainOf p.fitted.placed)

def keptRight (w : Boxed.Window) : Bool :=
  let fresh := Boxed.pieces w.setting w.m.doc w.m.seen w.m.selection
  w.page.pieces.length == fresh.length &&
    (w.page.pieces.zip fresh).all fun (a,b) =>
      a.fitted.extent == b.fitted.extent && a.fitted.occs == b.fitted.occs &&
      a.lines == b.lines && a.selection == b.selection && a.at_ == b.at_ &&
      a.room == b.room && plainOf a.fitted.placed == plainOf b.fitted.placed

def checkWindow (w : Boxed.Window) : IO Unit := do
  check (keptRight w) "Incremental editor layout differs from fresh projection"
  check w.m.log.isEmpty "Unaccounted model changes"
  check (w.m.selection.isNone || w.reading.drawn w.m) "Selection not drawn"

unsafe def play (give : Outside.Effects) (start : Boxed.Window) (keys : String) :
    IO Boxed.Window := do
  let mut w := start
  for e in script keys do
    let (next, left) ← Outside.given give (← give.input w e)
    check (!left) s!"Selection stranded by {keys}"
    check (run sceneEdits next.frame w.scene == next.scene) "Incremental scene differs"
    w := next.sent
    checkWindow w
  return w

-- Existing focus model, with absolute graph path and stored location.
-- This is the bounded navigation helper used to put a real declaration
-- / real spelling leaf in view; all writes are ordinary UI events.
def focusAt (doc : Document) (path : Path) : Except String Display.Focus := do
  let some place := doc.location? path | throw "Missing stored focus location"
  return ⟨path,place⟩

unsafe def refocus (give : Outside.Effects) (w : Boxed.Window) (path : Path) : IO Boxed.Window := do
  let f ← getOK (focusAt w.m.doc path)
  let m := ((w.m.taken.change (.select none)).change (.focus (some f)))
  let (next,left) ← Outside.given give (w.edited m.emitted).settled
  check (!left) "Focus left a stranded selection"
  let next := next.sent
  checkWindow next
  return next

def unseen (m : Model) : Boxed.Window :=
  {m := m.taken,d := ⟨1,1⟩,width := .ofDevice 1200,height := .ofDevice 800}

-- These are points in actual placed editor marks, not a mock UI or
-- hardcoded coordinates. Verify the point is inside the live window.
def pointVisible (w : Boxed.Window) (p : Point) : Bool :=
  p.x.count >= 0 && p.y.count >= 0 && p.x.count < w.width.count && p.y.count < w.height.count

def arrowAt (w : Boxed.Window) (path : Path) : IO Point := do
  for (base,piece) in w.presented.placed do
    for (mark,origin,room) in piece.fitted.placed.rooms do
      if let .target .disclosure := mark then
        let point := origin + (⟨room.width.half,0⟩ : Point)
        if let some hit := Boxed.hitAt piece point then
          if hit.target.path == path then
            let screen := w.origin + base + point
            if pointVisible w screen then return screen
  throw (IO.userError "Missing visible actual source disclosure")

def spellingPoint (w : Boxed.Window) (path : Path) : IO Point := do
  for (base,piece) in w.presented.placed do
    for (mark,origin,room) in piece.fitted.placed.rooms do
      if let .text p := mark then
        if p == path then
          let screen := w.origin + base + origin + (⟨room.width.half,0⟩ : Point)
          if pointVisible w screen then return screen
  throw (IO.userError "Missing visible actual editable source spelling")

def snapshot (out : System.FilePath) (label : String) (w : Boxed.Window) : IO Unit := do
  IO.FS.writeFile (out / (label ++ ".txt")) (visibleText w)
  IO.FS.writeFile (out / (label ++ "-scene.json")) (WebWire.scene w.scene).compress

-- We can also view the compiler data in the same general source tree.
-- No native editor input handler or layout theorem was changed.
def extraFolds (doc : Document) : List (Path × Bool) :=
  [([.key chunksKey],true)] ++
    (Display.notebookEntries? doc.root).toList.flatMap fun entries =>
      entries.toList.filterMap fun (pos,v) => do
        let .cell id := v | none
        let record ← doc.definition? id
        let sourceSection ← record.field? LeanData.syntaxTree
        let .list body ← sourceSection.field? Kinds.sectionBody | none
        let [(first,_)] := body.toList | none
        return (Display.entryAt pos ++ [.follow,.key LeanData.syntaxTree,
          .key Kinds.sectionBody,.element first,.key astKey],true)

unsafe def makeEditorFile (src out : System.FilePath) : IO Unit := do
  let bytes ← IO.FS.readBinFile src
  let some source := String.fromUTF8? bytes | throw (IO.userError "Invalid source UTF-8")
  let moduleName : Name := `Progred.Toolpaths
  let (header,commands) ← captureTrusted src.toString source moduleName
  let v1 ← makeDocument src.toString moduleName source header commands
  let editor ← getOK (toEditor v1)
  writeGid out editor
  let saved ← loadGid out
  let decoded ← getOK (decodeEditor saved)
  assertCommands header commands decoded
  checkByteExport decoded bytes
  IO.println s!"Actual editor source graph: {commands.size} complete syntax commands, {decoded.decoded.anchors.length} stable source anchors, no second source string."

unsafe def verifyEditor (src editorPath out : System.FilePath) : IO Unit := do
  let doc ← loadGid editorPath
  let originalBytes ← IO.FS.readBinFile src
  let original ← getOK (decodeEditor doc)
  checkByteExport original originalBytes
  let (header,commands) ← captureTrusted original.file original.decoded.source original.moduleName
  assertCommands header commands original
  let compiled ← compileDecoded original
  reportErrors compiled
  check (!compiled.messages.hasErrors) "Direct original editor GID failed elaboration"
  check (!(← evaluateDirection compiled.env)) "Original actual scientific tolerance semantics"

  let (commandPath,tokenPath) ← getOK (spellingPath doc)
  let root ← getOK (rootOf doc)
  let editableValue ← getOK (fieldOf root editableKey)
  let editable ← getOK (cellOf editableValue)
  let rootFocus ← getOK (focusAt doc commandPath)
  let rt ← Run.Runtime.load
  let memo ← IO.mkRef []
  let projections ← IO.mkRef ({} : Outside.Projections)
  let clipboard ← Outside.Clipboard.inMemory
  let files ← Outside.Files.inMemory (some (GidText.write doc Builtin.library))
  let give := Outside.edits rt (← IO.mkRef {}) memo projections files .none clipboard
  let folds := LeanData.initialFolds doc ++ extraFolds doc
  let m : Model := {doc, preset := .slim, focus := some rootFocus, folds := ⟨folds, []⟩, file := some "Toolpaths.lean.gid"}
  let (start,left) ← Outside.given give (unseen m)
  check (!left) "Initial source projection left a stranded selection"
  let start := start.sent
  checkWindow start
  check ((visibleText start).contains "unitDirection" && (visibleText start).contains "1e-12")
    "Existing Lean source projection must visibly render the authoritative token"
  check (!start.m.dirty && start.m.undo.isEmpty) "Initial projection wrote the document"
  snapshot out "before-slim" start

  -- Genuine disclosure pointer event, then focus the actual graph leaf
  -- with the already existing focus model so it is comfortably in view.
  let sourcePath := commandPath ++ [.key LeanData.syntaxTree]
  let point ← arrowAt start sourcePath
  let expanded ← play give start s!"@{point.x.count},{point.y.count}"
  check (sameDoc expanded.m.doc doc && !expanded.m.dirty &&
    !Display.containerClosed expanded.m.paneFolds sourcePath) "Opening the actual source tree changed the document"
  let detail ← refocus give expanded tokenPath.dropLast
  let point ← spellingPoint detail tokenPath
  let selected ← play give detail s!"@{point.x.count},{point.y.count}"
  check (selected.m.selection.any (·.path == tokenPath) &&
    selected.m.at? tokenPath == some (.text "1e-12")) "Real pointer did not select the spelling field"
  snapshot out "actual-spelling-selected" selected

  let some expected := doc.set tokenPath (.text "1e-8") | throw (IO.userError "Missing writable source atom")
  let edited ← play give selected "<c-a> 1e-8 <enter>"
  check (sameDoc edited.m.doc expected && edited.m.undo.length == selected.m.undo.length+1 && edited.m.dirty)
    "One ordinary text edit must write exactly one authoritative source field"
  let updated ← getOK (decodeEditor edited.m.doc)
  check (updated.decoded.source == original.decoded.source.replace "1e-12" "1e-8") "Unexpected byte export after edit"
  check (updated.decoded.anchors.map (·.2) == original.decoded.anchors.map (·.2) &&
    (← getOK (rootEntries doc)) == (← getOK (rootEntries edited.m.doc)))
    "Stable anchor/declaration identities changed"
  let changed ← compileDecoded updated
  reportErrors changed
  check (!changed.messages.hasErrors && (← evaluateDirection changed.env))
    "Ordinary editor edit did not change actual directly elaborated semantics"
  compareEnvs compiled.env changed.env true
  enableInitializersExecution
  let some normalEdited ← Lean.Elab.runFrontend updated.decoded.source opts updated.file updated.moduleName
    | throw (IO.userError "Exact exported editor source failed normal Lean elaboration")
  compareEnvs normalEdited changed.env
  let refs ← countAnchoredRefs (← getOK (toCompiler edited.m.doc)) updated changed
  check (refs > 0) "Actual edited compiler info trees have no cross-command links"

  let back ← play give edited "<c-z>"
  check (sameDoc back.m.doc doc) "Undo failed to restore the entire authoritative graph"
  let restored ← getOK (decodeEditor back.m.doc)
  checkByteExport restored originalBytes
  let again ← play give back "<c-s-z>"
  check (sameDoc again.m.doc expected) "Redo failed to restore the authoritative edit"

  -- Same ordinary line input can make an invalid intermediate authoring
  -- state; the compiler adapter refuses it at its durable source anchor.
  let pt ← spellingPoint again tokenPath
  let again ← play give again s!"@{pt.x.count},{pt.y.count}"
  let bad ← play give again "<c-a> bad <enter>"
  match decodeEditor bad.m.doc with
  | .ok _ => throw (IO.userError "Invalid scientific spelling was accepted")
  | .error e =>
    check (e.contains editable.hex && e.contains "Invalid scientific") "Invalid spelling did not diagnose its actual stable anchor"
    IO.FS.writeFile (out / "invalid-spelling.txt") e
    writeGid (out / "invalid.lean.gid") bad.m.doc
  let badUndo ← play give bad "<c-z>"
  check (sameDoc badUndo.m.doc expected) "Undo invalid edit did not restore good graph"

  let finalView ← refocus give badUndo commandPath
  let finalView ← if Display.containerClosed finalView.m.paneFolds sourcePath then pure finalView else do
    let point ← arrowAt finalView sourcePath
    play give finalView s!"@{point.x.count},{point.y.count}"
  check ((visibleText finalView).contains "unitDirection" && (visibleText finalView).contains "1e-8" &&
    !(visibleText finalView).contains "1e-12") "Existing source projection did not track edited graph"
  check (sameDoc finalView.m.doc expected) "Refolding changed authoritative source data"
  snapshot out "after-slim" finalView

  -- Save through existing editor workflow into its in-memory file table,
  -- then persist that exact serialized result as the test artifact.
  let saved ← play give finalView "<c-s>"
  check (!saved.m.dirty) "Ordinary Save did not record saved state"
  let bytes ← getOK (← files.read "Toolpaths.lean.gid")
  let path := out / "Toolpaths.lean.gid"
  IO.FS.writeFile path bytes
  let onDisk ← loadGid path
  check (sameDoc onDisk expected) "Saved GID differs from actual edited editor model"
  let exported ← getOK (decodeEditor onDisk)
  IO.FS.writeBinFile (out / "Toolpaths-export.lean") exported.decoded.source.toUTF8
  IO.FS.writeFile (out / "verified.txt") "true\n"
  IO.println s!"Editor authoritative GID edit verified: ordinary pointer/typing/undo/redo/save, real source projection, {refs} direct compiler references, actual unitDirection false→true."

end EditorBootstrap

open EditorBootstrap
unsafe def main (args : List String) : IO Unit := do
  match args with
  | ["import",sourcePath,outPath,"--trusted"] =>
    enableInitializersExecution
    initSearchPath (← findSysroot) [".lake/build/lib/lean"]
    makeEditorFile sourcePath outPath
  | ["verify",sourcePath,gidPath,outPath,"--trusted"] =>
    enableInitializersExecution
    initSearchPath (← findSysroot) [".lake/build/lib/lean"]
    verifyEditor sourcePath gidPath outPath
  | ["compile",gidPath,oleanPath,"--trusted"] =>
    enableInitializersExecution
    initSearchPath (← findSysroot) [".lake/build/lib/lean"]
    let input := System.FilePath.mk gidPath
    check (gidPath.endsWith ".lean.gid" && !(← (input.withExtension "").pathExists))
      "Expected sole authoritative .lean.gid, without .lean sibling"
    let m ← getOK (decodeEditor (← loadGid input))
    check (m.moduleName == `Progred.Toolpaths) "Unexpected logical module identity"
    let compiled ← compileDecoded m
    reportErrors compiled
    check (!compiled.messages.hasErrors) "Direct editor-produced GID did not elaborate"
    Lean.writeModule compiled.env oleanPath
    IO.println "Wrote actual editor-produced GID module; no text parser."
  | ["export",gidPath,outPath] =>
    let m ← getOK (decodeEditor (← loadGid gidPath))
    IO.FS.writeBinFile outPath m.decoded.source.toUTF8
  | _ => throw (IO.userError "editor_bootstrap import SOURCE GID --trusted | verify SOURCE GID OUTDIR --trusted | compile GID OLEAN --trusted | export GID SOURCE")
