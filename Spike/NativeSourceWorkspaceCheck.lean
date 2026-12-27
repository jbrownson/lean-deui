import Progred.NativeSourceWorkspace
import Progred.SourceLibrary
import Progred.NativeAuthoring
import Progred.Spec
import Spike.Script
import Spike.Shown
import Deui.WebWire

open Progred Deui
namespace Progred.NativeSourceWorkspaceCheck

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def get (result : Except String α) : IO α :=
  match result with
  | .ok value => pure value
  | .error e => throw (IO.userError e)

private def sameDoc (a b : Document) : Bool :=
  a.root == b.root && a.cells.toList == b.cells.toList

private def sameReading (a b : Boxed.Window) : IO Unit :=
  check (sameDoc a.m.doc b.m.doc && a.m.undo.length == b.m.undo.length &&
    a.m.redo.length == b.m.redo.length && a.m.dirty == b.m.dirty) "Reading changed graph or history"

private def checkWindow (w : Boxed.Window) : IO Unit := do
  check w.m.log.isEmpty "Unaccounted model changes"
  check (w.m.selection.isNone || w.reading.drawn w.m) "Selection not drawn"

private unsafe def play (give : Outside.Effects) (start : Boxed.Window) (keys : String) : IO Boxed.Window := do
  let mut w := start
  for e in script keys do
    let (next, left) ← Outside.given give (← give.input w e)
    check (!left) s!"Selection stranded after {keys}"
    check (Deui.run sceneEdits next.frame w.scene == next.scene) "Incremental scene differs from actual scene"
    w := next.sent
    checkWindow w
  return w

private unsafe def click (give : Outside.Effects) (w : Boxed.Window) (target : Boxed.Target) : IO Boxed.Window := do
  let some (at_, room) := w.laid.roomOf target | throw (IO.userError "Missing actual marked UI target")
  let x := (at_.x + room.width.half).count
  let y := at_.y.count
  check (x ≥ 0 && y ≥ 0 && x < w.width.count && y < w.height.count) "UI target outside window"
  let moved ← play give w s!"~{x},{y}"
  check (moved.laid.targetAt ⟨.ofDevice x, .ofDevice y⟩ == some target) "Pointer did not hit intended target"
  play give moved s!"@{x},{y}"

private unsafe def chooseMenu (give : Outside.Effects) (w : Boxed.Window) (command : Command) : IO Boxed.Window := do
  let some menu := Menu.all.findIdx? (fun m => m.commands.contains command) |
    throw (IO.userError "Missing command menu")
  let some index := Menu.all[menu]?.bind (fun m => m.commands.findIdx? (· == command)) |
    throw (IO.userError "Missing command row")
  let opened ← click give w (.menu menu)
  click give opened (.menu (Menu.entryTag + index))

private def browser (w : Boxed.Window) : IO Browser := do
  let some (.browse b) := w.m.prompt | throw (IO.userError "Expected actual browser")
  pure b

private def snap (out : System.FilePath) (name : String) (w : Boxed.Window) : IO Unit := do
  IO.FS.writeFile (out / (name ++ "-scene.json")) (WebWire.resetPacket w.scene Editor.paper).compress

private unsafe def chooseSource (give : Outside.Effects) (w : Boxed.Window) (filter path : String) : IO Boxed.Window := do
  let typed ← play give w filter
  let b ← browser typed
  check (b.view == .sourceWorkspace && (typed.m.browseRows b).length == 1 &&
    (typed.m.browseRows b).head?.any (·.name == path)) "Module filter did not identify actual source"
  click give typed (.prompt Model.browserRow)

private unsafe def focusEntry (give : Outside.Effects) (w : Boxed.Window) (entry : SourceLibrary.Entry) : IO Boxed.Window := do
  let picker ← play give w "<c-j>"
  let b ← browser picker
  check (b.view == .outline) "Actual shortcut did not open notebook outline"
  let filter := (entry.heading.splitOn " ").getLastD entry.heading
  let queried ← play give picker filter
  let b ← browser queried
  let rows := queried.m.browseRows b
  let some index := rows.findIdx? (fun row => row.cell == some entry.id && row.name == entry.heading) |
    throw (IO.userError "Name-filtered outline lacks actual declaration")
  check (index < Boxed.browserCapacity queried.look queried.height b.view) "Name-filtered declaration is not visible"
  click give queried (.prompt (Model.browserRow + index))

/-- Exercise the existing proof disclosure from its real visible target,
not a fold mutation in the test. -/
private def proofPoint (w : Boxed.Window) (path : Path) : IO Point := do
  for (base,piece) in w.presented.placed do
    for (mark,origin,room) in piece.fitted.placed.rooms do
      if let .target .disclosure := mark then
        let point := origin + (⟨room.width.half,0⟩ : Point)
        if (Boxed.hitAt piece point).any (fun hit => hit.target.path == path) then
          let screen := w.origin + base + point
          if screen.x.count ≥ 0 && screen.y.count ≥ 0 &&
              screen.x.count < w.width.count && screen.y.count < w.height.count then return screen
  throw (IO.userError "Missing visible proof disclosure")

/-- Pick an actual rendered local use from the source declaration. -/
private def referencePoint (w : Boxed.Window) (cell : CellId) : IO Point := do
  for (base, piece) in w.presented.placed do
    for (mark, origin, room) in piece.fitted.placed.rooms do
      if let some o := mark.stop? then
        if o.path.contains (.key LeanData.references) && w.m.at? o.path == some (.cell cell) then
          let point : Point := ⟨origin.x + room.width.half, origin.y⟩
          if (Boxed.hitAt piece point).any (fun h => h.target.path == o.path) then
            let screen := w.origin + base + point
            if screen.x.count ≥ 0 && screen.y.count ≥ 0 &&
                screen.x.count < w.width.count && screen.y.count < w.height.count then
              return screen
  throw (IO.userError "No clickable real local reference in focused declaration")

unsafe def main (args : List String) : IO Unit := do
  let [root, out] := args | throw (IO.userError "Usage: native_source_workspace_check TRUSTED_REPO EVIDENCE")
  let out : System.FilePath := out
  IO.FS.createDirAll out
  let ws ← NativeSourceWorkspace.discover root
  check (ws.modules.length > 60 && ["Deui/Field.lean", "Progred/ProjectionFields.lean", "Progred/LeanData.lean",
    "Progred/Display.lean"].all ws.modules.contains) "Workspace did not discover actual implementation modules"
  let rt ← Run.Runtime.load
  let files ← Outside.Files.inMemory
  let give := NativeAuthoring.withAppend (Outside.edits rt (← IO.mkRef {}) (← IO.mkRef []) (← IO.mkRef {}) files .none
    (← Outside.Clipboard.inMemory))
  let give := NativeSourceWorkspace.withWorkspace ws give
  let m : Model := { sourceModules := ws.modules }
  let start : Boxed.Window := { m := m.taken, d := ⟨1,1⟩, width := .ofDevice 1200, height := .ofDevice 900 }
  let initial := (← Outside.given give start).1.sent
  check (!({} : Model).can .sourceWorkspace &&
    (Model.perform initial.reading {} .sourceWorkspace).prompt.isNone) "Workspace had no explicit trust capability"
  let chooser ← chooseMenu give initial .sourceWorkspace
  check ((← browser chooser).view == .sourceWorkspace) "File menu did not open source chooser"
  snap out "module-picker" chooser
  let cancelled ← play give chooser "<esc>"
  sameReading initial cancelled
  let dirty ← play give cancelled "<tab> 7 <enter>"
  check (dirty.m.dirty && !dirty.m.undo.isEmpty) "Expected real edit in previous document"
  let discard ← play give dirty "<c-s-o>"
  check (discard.m.prompt matches some (.discard .sourceWorkspace true)) "Dirty document bypassed discard guard"
  let retained ← click give discard (.prompt Prompt.cancelTag)
  sameReading dirty retained
  let discard ← play give retained "<c-s-o>"
  let chooser ← click give discard (.prompt Prompt.acceptTag)
  sameReading dirty chooser
  check ((← browser chooser).view == .sourceWorkspace) "Discard consent did not open the source chooser"
  let path := "Progred/ProjectionFields.lean"
  let original ← IO.FS.readBinFile (ws.root / path)
  let t0 ← IO.monoMsNow
  let opened ← chooseSource give chooser "ProjectionFields" path
  let openMs := (← IO.monoMsNow) - t0
  if let some (.browse b) := opened.m.prompt then
    throw (IO.userError (b.problem.getD "Source chooser remained open without diagnostic"))
  IO.println s!"Actual native import and initial view: {openMs}ms"
  check (opened.m.prompt.isNone && opened.m.file.isNone && opened.m.preset == .slim && !opened.m.dirty &&
    opened.m.undo.isEmpty && opened.m.redo.isEmpty && opened.m.trail.isEmpty && opened.m.otherTrail.isEmpty &&
    opened.m.focus.isNone && opened.m.otherFocus.isNone) "Module open leaked prior document history or filename"
  let clearPointer ← play give opened "~1195,895"
  snap out "actual-workspace" clearPointer
  let source ← get (LeanData.exportBytes opened.m.doc)
  check (source == original.data.toList) "Actual imported source does not export exactly"
  let entries ← get (SourceLibrary.entries opened.m.doc)
  check ((Graph.outline opened.m).map (·.cell) == entries.map (some ∘ (·.id))) "Outline order differs from actual imported declaration cells"
  let some entry := entries.find? (!·.references.isEmpty) | throw (IO.userError "No real same-module references")
  let some targetId := entry.references.head? | throw (IO.userError "Missing reference target")
  let some target := entries.find? (·.id == targetId) | throw (IO.userError "Reference lacks actual imported definition")
  let index ← chooseMenu give opened .browseOutline
  check ((← browser index).view == .outline) "Navigate menu did not open real outline"
  snap out "actual-outline" index
  let moduleView ← play give index "<esc>"
  let focused ← focusEntry give moduleView entry
  check (focused.m.focus.any (fun f => f.place.start == .cell entry.id && f.path == entry.path) &&
    focused.m.trail.length == 1 && focused.m.selection.isNone) "Outline did not cleanly focus stored declaration"
  sameReading opened focused
  snap out "declaration" focused
  let proof ← proofPoint focused entry.path
  let collapsed ← play give focused s!"@{proof.x.count},{proof.y.count}"
  check (Display.containerClosed collapsed.m.paneFolds entry.path &&
    !((collapsed.presented.pieces.flatMap fun p => plainOf p.fitted.placed).any (·.contains "induction bs")))
    "Actual proof disclosure did not hide its generated proof body"
  sameReading focused collapsed
  let _ ← referencePoint collapsed targetId
  snap out "proof-collapsed" collapsed
  let proof ← proofPoint collapsed entry.path
  let expanded ← play give collapsed s!"@{proof.x.count},{proof.y.count}"
  check (!Display.containerClosed expanded.m.paneFolds entry.path &&
    (expanded.presented.pieces.flatMap fun p => plainOf p.fitted.placed).any (·.contains "induction bs"))
    "Actual proof disclosure did not restore its generated proof body"
  sameReading focused expanded
  let repeated ← focusEntry give focused entry
  check (repeated.m.focus == focused.m.focus && repeated.m.trail.length == focused.m.trail.length) "Re-selecting created duplicate Back entry"
  let p ← referencePoint repeated targetId
  let selected ← play give repeated s!"@{p.x.count},{p.y.count}"
  check (selected.m.selectedCell == some targetId) "Click did not select actual stored reference"
  let linked ← play give selected "<c-g>"
  check (linked.m.focus.any (fun f => f.place.start == .cell targetId && f.path == target.path) &&
    linked.m.trail.length == 2 && linked.m.selection.isNone) "Go to Definition did not focus actual canonical reference target"
  let sourceTree := target.path ++ [.key LeanData.syntaxTree]
  check (linked.m.folds.left.contains (sourceTree, true)) "Canonical focus lost initial source syntax fold"
  snap out "referenced-declaration" linked
  let back ← play give linked "<c-[>"
  check (back.m.focus == focused.m.focus && back.m.selection.map (·.path) == selected.m.selection.map (·.path) &&
    back.m.trail.length == 1) "Back did not return to exact reference site"
  let home ← play give back "<c-[>"
  check (home.m.focus.isNone && home.m.trail.isEmpty) "Back did not return to actual module"
  sameReading opened home
  let chooser ← play give home "<c-s-o>"
  let otherPath := "Progred/LeanData.lean"
  let other ← chooseSource give chooser "LeanData" otherPath
  check (other.m.focus.isNone && other.m.trail.isEmpty && other.m.undo.isEmpty && other.m.redo.isEmpty && other.m.file.isNone)
    "Module switching leaked history"
  let otherBytes ← IO.FS.readBinFile (ws.root / otherPath)
  check ((← get (LeanData.exportBytes other.m.doc)) == otherBytes.data.toList) "Second actual module export differs"

  let save ← play give home "<c-s>"
  let refusedSave ← play give save "<c-a> ProjectionFields.lean <enter>"
  sameReading home refusedSave
  check ((← files.read "ProjectionFields.lean").isOk == false &&
    (match refusedSave.m.prompt with | some (.path true _ problem) => problem.isSome | _ => false))
    "Saving a source reader snapshot could overwrite ordinary Lean source"
  let saved ← play give refusedSave "<c-a> imported.gid <enter>"
  let .ok serialized ← files.read "imported.gid" | throw (IO.userError "File Save did not write GID")
  let .ok loaded ← GidText.parse serialized | throw (IO.userError "Saved graph unreadable")
  check (sameDoc saved.m.doc loaded && (← get (LeanData.exportBytes loaded)) == original.data.toList)
    "Saved graph identity or exact bytes changed"
  let reopen ← play give saved "<c-o>"
  let reopened ← play give reopen "<c-a> imported.gid <enter>"
  sameReading saved reopened
  check (reopened.m.undo.isEmpty && reopened.m.trail.isEmpty && reopened.m.file == some "imported.gid")
    "Saved graph reopen leaked history or wrong filename"
  let expected := Boxed.pieces reopened.setting reopened.m.doc reopened.m.seen reopened.m.selection
  check (reopened.page.pieces.length == expected.length && (reopened.page.pieces.zip expected).all
    (fun (a,b) => a.fitted.extent == b.fitted.extent && a.fitted.occs == b.fitted.occs &&
      plainOf a.fitted.placed == plainOf b.fitted.placed)) "Incremental layout differs from fresh source projection"
  -- A path not belonging to the opted-in workspace is never read.
  let chooser ← play give reopened "<c-s-o>"
  let refused ← NativeSourceWorkspace.respond ws { chooser.m with openAsked := some (.source "../outside.lean") }
  check (sameDoc refused.doc reopened.m.doc && refused.openAsked.isNone &&
    (match refused.prompt with | some (.browse b) => b.problem.isSome | _ => false))
    "Out-of-workspace request was not refused"
  -- A malformed source selected through the real chooser fails in the
  -- isolated native Lean worker and leaves the previous graph in place.
  let badRoot := out / "bad-workspace"
  IO.FS.createDirAll (badRoot / "Progred")
  IO.FS.writeFile (badRoot / "Progred" / "Broken.lean") "def bad : Nat := true\n"
  let badWs ← NativeSourceWorkspace.discover badRoot.toString
  let badGive := NativeSourceWorkspace.withWorkspace badWs (Outside.edits rt (← IO.mkRef {}) (← IO.mkRef [])
    (← IO.mkRef {}) files .none (← Outside.Clipboard.inMemory))
  let badModel : Model := { reopened.m with sourceModules := badWs.modules }
  let badStart : Boxed.Window := {
    m := badModel.taken, d := reopened.d, width := reopened.width, height := reopened.height }
  let badStart := (← Outside.given badGive badStart).1.sent
  let badPicker ← play badGive badStart "<c-s-o>"
  let bad ← chooseSource badGive badPicker "Broken" "Progred/Broken.lean"
  sameReading badStart bad
  check ((← browser bad).problem.isSome && bad.m.openAsked.isNone) "Failed trusted module did not preserve old document"
  -- The same outline is useful on an ordinary structured notebook, not
  -- a source-only navigation feature or a second code editor.
  let .ok ordinaryDoc ← GidText.parse (← IO.FS.readFile (ws.root / "examples/odd-squares.gid")) |
    throw (IO.userError "Ordinary math notebook fixture missing")
  let ordinaryModel : Model := { doc := ordinaryDoc, preset := .slim }
  let ordinaryWindow : Boxed.Window := {
    m := ordinaryModel.taken, d := ⟨1,1⟩, width := .ofDevice 1200, height := .ofDevice 900 }
  let ordinary := (← Outside.given give ordinaryWindow).1.sent
  let some items := Display.notebookEntries? ordinary.m.doc.root | throw (IO.userError "Expected notebook")
  let index ← play give ordinary "<c-j>"
  let b ← browser index
  let rows := index.m.browseRows b
  check (rows.length == items.size && !rows.isEmpty) "Generic math notebook outline missed entries"
  let some { target := .openDefinition first, .. } := rows.head? |
    throw (IO.userError "Ordinary outline row did not have an actual focus")
  let focusedMath ← click give index (.prompt Model.browserRow)
  check (focusedMath.m.focus == some first && focusedMath.m.trail.length == 1) "Ordinary outline failed to focus actual entry"
  let backMath ← play give focusedMath "<c-[>"
  sameReading ordinary backMath
  check (backMath.m.focus.isNone && backMath.m.trail.isEmpty) "Ordinary outline Back changed reading state"
  IO.FS.writeFile (out / "verified.txt") "true\n"
  IO.println s!"Native workspace: {ws.modules.length} modules discovered; {entries.length} actual ordered declarations, exact {source.length} source bytes, local focus/reference/Back, duplicate focus, discard/cancel, module switch and Save/Open passed"

end Progred.NativeSourceWorkspaceCheck

unsafe def main (args : List String) : IO Unit := do
  if let ["--trusted-source-worker", absolute, label, output] := args then
    Progred.NativeSourceWorkspace.worker absolute label output
  else Progred.NativeSourceWorkspaceCheck.main args
