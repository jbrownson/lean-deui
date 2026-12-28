import Progred.NativeSourceWorkspace
import Progred.SourceLibrary
import Progred.NativeAuthoring
import Progred.NativeCheck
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

private unsafe def playEvents (give : Outside.Effects) (start : Boxed.Window) (events : List App.Event)
    (description : String := "event batch") : IO Boxed.Window := do
  let mut w := start
  for e in events do
    let (next, left) ← Outside.given give (← give.input w e)
    check (!left) s!"Selection stranded after {description}"
    check (Deui.run sceneEdits next.frame w.scene == next.scene) "Incremental scene differs from actual scene"
    w := next.sent
    checkWindow w
  return w

private unsafe def play (give : Outside.Effects) (start : Boxed.Window) (keys : String) : IO Boxed.Window :=
  playEvents give start (script keys) keys

private unsafe def enterPath (give : Outside.Effects) (start : Boxed.Window) (path : String) : IO Boxed.Window :=
  playEvents give start (script "<c-a>" ++ [.text path] ++ script "<enter>") "type path"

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

private unsafe def chooseSourceStart (give : Outside.Effects) (w : Boxed.Window) (filter path : String) : IO Boxed.Window := do
  let typed ← play give w filter
  let b ← browser typed
  check (b.view == .sourceWorkspace) "Module filter did not open workspace"
  let some index := (typed.m.browseRows b).findIdx? (·.name == path) |
    throw (IO.userError "Module filter did not identify actual source")
  check (index < Boxed.browserCapacity typed.look typed.height b.view) "Module row is not visible"
  click give typed (.prompt (Model.browserRow + index))

private unsafe def awaitSource (give : Outside.Effects) (start : Boxed.Window) : IO Boxed.Window := do
  let deadline := (← IO.monoMsNow) + 65*1000
  let mut w := start
  repeat
    unless (w.m.prompt matches some (.browse {view := .sourceLoading _ _ _, ..})) do return w
    if (← IO.monoMsNow) ≥ deadline then throw (IO.userError "Native opening card never completed")
    IO.sleep 10
    let (next,left) ← Outside.given give w
    check (!left && Deui.run sceneEdits next.frame w.scene == next.scene)
      "Async source completion differs from actual native scene"
    w := next.sent
    checkWindow w

private unsafe def chooseSource (give : Outside.Effects) (w : Boxed.Window)
    (filter path : String) : IO Boxed.Window := do
  awaitSource give (← chooseSourceStart give w filter path)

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

/-- The compiler metadata is an ordinary first-class graph definition.
    Use the existing browser and Open Definition action, then the generic raw
    projection. No private source-only metadata inspection path is needed. -/
private unsafe def verifyMetadataFollow (give : Outside.Effects) (tool : Boxed.Window)
    (out : System.FilePath) : IO Unit := do
  let moduleDoc := tool.m.doc
  check (LeanData.compilerGraphVersion? moduleDoc == some "Lean4.34/EditorSyntax2")
    "Native source import did not choose detached compiler metadata"
  let some (_,entryValue) := (Display.notebookEntries? moduleDoc.root).bind (·.nth? 0) |
    throw (IO.userError "Missing actual notebook header")
  let .cell blockId := entryValue | throw (IO.userError "Missing actual header cell")
  let some record := moduleDoc.definition? blockId | throw (IO.userError "Missing actual header block")
  let (_,metadata) ← get (LeanAuthoritative.astSlot record)
  let .cell metadataId := metadata | throw (IO.userError "Compiler syntax still inline")
  let some expected := moduleDoc.definition? metadataId | throw (IO.userError "Missing actual detached compiler value")
  let picker ← chooseMenu give tool .browseCells
  let queried ← playEvents give picker [.text metadataId.hex] "exact compiler cell identity"
  let b ← browser queried
  let rows := queried.m.browseRows b
  let some index := rows.findIdx? (fun row => row.cell == some metadataId) |
    throw (IO.userError "Detached metadata omitted from ordinary graph catalog")
  let detail ← click give queried (.prompt (Model.browserRow + index))
  let b ← browser detail
  check (b.view == .definition metadataId []) "Ordinary graph catalog did not inspect stored metadata"
  let some index := (detail.m.browseRows b).findIdx? (fun row => row.name == "Open definition") |
    throw (IO.userError "Detached AST has no generic reachable definition")
  let focused ← click give detail (.prompt (Model.browserRow + index))
  let some focus := focused.m.focus | throw (IO.userError "Raw metadata definition not focused")
  check (focus.place.start == .cell metadataId && focus.path.getLast? == some .follow &&
    moduleDoc.at? focus.path == some expected &&
    moduleDoc.at? focus.path.dropLast == some (.cell metadataId))
    "Generic Follow did not resolve the actual stored metadata occurrence"
  let raw ← chooseMenu give focused .presetRaw
  check (raw.m.preset == .raw && raw.m.at? focus.path == some expected &&
    !raw.presented.pieces.isEmpty) "Generic raw projection could not read detached compiler value"
  sameReading tool raw
  snap out "detached-compiler-raw" raw
  IO.println "Detached compiler metadata: ordinary catalog → Open definition → raw projection, exact value and graph unchanged"

private unsafe def verifyAuthoritativeEdit (give : Outside.Effects) (files : Outside.Files)
    (other : Boxed.Window) (ws : NativeSourceWorkspace.Workspace) (out : System.FilePath) : IO Unit := do
  -- Open another real implementation source directly through the same
  -- workspace. Edit its actual compiler-owned tolerance through a visible
  -- linked source run, check the unsaved graph, and save/reopen it.
  let toolChooser ← play give other "<c-s-o>"
  let toolPath := "Progred/Toolpaths.lean"
  let tool ← chooseSource give toolChooser "Toolpaths" toolPath
  check (LeanData.isAuthoritative tool.m.doc && tool.m.can .checkLean) "Toolpaths did not open authoritatively"
  let toolOriginal ← IO.FS.readBinFile (ws.root / toolPath)
  let toolModule ← get (LeanAuthoritative.decodeEditor tool.m.doc)
  check (toolModule.moduleName == `Progred.Toolpaths &&
    toolModule.decoded.source.toUTF8 == toolOriginal) "Toolpaths source capture differs"
  verifyMetadataFollow give tool out
  let paths ← get (LeanAuthoritative.editablePaths tool.m.doc)
  let some (anchor,owner,token) := paths.find? (fun (_,_,p) => tool.m.doc.at? p == some (.text "1e-12"))
    | throw (IO.userError "Missing actual source-bound editable numeric tolerance")
  let some ⟨.cell ownerId,_⟩ := tool.m.doc.location? owner |
    throw (IO.userError "Missing actual tolerance owner")
  let focal : SourceLibrary.Entry := ⟨ownerId,owner,tool.m.doc.shown tool.m.library ownerId,[]⟩
  let shown ← focusEntry give tool focal
  check (shown.m.focus.any (·.path == owner) &&
    Display.containerClosed shown.m.paneFolds (owner ++ [.key LeanData.syntaxTree])) "Visible source focus not retained"
  let mut point := none
  for (base, piece) in shown.presented.placed do
    for (mark,origin,room) in piece.fitted.placed.rooms do
      if let .textLink link := mark then
        if link.path == token && link.address.anchor == some anchor then
          let p := shown.origin + base + origin + (⟨room.width.half,0⟩ : Point)
          if p.x.count ≥ 0 && p.y.count ≥ 0 && p.x.count < shown.width.count && p.y.count < shown.height.count &&
              (Boxed.textLinkUnder shown.m shown.presented (p - shown.origin)).any (fun (l,_,_) => l == link) then
            point := some p
  let some targetPoint := point | throw (IO.userError "No visible live token link in native imported source")
  snap out "toolpaths-authoritative" shown
  let selected ← play give shown s!"@c:{targetPoint.x.count},{targetPoint.y.count}"
  check (selected.m.focus.any (·.path == token) && sameDoc selected.m.doc tool.m.doc)
    "Visible source token did not focus its real graph field"
  let edited ← play give selected "<c-a> 1e-8 <enter>"
  let some expected := tool.m.doc.set token (.text "1e-8") |
    throw (IO.userError "Missing expected exact graph edit")
  check (sameDoc edited.m.doc expected && edited.m.undo.length == 1 && edited.m.dirty)
    "Native ordinary source edit changed unrelated cells or history"
  let back ← play give edited "<c-[>"
  snap out "toolpaths-edited" back
  let checkCard ← chooseMenu give back .checkLean
  check ((← browser checkCard).view == .checkLean) "Imported source did not offer actual native direct check"
  let checkReport ← click give checkCard (.prompt Model.browserRow)
  let .checkResults result := (← browser checkReport).view | throw (IO.userError "Direct check report missing")
  check (result.checked && result.errors == 0 && sameDoc checkReport.m.doc expected) "Unsaved imported graph did not directly check"
  sameReading back checkReport
  snap out "toolpaths-checked" checkReport
  let finished ← play give checkReport "<esc>"
  let undone ← play give finished "<c-z>"
  check (sameDoc undone.m.doc tool.m.doc && undone.m.redo.length == 1) "Undo did not restore actual imported graph"
  let redone ← play give undone "<c-s-z>"
  check (sameDoc redone.m.doc expected) "Redo did not restore actual imported graph edit"
  let toolSave ← play give redone "<c-s>"
  let toolSaved ← enterPath give toolSave "Toolpaths.lean.gid"
  let .ok toolSerialized ← files.read "Toolpaths.lean.gid" | throw (IO.userError "Native imported graph save did not write")
  let .ok toolRestored ← GidText.parse toolSerialized | throw (IO.userError "Native saved graph unreadable")
  let finalModule ← get (LeanAuthoritative.decodeEditor toolRestored)
  check (sameDoc toolSaved.m.doc expected && sameDoc toolRestored expected &&
    finalModule.decoded.source == toolModule.decoded.source.replace "1e-12" "1e-8" &&
    finalModule.decoded.anchors.map Prod.snd == toolModule.decoded.anchors.map Prod.snd &&
    (← IO.FS.readBinFile (ws.root / toolPath)) == toolOriginal) "Native source Save changed original bytes or graph identity"
  let toolReopen ← play give toolSaved "<c-o>"
  let toolReopened ← enterPath give toolReopen "Toolpaths.lean.gid"
  check (sameDoc toolReopened.m.doc expected && toolReopened.m.file == some "Toolpaths.lean.gid" &&
    toolReopened.m.undo.isEmpty && toolReopened.m.can .checkLean) "Native graph reopen lost authority or identity"
  IO.FS.writeFile (out / "Toolpaths.lean.gid") toolSerialized
  IO.FS.writeFile (out / "Toolpaths-export.lean") finalModule.decoded.source


private unsafe def verifyBroken (give : Outside.Effects) (chooser reopened : Boxed.Window)
    (ws : NativeSourceWorkspace.Workspace) (path : String) (out : System.FilePath) : IO Boxed.Window := do
  -- Failed captures remain readable and exact with an explicit historical
  -- problem, never masquerading as a checked compiler graph or executing
  -- commands after failure. Include a missing import and Unicode/comments.
  let badRoot := out / "bad-workspace"
  IO.FS.createDirAll (badRoot / "Progred")
  let afterFailure := badRoot / "should-not-run.txt"
  let badText := "/-- π · exact comment -/\ndef bad : Nat := true\n#eval IO.FS.writeFile " ++
    reprStr afterFailure.toString ++ " \"not allowed after failed capture\"\n"
  let badBytes := badText.toUTF8
  IO.FS.writeBinFile (badRoot / "Progred" / "Broken.lean") badBytes
  let missing := "import Progred.MissingForNativeReader\n\n-- preserve λ and indentation\ndef unused := 1\n"
  IO.FS.writeFile (badRoot / "Progred" / "Missing.lean") missing
  let badRootCard ← click give chooser (.prompt Model.browserSourceFolder)
  let badPicker ← enterPath give badRootCard badRoot.toString
  check ((← browser badPicker).view == .sourceWorkspace &&
    badPicker.m.sourceModules == ["Progred/Broken.lean","Progred/Missing.lean"])
    "Could not replace catalog from actual folder card"
  let staleCatalog ← NativeSourceWorkspace.respond ws { badPicker.m with openAsked := some (.source path) }
  check (sameDoc staleCatalog.doc reopened.m.doc && staleCatalog.openAsked.isNone)
    "Old workspace trust retained after replacing its folder"
  let bad ← chooseSource give badPicker "Broken" "Progred/Broken.lean"
  check (bad.m.prompt.isNone && !LeanData.isAuthoritative bad.m.doc &&
    !bad.m.can .checkLean && (LeanData.importProblem? bad.m.doc).isSome &&
    (← get (LeanData.exportBytes bad.m.doc)) == badBytes.data.toList &&
    !(← afterFailure.pathExists) && bad.m.file.isNone && bad.m.undo.isEmpty)
    "Failed elaboration lost bytes, executed unread source, or claimed authority"
  snap out "failed-source-snapshot" bad
  let badOutline ← play give bad "<c-j>"
  snap out "failed-source-outline" badOutline
  let badFolder ← play give bad "<c-s-o>"
  let missingGraph ← chooseSource give badFolder "Missing" "Progred/Missing.lean"
  check (missingGraph.m.prompt.isNone && !LeanData.isAuthoritative missingGraph.m.doc &&
    !missingGraph.m.can .checkLean && (LeanData.importProblem? missingGraph.m.doc).isSome &&
    (← get (LeanData.exportBytes missingGraph.m.doc)) == missing.toUTF8.data.toList)
    "Missing import could not be read exactly as a visibly non-authoritative snapshot"
  return bad

private unsafe def verifyMixed (give : Outside.Effects) (work : NativeSourceWorkspace.SourceWork)
    (savedDirect : Boxed.Window)
    (restoredDirect : Document) (serializedDirect : String) (badDoc : Document)
    (directRoot marker out : System.FilePath) : IO Unit := do
  -- Saved .lean.gid and ordinary .lean with the same stem are both
  -- discoverable, never silently substituted for one another. Opening
  -- the saved graph uses the exact file and identities, no elaboration.
  let onDisk := directRoot / "Ordinary.lean.gid"
  let legacyDisk := directRoot / "Legacy.lean.gid"
  IO.FS.writeFile onDisk serializedDirect
  -- Also exercise an ordinary legacy source snapshot stored with a .lean.gid name.
  IO.FS.writeFile legacyDisk (GidText.write badDoc Builtin.library)
  let mixed ← NativeSourceWorkspace.discover directRoot.toString
  check (mixed.modules == ["Legacy.lean.gid","Ordinary.lean","Ordinary.lean.gid"]) "Mixed workspace hid a source representation"
  let chooseFolder ← play give savedDirect "<c-s-o>"
  let mixedPicker ← enterPath give chooseFolder directRoot.toString
  check ((← browser mixedPicker).view == .sourceWorkspace && mixedPicker.m.sourceModules == mixed.modules)
    "Actual mixed workspace picker lacks both representations"
  snap out "mixed-picker" mixedPicker
  let existing ← chooseSource give mixedPicker "Ordinary" "Ordinary.lean.gid"
  check (existing.m.file == some onDisk.toString && sameDoc existing.m.doc restoredDirect &&
    existing.m.can .checkLean && !existing.m.dirty && existing.m.undo.isEmpty &&
    (← IO.FS.readFile marker) == "confirmed") "Saved authoritative graph was reimported or executed"
  let legacyPicker ← play give existing "<c-s-o>"
  let legacy ← chooseSource give legacyPicker "Legacy" "Legacy.lean.gid"
  check (legacy.m.file == some legacyDisk.toString && sameDoc legacy.m.doc badDoc &&
    !legacy.m.can .checkLean && !legacy.m.dirty) "Legacy saved source snapshot could not reopen"

  -- Observe the actual child begin trusted compile-time IO, cancel its
  -- opening card, wait until the host reaps it, and confirm it cannot
  -- complete the later marker or install a stale document.
  let slow := directRoot / "Slow.lean"
  let started := directRoot / "slow-started.txt"
  let finished := directRoot / "slow-finished.txt"
  let text := "#eval (do\n  IO.FS.writeFile " ++ reprStr started.toString ++ " \"started\"\n" ++
    "  IO.sleep 5000\n  IO.FS.writeFile " ++ reprStr finished.toString ++ " \"finished\" : IO Unit)\n"
  IO.FS.writeFile slow text
  let dialog ← chooseMenu give legacy .import_
  let trust ← enterPath give dialog slow.toString
  let mut pending ← click give trust (.prompt Model.browserRow)
  let waitStart := (← IO.monoMsNow)
  while !(← started.pathExists) do
    check ((← IO.monoMsNow) - waitStart < 10000) "Slow trusted child never started"
    check ((← browser pending).view matches .sourceLoading _ _ _) "Slow child completed before actual start marker"
    IO.sleep 20
    pending := (← Outside.given give pending).1.sent
  let cancelled ← click give pending (.prompt Prompt.cancelTag)
  sameReading legacy cancelled
  let mut current := cancelled
  let cancelStart ← IO.monoMsNow
  while ← work.busy do
    check ((← IO.monoMsNow) - cancelStart < 5000) "Cancelled source child did not stop"
    IO.sleep 20
    current := (← Outside.given give current).1.sent
  sameReading legacy current
  check (current.m.prompt.isNone && current.m.file == some legacyDisk.toString &&
    !(← finished.pathExists)) "Cancelled trusted child installed a document or continued later source IO"
  IO.println s!"Actually running source child cancelled and reaped: {(← IO.monoMsNow) - cancelStart}ms"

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
  let give := NativeCheck.withCheck give
  let held ← IO.mkRef (none : Option NativeSourceWorkspace.Workspace)
  let work ← NativeSourceWorkspace.SourceWork.new
  let give := NativeSourceWorkspace.withWorkspace held work give
  -- Exactly the no-argument native capability: no initial workspace or
  -- projection mode, no imported graph, and no compiler call at launch.
  let m := NativeSourceWorkspace.available {} ws.root.toString
  let start : Boxed.Window := { m := m.taken, d := ⟨1,1⟩, width := .ofDevice 1200, height := .ofDevice 900 }
  let initial := (← Outside.given give start).1.sent
  check (!({} : Model).can .sourceWorkspace &&
    (Model.perform initial.reading {} .sourceWorkspace).prompt.isNone) "Workspace had no explicit trust capability"
  check (initial.m.sourceModules.isEmpty && initial.m.sourceFolder.isNone && (← held.get).isNone &&
    initial.m.can .sourceWorkspace) "Native launch implicitly enabled source trust or disabled File menu"
  let folder ← chooseMenu give initial .sourceWorkspace
  let b ← browser folder
  check (b.view == .sourceWorkspacePath && b.query.text == ws.root.toString &&
    (folder.m.browseRows b).length == 1) "File menu did not present an explicit workspace path"
  snap out "workspace-trust" folder
  let cancelled ← click give folder (.prompt Prompt.cancelTag)
  sameReading initial cancelled
  check (cancelled.m.prompt.isNone && (← held.get).isNone && cancelled.m.sourceModules.isEmpty)
    "Cancel granted workspace trust"
  let stale ← NativeSourceWorkspace.respondRoot held { cancelled.m with openAsked := some (.sourceRoot ws.root.toString) }
  check ((← held.get).isNone && stale.openAsked.isNone && sameDoc cancelled.m.doc stale.doc)
    "A workspace request without a current trust card granted trust"
  let dirty ← play give cancelled "<tab> 7 <enter>"
  check (dirty.m.dirty && !dirty.m.undo.isEmpty) "Expected real edit in previous document"
  let discard ← play give dirty "<c-s-o>"
  check (discard.m.prompt matches some (.discard .sourceWorkspace true)) "Dirty document bypassed discard guard"
  let retained ← click give discard (.prompt Prompt.cancelTag)
  sameReading dirty retained
  let discard ← play give retained "<c-s-o>"
  let folder ← click give discard (.prompt Prompt.acceptTag)
  sameReading dirty folder
  check ((← browser folder).view == .sourceWorkspacePath) "Discard consent bypassed explicit folder choice"
  let wrongFolder ← enterPath give folder (out / "missing-folder").toString
  sameReading dirty wrongFolder
  check ((← browser wrongFolder).problem.isSome && (← held.get).isNone && wrongFolder.m.sourceModules.isEmpty)
    "Bad folder changed trust or lost the old document"
  -- Type a real path using the actual field, then click the marked trust
  -- button. The folder text is independent of the graph.
  let typed ← playEvents give wrongFolder (script "<c-a>" ++ [.text ws.root.toString]) "workspace path"
  let chooser ← click give typed (.prompt Model.browserRow)
  sameReading dirty chooser
  check ((← browser chooser).view == .sourceWorkspace &&
    chooser.m.sourceFolder == some ws.root.toString && chooser.m.sourceModules == ws.modules &&
    (← held.get).any (·.root == ws.root)) "Trust action did not establish the selected source catalog"
  snap out "module-picker" chooser
  let switchFolder ← click give chooser (.prompt Model.browserSourceFolder)
  check ((← browser switchFolder).view == .sourceWorkspacePath) "Catalog did not offer changing its folder"
  let stay ← play give switchFolder "<esc>"
  sameReading dirty stay
  check (stay.m.sourceFolder == some ws.root.toString && (← held.get).any (·.root == ws.root))
    "Cancel changed trusted workspace"
  let discard ← play give stay "<c-s-o>"
  let chooser ← click give discard (.prompt Prompt.acceptTag)
  check ((← browser chooser).view == .sourceWorkspace) "Trusted catalog did not reopen"
  -- Start a real slow module, acknowledge it without waiting for capture,
  -- then cancel and choose a different module while retaining dirty history.
  let tStart ← IO.monoMsNow
  let pending ← chooseSourceStart give chooser "LeanData" "Progred/LeanData.lean"
  IO.println s!"Native async import acknowledgement: {(← IO.monoMsNow) - tStart}ms"
  check ((← browser pending).view matches .sourceLoading _ _ _) "Actual source choice did not show a loading card"
  sameReading dirty pending
  snap out "source-opening" pending
  let (pending,_) ← Outside.given give pending
  let pending := pending.sent
  check (← work.busy) "Source worker was not queued/running"
  let cancelled ← play give pending "<esc>"
  sameReading dirty cancelled
  check cancelled.m.prompt.isNone "Escape did not cancel source open"
  let discard ← play give cancelled "<c-s-o>"
  let chooser ← click give discard (.prompt Prompt.acceptTag)
  let path := "Progred/ProjectionFields.lean"
  let original ← IO.FS.readBinFile (ws.root / path)
  let t0 ← IO.monoMsNow
  let opened ← chooseSource give chooser "ProjectionFields" path
  let openMs := (← IO.monoMsNow) - t0
  if let some (.browse b) := opened.m.prompt then
    throw (IO.userError (b.problem.getD "Source chooser remained open without diagnostic"))
  IO.println s!"Actual native import and initial view: {openMs}ms"
  check (opened.m.prompt.isNone && opened.m.file.isNone && opened.m.preset == .all && !opened.m.dirty &&
    opened.m.undo.isEmpty && opened.m.redo.isEmpty && opened.m.trail.isEmpty && opened.m.otherTrail.isEmpty &&
    opened.m.focus.isNone && opened.m.otherFocus.isNone) "Module open leaked prior document history or filename"
  let clearPointer ← play give opened "~1195,895"
  snap out "actual-workspace" clearPointer
  check (LeanData.isAuthoritative opened.m.doc && opened.m.can .checkLean &&
    opened.m.suggestedSaveName == "ProjectionFields.lean.gid") "Native source still opened as a snapshot"
  let decoded ← get (LeanAuthoritative.decodeEditor opened.m.doc)
  check (decoded.moduleName == `Progred.ProjectionFields && decoded.file == (ws.root / path).toString)
    "Trusted workspace selected the wrong compiler module identity"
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
  let other ← chooseSource give chooser otherPath otherPath
  check (other.m.focus.isNone && other.m.trail.isEmpty && other.m.undo.isEmpty && other.m.redo.isEmpty && other.m.file.isNone)
    "Module switching leaked history"
  check (LeanData.isAuthoritative other.m.doc && other.m.can .checkLean)
    "Second production source fell back to a snapshot"
  let otherBytes ← IO.FS.readBinFile (ws.root / otherPath)
  check ((← get (LeanData.exportBytes other.m.doc)) == otherBytes.data.toList) "Second actual module export differs"

  verifyAuthoritativeEdit give files other ws out
  let save ← play give home "<c-s>"
  let refusedSave ← play give save "<c-a> ProjectionFields.lean <enter>"
  sameReading home refusedSave
  check ((← files.read "ProjectionFields.lean").isOk == false &&
    (match refusedSave.m.prompt with | some (.path .save _ problem) => problem.isSome | _ => false))
    "Saving a source reader snapshot could overwrite ordinary Lean source"
  let refusedGid ← play give refusedSave "<c-a> imported.gid <enter>"
  sameReading home refusedGid
  check ((← files.read "imported.gid").isOk == false) "Authoritative save accepted an ambiguous extension"
  let saved ← play give refusedGid "<c-a> imported.lean.gid <enter>"
  let .ok serialized ← files.read "imported.lean.gid" | throw (IO.userError "File Save did not write GID")
  let .ok loaded ← GidText.parse serialized | throw (IO.userError "Saved graph unreadable")
  check (sameDoc saved.m.doc loaded && (← get (LeanData.exportBytes loaded)) == original.data.toList)
    "Saved graph identity or exact bytes changed"
  let reopen ← play give saved "<c-o>"
  let reopened ← play give reopen "<c-a> imported.lean.gid <enter>"
  sameReading saved reopened
  check (reopened.m.undo.isEmpty && reopened.m.trail.isEmpty && reopened.m.file == some "imported.lean.gid")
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
  let bad ← verifyBroken give chooser reopened ws path out
  -- File > Open is the normal artifact path, not a source editor mode.
  -- A real #eval marker proves neither selecting a file nor cancelling its
  -- trust card enters the compiler. Only the confirmed source import does.
  let directRoot := out / "direct source"
  IO.FS.createDirAll directRoot
  let directFile := directRoot / "Ordinary.lean"
  let marker := directRoot / "checked.txt"
  let markerName := reprStr marker.toString
  let directText := "/-- λμ · exact Unicode comment -/\ndef exampleCount : Nat := 7\n" ++
    "#eval (do\n  let path : System.FilePath := " ++ markerName ++
    "\n  let previous ← if ← path.pathExists then IO.FS.readFile path else pure \"\"\n  IO.FS.writeFile path (previous ++ \"confirmed\") : IO Unit)\n"
  IO.FS.writeFile directFile directText
  let directBytes ← IO.FS.readBinFile directFile
  let directCatalog ← NativeSourceWorkspace.discover directRoot.toString
  check (directCatalog.modules == ["Ordinary.lean"] && !(← marker.pathExists))
    "Discovery ran source elaboration"
  let directStart := (← Outside.given give { start with m := m.taken }).1.sent
  let ordinary ← chooseMenu give directStart .open_
  let refused ← enterPath give ordinary directFile.toString
  sameReading directStart refused
  check ((refused.m.prompt matches some (.path .open_ _ (some _))) && !(← marker.pathExists))
    "Ordinary Open implicitly imported and executed a Lean source"
  let ordinary ← play give refused "<esc>"
  let fileDialog ← chooseMenu give ordinary .import_
  let trust ← enterPath give fileDialog directFile.toString
  let b ← browser trust
  check (b.view == .sourceFile directFile.toString && !(← marker.pathExists))
    "Import did not request per-file trust before compiling"
  snap out "file-trust" trust
  let mismatched ← NativeSourceWorkspace.respondFile { trust.m with
    openAsked := some (.sourceFile (directRoot / "Other.lean").toString) }
  check (sameDoc mismatched.doc trust.m.doc && mismatched.openAsked.isNone && !(← marker.pathExists))
    "Source card accepted mismatched consent path"
  let cancelled ← click give trust (.prompt Prompt.cancelTag)
  sameReading directStart cancelled
  check (!(← marker.pathExists) && cancelled.m.prompt.isNone)
    "Cancel imported the untrusted file"
  let forged ← NativeSourceWorkspace.respondFile { cancelled.m with openAsked := some (.sourceFile directFile.toString) }
  check (sameDoc forged.doc cancelled.m.doc && forged.openAsked.isNone && !(← marker.pathExists))
    "Source file import ran without its still-current trust card"
  let dirtyDirect ← play give cancelled "<tab> 7 <enter>"
  check dirtyDirect.m.dirty "Direct Import fixture was not edited"
  let discardDirect ← chooseMenu give dirtyDirect .import_
  check (discardDirect.m.prompt matches some (.discard .import_ true))
    "Direct Import bypassed dirty-document discard guard"
  let retainedDirect ← click give discardDirect (.prompt Prompt.cancelTag)
  sameReading dirtyDirect retainedDirect
  let discardDirect ← chooseMenu give retainedDirect .import_
  let fileDialog ← click give discardDirect (.prompt Prompt.acceptTag)
  let trust ← enterPath give fileDialog directFile.toString
  sameReading dirtyDirect trust
  let retainedDirect ← click give trust (.prompt Prompt.cancelTag)
  sameReading dirtyDirect retainedDirect
  check (!(← marker.pathExists) && retainedDirect.m.dirty)
    "Cancel after dirty guard imported Lean or lost edits"
  -- Also drive the actual asynchronous platform file-answer protocol, using
  -- a deterministic native chooser answer at the SDL boundary. The card,
  -- source worker, graph and interaction are all real.
  let answers ← IO.mkRef (some (.ok (some directFile.toString)) : Option (Except String (Option String)))
  let dialogs : Outside.Dialogs := {
    file := fun _ _ => pure true
    answer := do
      let previous ← answers.get
      answers.set none
      return previous
    ask := fun _ _ => pure none }
  let nativeWork ← NativeSourceWorkspace.SourceWork.new
  let nativeGive := NativeSourceWorkspace.withWorkspace (← IO.mkRef none) nativeWork (Outside.edits rt
    (← IO.mkRef {}) (← IO.mkRef []) (← IO.mkRef {}) files dialogs (← Outside.Clipboard.inMemory))
  let nativeStart := (← Outside.given nativeGive { start with m := m.taken }).1.sent
  let trust ← chooseMenu nativeGive nativeStart .import_
  let (trust, _) ← Outside.given nativeGive trust
  let trust := trust.sent
  check ((← browser trust).view == .sourceFile directFile.toString && !(← marker.pathExists))
    "Platform chooser answer bypassed the file trust card"
  let direct ← awaitSource nativeGive (← click nativeGive trust (.prompt Model.browserRow))
  if let some (.browse b) := direct.m.prompt then
    throw (IO.userError (b.problem.getD "Confirmed file import didn't complete"))
  check ((← marker.pathExists) && (← IO.FS.readFile marker) == "confirmed" &&
    (← get (LeanData.exportBytes direct.m.doc)) == directBytes.data.toList &&
    direct.m.file.isNone && !direct.m.dirty && direct.m.preset == .all &&
    direct.m.sourceFolder.isNone && direct.m.sourceModules.isEmpty && LeanData.isAuthoritative direct.m.doc)
    "File import was not an exact untitled graph independent of workspace trust"
  snap out "direct-import" direct
  -- Attempting to save a direct source import back over .lean is refused.
  -- Reuse the card-based file path fallback for the save operation.
  let saveDirect ← play give direct "<c-s>"
  let refusedDirect ← enterPath give saveDirect directFile.toString
  sameReading direct refusedDirect
  check ((← files.read directFile.toString).isOk == false &&
    (← IO.FS.readBinFile directFile) == directBytes &&
    (match refusedDirect.m.prompt with | some (.path .save _ p) => p.isSome | _ => false))
    "Direct source snapshot could overwrite ordinary Lean source"
  let savedDirect ← enterPath give refusedDirect "Ordinary.lean.gid"
  let .ok serializedDirect ← files.read "Ordinary.lean.gid" |
    throw (IO.userError "Direct source snapshot did not save as GID")
  let .ok restoredDirect ← GidText.parse serializedDirect |
    throw (IO.userError "Saved direct source snapshot did not parse")
  check (sameDoc savedDirect.m.doc restoredDirect &&
    (← get (LeanData.exportBytes restoredDirect)) == directBytes.data.toList)
    "Direct snapshot Save As lost graph identity or source bytes"
  verifyMixed give work savedDirect restoredDirect serializedDirect bad.m.doc directRoot marker out
  -- The same outline is useful on an ordinary structured notebook, not
  -- a source-only navigation feature or a second code editor.
  let .ok ordinaryDoc ← GidText.parse (← IO.FS.readFile (ws.root / "examples/odd-squares.gid")) |
    throw (IO.userError "Ordinary math notebook fixture missing")
  let ordinaryModel : Model := { doc := ordinaryDoc }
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
  IO.println s!"Native workspace: {ws.modules.length} modules discovered; {entries.length} actual ordered declarations, exact {source.length} source bytes, local focus/reference/Back, duplicate focus, discard/cancel, module switch, direct source authority/edit/check, exact failed-source fallback, mixed catalog, no re-execution, generic outline and Save/Open passed"

/-- Isolate one ordinary source open through the actual native AsyncEval
    host, without retaining earlier source documents in a regression stack. -/
unsafe def openBench (absolute : String) : IO Unit := do
  let rt ← Run.Runtime.load
  let async ← Outside.AsyncEval.new
  let files ← Outside.Files.inMemory
  let work ← NativeSourceWorkspace.SourceWork.new
  let host := Outside.editsAsync rt (← IO.mkRef []) (← IO.mkRef {}) async files .none
    (← Outside.Clipboard.inMemory)
  let give := NativeSourceWorkspace.withWorkspace (← IO.mkRef none) work host
  let m := NativeSourceWorkspace.available {} (← IO.currentDir).toString
  let start : Boxed.Window := {m := m.taken,d := ⟨1,1⟩,width := .ofDevice 1200,height := .ofDevice 900}
  let initial := (← Outside.given give start).1.sent
  let dialog ← chooseMenu give initial .import_
  let trust ← enterPath give dialog absolute
  let t ← IO.monoMsNow
  let pending ← click give trust (.prompt Model.browserRow)
  let ack := (← IO.monoMsNow) - t
  check ((← browser pending).view matches .sourceLoading _ _ _) "Async native host failed to acknowledge source opening"
  IO.println s!"Async native source acknowledgement: {ack}ms"
  let installed ← awaitSource give pending
  let install := (← IO.monoMsNow) - t
  check (LeanData.isAuthoritative installed.m.doc && installed.m.prompt.isNone)
    "Actual single native source load failed compiler authority"
  IO.println s!"Async native document installed: {install}ms; {installed.m.doc.cells.size} cells"
  let mut w := installed
  while ← async.busy do
    check ((← IO.monoMsNow) - t < 65000) "Actual native source projection did not settle"
    IO.sleep 10
    w := (← Outside.given give w).1.sent
  checkWindow w
  IO.println s!"Async native graph and projection settled: {(← IO.monoMsNow) - t}ms"

/-- Measure the actual saved-graph File → Open flow in a fresh native process.
Only the path-entry key triggers the load; time the real host, layout update,
selection settle and frame independently, not a simulated sparse document. -/
unsafe def savedOpenBench (absolute : String) : IO Unit := do
  let rt ← Run.Runtime.load
  let async ← Outside.AsyncEval.new
  let work ← NativeSourceWorkspace.SourceWork.new
  let host := Outside.editsAsync rt (← IO.mkRef []) (← IO.mkRef {}) async .onDisk .none
    (← Outside.Clipboard.inMemory)
  let give := NativeSourceWorkspace.withWorkspace (← IO.mkRef none) work host
  let m := NativeSourceWorkspace.available {} (← IO.currentDir).toString
  let start : Boxed.Window := {m := m.taken,d := ⟨1,1⟩,width := .ofDevice 1200,height := .ofDevice 900}
  let initial := (← Outside.given give start).1.sent
  let dialog ← chooseMenu give initial .open_
  let typed ← playEvents give dialog (script "<c-a>" ++ [.text absolute]) "type saved path"
  let [enter] := script "<enter>" | throw (IO.userError "Expected a single enter event")
  let t ← IO.monoMsNow
  let candidate ← give.input typed enter
  let submitted ← IO.monoMsNow
  let edits ← give.respond candidate.m
  let loaded ← IO.monoMsNow
  let edited := candidate.edited edits
  let laid ← IO.monoMsNow
  -- Force the result by accessing the model and the derived pieces.
  let w := edited.settled.pruneView
  let scene := w.scene
  let sceneCount := (WebWire.resetPacket scene Editor.paper).compress.utf8ByteSize
  let initialMs := (← IO.monoMsNow)-t
  check (LeanData.isAuthoritative w.m.doc && w.m.file == some absolute && w.m.prompt.isNone)
    "Actual File Open did not preserve authoritative saved graph"
  IO.println s!"Saved graph: event {submitted-t}ms; host read {loaded-submitted}ms; derived layout {laid-loaded}ms; first scene {initialMs}ms; {w.m.doc.cells.size} cells; frame bytes {sceneCount}"
  let mut w := w.sent
  while ← async.busy do
    check ((← IO.monoMsNow)-t < 65000) "Saved graph projection did not settle"
    IO.sleep 10
    w := (← Outside.given give w).1.sent
  checkWindow w
  IO.println s!"Saved graph settled: {(← IO.monoMsNow)-t}ms"
  let source ← get (LeanData.exportBytes w.m.doc)
  IO.println s!"Exact exported source length: {source.length}"

/-- Compare the existing human-readable compact encoding and the
    binderless *same grammar* transport on an actual captured implementation
    module. Exact graph and decoded compiler semantics are the gate; timings
    are reported rather than baked into brittle machine-specific assertions. -/
unsafe def transportBench (absolute : String) : IO Unit := do
  Lean.enableInitializersExecution
  let beside := (← IO.appPath).parent.bind (·.parent) |>.map (· / "lib" / "lean")
  Lean.initSearchPath (← Lean.findSysroot) beside.toList
  let bytes ← IO.FS.readBinFile absolute
  let some source := String.fromUTF8? bytes | throw (IO.userError "Invalid source UTF-8")
  let moduleName ← Lean.moduleNameOfFileName ⟨absolute⟩ (some (← IO.currentDir))
  let mut start ← IO.monoMsNow
  let capture ← LeanCompile.captureSource absolute source moduleName true
  check capture.problem.isNone "Actual benchmark source failed capture"
  IO.println s!"Trusted source capture: {(← IO.monoMsNow) - start}ms; {capture.commands.size} commands; {capture.refs.length} resolved use positions"
  start ← IO.monoMsNow
  let raw ← LeanSyntax.makeDocument absolute moduleName source capture.header capture.commands
  IO.println s!"Full source syntax graph: {(← IO.monoMsNow) - start}ms"
  start ← IO.monoMsNow
  let editor ← get (LeanAuthoritative.toEditor raw capture.refs (some absolute))
  IO.println s!"Authoritative editable graph: {(← IO.monoMsNow) - start}ms; {editor.cells.size} cells"
  start ← IO.monoMsNow
  let decoded ← get (LeanAuthoritative.decodeEditor editor)
  LeanCompile.assertCommands capture.header capture.commands decoded
  LeanCompile.checkByteExport decoded bytes
  IO.println s!"Direct Syntax and bytes verified: {(← IO.monoMsNow) - start}ms"
  for (kind,encode) in [("named",fun d => GidText.writeCompact d Builtin.library),
      ("ids",GidText.writeCompactIds)] do
    start ← IO.monoMsNow
    let storage ← IO.mkRef (encode editor)
    let payload ← storage.get
    let writeMs := (← IO.monoMsNow) - start
    IO.println s!"{kind} write: {writeMs}ms; {payload.utf8ByteSize} bytes"
    start ← IO.monoMsNow
    let reread ← get (← GidText.parse payload)
    let readMs := (← IO.monoMsNow) - start
    check (sameDoc reread editor) "Transport changed graph"
    IO.println s!"{kind} read: {readMs}ms; exact graph"

end Progred.NativeSourceWorkspaceCheck

unsafe def main (args : List String) : IO Unit := do
  if let ["--trusted-source-worker", absolute, label, output] := args then
    Progred.NativeSourceWorkspace.worker absolute label output
  else if let ["--trusted-check-worker", input, output] := args then
    Progred.NativeCheck.worker input output
  else if let ["--source-open-bench", absolute] := args then
    Progred.NativeSourceWorkspaceCheck.openBench absolute
  else if let ["--saved-graph-open-bench", absolute] := args then
    Progred.NativeSourceWorkspaceCheck.savedOpenBench absolute
  else if let ["--source-transport-bench", absolute] := args then
    Progred.NativeSourceWorkspaceCheck.transportBench absolute
  else Progred.NativeSourceWorkspaceCheck.main args
