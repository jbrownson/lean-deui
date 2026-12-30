import Progred.NativeEquationSwap
import Progred.LeanSequence
import Progred.NativeSourceWorkspace
import Progred.SourceLibrary
import Progred.NativeAuthoring
import Progred.NativeCheck
import Progred.NativeExport
import Progred.KindAuthoring
import Progred.ProjectionStarter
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

private def outlineEntry? (w : Boxed.Window) (name : String) : Option SourceLibrary.Entry := do
  let row ← (Graph.outline w.m).find? (·.name == name)
  let .openDefinition focus := row.target | none
  let id ← row.cell
  return ⟨id,focus.path,row.name,[]⟩

private def sourceRows (w : Boxed.Window) : List String :=
  w.presented.pieces.flatMap fun p => plainOf p.fitted.placed

private def normalizedLine (s : String) : String :=
  String.intercalate " " ((s.splitOn " ").filter (!·.isEmpty))

private def equationArrows (w : Boxed.Window) : List Point :=
  w.presented.placed.flatMap fun (base,piece) =>
    (bitsOf piece.fitted.placed).filterMap fun (p,s) =>
      if s == "=>" then some (base + p) else none

/-- Six actual same-line-coded faces are six real parser alternatives, not
a text split or invented list of cases. The ordinary native outline opens
the existing declaration; every arrow occupies its own visual baseline. -/
private unsafe def verifyEquationSource (give : Outside.Effects) (tool : Boxed.Window)
    (out : System.FilePath) : IO Unit := do
  let some entry := outlineEntry? tool "def Face.inverse" |
    throw (IO.userError "Missing actual production equation declaration")
  let some record := tool.m.doc.definition? entry.id | throw (IO.userError "Missing actual equation record")
  let some piece := LeanData.blockPiece? record | throw (IO.userError "Malformed equation record")
  let some equation := LeanData.equationDeclaration? piece |
    throw (IO.userError "Actual Face.inverse did not match compiler equation shape")
  check (equation.bytes == piece.bytes && !equation.proof) "Equation parser changed source bytes"
  let shown ← focusEntry give tool entry
  let lines := (sourceRows shown).map normalizedLine
  let cases := lines.filter (·.startsWith "|")
  check (cases == ["| .top => .top","| .bottom => .bottom","| .right => .left",
      "| .left => .right","| .front => .back","| .back => .front"])
    ("Actual equation projection did not retain six ordered case rows: " ++ reprStr cases)
  let arrows := equationArrows shown
  check (arrows.length == 6 && (arrows.map (·.y.count)).eraseDups.length == 6 &&
    (arrows.map (·.x.count)).eraseDups.length == 1) "Actual equation arrows not aligned on six distinct baselines"
  sameReading tool shown
  snap out "lean-equation-production" shown
  IO.println "Actual Face.inverse: six parser-authorized case rows, aligned arrows, exact graph/source unchanged"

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
  let toolPath := "Progred/Toolpaths.lean.gid"
  let tool ← chooseSource give toolChooser "Toolpaths.lean.gid" toolPath
  check (LeanData.isAuthoritative tool.m.doc && tool.m.can .checkLean) "Toolpaths did not open authoritatively"
  let toolOriginal ← IO.FS.readBinFile (ws.root / toolPath)
  let originalDoc ← get (← GidText.parse ((String.fromUTF8? toolOriginal).getD ""))
  check (sameDoc tool.m.doc originalDoc && tool.m.file == some (ws.root / toolPath).toString)
    "Actual Toolpaths authority did not open exactly"
  let toolModule ← get (LeanAuthoritative.decodeEditor tool.m.doc)
  check (toolModule.moduleName == `Progred.Toolpaths &&
    toolModule.decoded.source.toUTF8.data.toList == (← get (LeanData.exportBytes originalDoc)) &&
    (← IO.FS.readBinFile (ws.root / ".lake/build/gid-direct-input/Progred/Toolpaths.lean.gid")) == toolOriginal &&
    !(← (ws.root / ".lake/build/gid-source/Progred/Toolpaths.lean").pathExists)) "Toolpaths direct source authority differs"
  verifyEquationSource give tool out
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
  let toolSave ← chooseMenu give redone .saveAs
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

/-- A real mathematical example imported through the same ordinary source
flow: the definition, recursive equation proof, and nested RHS lambda
arrow are actual Lean parser Syntax. Actual physical links and proof
disclosure exercise the standard native editor, without a separate reader. -/
private unsafe def verifyEquationMath (give : Outside.Effects) (start : Boxed.Window)
    (ws : NativeSourceWorkspace.Workspace) (out : System.FilePath) : IO Unit := do
  let file := (ws.root / "examples/EquationMath.lean").toString
  let original ← IO.FS.readBinFile file
  let form ← chooseMenu give start .import_
  let trust ← enterPath give form file
  let math ← awaitSource give (← click give trust (.prompt Model.browserRow))
  check (LeanData.isAuthoritative math.m.doc && math.m.file.isNone &&
    (← get (LeanData.exportBytes math.m.doc)) == original.data.toList)
    "Mathematical source failed exact native import"
  let some tally := outlineEntry? math "def tally" |
    throw (IO.userError "Missing actual sum declaration")
  let some law := outlineEntry? math "theorem tally_append" |
    throw (IO.userError "Missing actual recursive proof")
  let some twice := outlineEntry? math "def mapTwice" |
    throw (IO.userError "Missing nested-lambda equation declaration")
  let defView ← focusEntry give math tally
  let defLines := (sourceRows defView).map normalizedLine
  check (defLines.any (·.contains "| [] => 0") &&
    defLines.any (·.contains "| x :: xs => x + tally xs") &&
    defLines.any (·.contains "-- Peel one entry"))
    ("Math equation proof lost a case or inter-case comment: " ++ reprStr defLines)
  snap out "lean-equation-math-definition" defView
  let proofView ← focusEntry give math law
  let proofLines := (sourceRows proofView).map normalizedLine
  check (proofLines.any (·.contains "Proof cases") &&
    proofLines.any (·.contains "| [], ys") && proofLines.any (·.contains "| x :: xs, ys") &&
    proofLines.any (·.contains ": (xs ys : List Nat) →") &&
    proofLines.any (fun line => line.startsWith "tally (xs ++ ys) = tally xs + tally ys") &&
    proofLines.any (·.contains "simp [tally, tally_append xs ys, Nat.add_assoc]"))
    ("Actual recursive equation proof missing case/tactic body: " ++ reprStr proofLines)
  snap out "lean-equation-math-proof" proofView
  let disclosure ← proofPoint proofView law.path
  let closed ← play give proofView s!"@{disclosure.x.count},{disclosure.y.count}"
  check (Display.containerClosed closed.m.paneFolds law.path &&
    !(sourceRows closed).any (·.contains "simp [tally, tally_append") &&
    (sourceRows closed).any (·.contains "theorem tally_append"))
    "Proof case disclosure did not leave the actual statement visible"
  sameReading proofView closed
  snap out "lean-equation-math-proof-collapsed" closed
  let lambdaView ← focusEntry give math twice
  check ((equationArrows lambdaView).length == 3)
    "Nested RHS lambda arrow was lost or interpreted as a third equation case"
  let some twiceRecord := math.m.doc.definition? twice.id | throw (IO.userError "Missing lambda source")
  let some twicePiece := LeanData.blockPiece? twiceRecord | throw (IO.userError "Malformed lambda source")
  let some twiceEq := LeanData.equationDeclaration? twicePiece | throw (IO.userError "Nested lambda did not project")
  check ((twiceEq.equations.filter fun i => match i with | .clause _ => true | _ => false).length == 2)
    "Nested lambda arrow was incorrectly counted as a case"
  let narrow ← play give lambdaView "%450,900"
  sameReading lambdaView narrow
  let narrowArrows := (equationArrows narrow).mergeSort (fun a b =>
    a.y.count < b.y.count || (a.y.count == b.y.count && a.x.count ≤ b.x.count))
  check (narrowArrows.length == 3 && (narrowArrows[1]!).y.count < (narrowArrows[2]!).y.count)
    "Narrow equation did not move its nested lambda RHS below the case header"
  let narrowLines := (sourceRows narrow).map normalizedLine
  check (narrowLines.any (·.contains "| x :: xs") &&
    narrowLines.any (·.contains "(fun z => f (f z)) x :: mapTwice f xs"))
    ("Responsive case layout did not retain the complete RHS: " ++ reprStr narrowLines)
  snap out "lean-equation-math-narrow" narrow
  -- The base-case numeral is an actual editable compiler anchor, not a
  -- number copied into a static illustration of the equation.
  let editable ← get (LeanAuthoritative.editablePaths math.m.doc)
  let some (anchor,_,path) := editable.find? (fun (_,owner,p) =>
      owner == tally.path && math.m.doc.at? p == some (.text "0")) |
    throw (IO.userError "No source-backed base-case numeral")
  let mut target := none
  for (base,piece) in defView.presented.placed do
    for (mark,origin,room) in piece.fitted.placed.rooms do
      if let .textLink link := mark then
        if link.path == path && link.address.anchor == some anchor then
          let point := defView.origin + base + origin + (⟨room.width.half,0⟩ : Point)
          if (Boxed.textLinkUnder defView.m defView.presented (point-defView.origin)).any
              (fun (l,_,_) => l == link) then target := some point
  let some point := target | throw (IO.userError "Equation case numeral not actually linked in native scene")
  let selected ← play give defView s!"@c:{point.x.count},{point.y.count}"
  check (selected.m.focus.any (·.path == path)) "Equation token did not focus its actual source field"
  let edited ← play give selected "<c-a> 1 <enter>"
  let some expected := math.m.doc.set path (.text "1") | throw (IO.userError "Expected real equation edit")
  check (sameDoc edited.m.doc expected && edited.m.undo.length == 1)
    "Equation source edit changed unrelated graph data"
  let undone ← play give edited "<c-z>"
  check (sameDoc undone.m.doc math.m.doc &&
    (← get (LeanData.exportBytes undone.m.doc)) == original.data.toList &&
    (← IO.FS.readBinFile file) == original)
    "Equation edit/Undo altered exact graph or ordinary source"
  let checkCard ← chooseMenu give undone .checkLean
  let checked ← click give checkCard (.prompt Model.browserRow)
  let .checkResults report := (← browser checked).view | throw (IO.userError "Math graph direct compiler check missing")
  check (report.checked && report.errors == 0 && sameDoc checked.m.doc math.m.doc)
    "Actual restored equation proof did not elaborate directly"
  IO.println "Actual mathematical equations: inter-case comment, nested lambda, proof disclosure, responsive layout, live token edit/Undo and direct proof check passed"

private unsafe def importNumericSource (give : Outside.Effects) (start : Boxed.Window)
    (path : String) : IO Boxed.Window := do
  let form ← chooseMenu give start .import_
  let trust ← enterPath give form path
  let loaded ← awaitSource give (← click give trust (.prompt Model.browserRow))
  check (LeanData.isAuthoritative loaded.m.doc && loaded.m.file.isNone)
    "Numeric source did not import as authoritative untitled GID"
  return loaded

/-- Use the exact existing phase-independent graph source location, clicked
in the live projection, not a synthetic colour control or fake text. -/
private unsafe def editNumericSource (give : Outside.Effects) (start : Boxed.Window)
    (declaration old replacement : String) : IO (Boxed.Window × CellId × Path) := do
  let some entry := outlineEntry? start declaration |
    throw (IO.userError s!"Missing actual numeric declaration {declaration}")
  let view ← focusEntry give start entry
  let paths ← get (LeanAuthoritative.editablePaths view.m.doc)
  let some (anchor,_,path) := paths.find? (fun (_,owner,p) =>
    owner == entry.path && view.m.doc.at? p == some (.text old)) |
    throw (IO.userError s!"No genuine source-backed numeric spelling {old} in {declaration}")
  let mut target := none
  for (base,piece) in view.presented.placed do
    for (mark,origin,room) in piece.fitted.placed.rooms do
      if let .textLink link := mark then
        if link.path == path && link.address.anchor == some anchor then
          let point := view.origin + base + origin + (⟨room.width.half,0⟩ : Point)
          if (Boxed.textLinkUnder view.m view.presented (point-view.origin)).any
              (fun (l,_,_) => l == link) then target := some point
  let some point := target | throw (IO.userError s!"Actual numeric token {old} not visibly linked")
  let selected ← play give view s!"@c:{point.x.count},{point.y.count}"
  check (selected.m.focus.any (·.path == path)) "Numeric token click did not focus its actual source field"
  let edited ← playEvents give selected (script "<c-a>" ++ [.text replacement] ++ script "<enter>")
    "actual numeric spelling edit"
  let some expected := start.m.doc.set path (.text replacement) |
    throw (IO.userError "Missing expected exact numeric graph edit")
  check (sameDoc edited.m.doc expected && edited.m.undo.length == start.m.undo.length+1)
    "Numeric source edit changed unrelated cells or history"
  return (edited,anchor,path)

private unsafe def reportNumericCheck (give : Outside.Effects) (w : Boxed.Window) :
    IO (Boxed.Window × CheckReport) := do
  let checkCard ← chooseMenu give w .checkLean
  let checked ← click give checkCard (.prompt Model.browserRow)
  let .checkResults report := (← browser checked).view |
    throw (IO.userError "Numeric graph direct compiler check missing")
  sameReading w checked
  return (checked,report)

private partial def countHexSyntax (stx : Lean.Syntax) : Nat :=
  if (stx.isLit? Lean.numLitKind).any (fun s => s.startsWith "0x" || s.startsWith "0X") then 1
  else stx.getArgs.foldl (fun n child => n + countHexSyntax child) 0

private unsafe def verifyNumericColors (give : Outside.Effects) (files : Outside.Files)
    (start : Boxed.Window) (ws : NativeSourceWorkspace.Workspace) (out : System.FilePath) : IO Unit := do
  -- This physical regression works both before and after the planned
  -- actual Colors.lean.gid sole-authority migration. Ordinary source is
  -- imported; saved graph is opened via the trusted workspace catalogue.
  let ordinary := ws.root / "Progred/Colors.lean"
  let gid := ws.root / "Progred/Colors.lean.gid"
  let hasOrdinary ← ordinary.pathExists
  let actual := if hasOrdinary then ordinary else gid
  let original ← IO.FS.readBinFile actual
  let colors ← if hasOrdinary then importNumericSource give start ordinary.toString
    else do
      let chooser ← chooseMenu give start .sourceWorkspace
      let picker ← if (← browser chooser).view == .sourceWorkspacePath then enterPath give chooser ws.root.toString
        else if chooser.m.sourceFolder == some ws.root.toString then pure chooser
        else do
          let folder ← click give chooser (.prompt Model.browserSourceFolder)
          enterPath give folder ws.root.toString
      chooseSource give picker "Colors.lean.gid" "Progred/Colors.lean.gid"
  let sourceBytes ← get (LeanData.exportBytes colors.m.doc)
  if hasOrdinary then
    check (sourceBytes == original.data.toList) "Actual Colors source lost bytes on native import"
  else
    let originalGraph ← LeanSyntax.getOK (← GidText.parse ((String.fromUTF8? original).getD ""))
    check (sameDoc colors.m.doc originalGraph && colors.m.file == some gid.toString)
      "Actual saved Colors authority did not open with exact identities"
  let decoded ← get (LeanAuthoritative.decodeEditor colors.m.doc)
  check (decoded.moduleName == `Progred.Colors) "Wrong actual Colors compiler identity"
  let paths ← get (LeanAuthoritative.editablePaths colors.m.doc)
  let hexPaths := paths.filter fun (_,_,path) => (colors.m.doc.at? path).any fun value =>
    value.text?.any fun s => s.startsWith "0x" || s.startsWith "0X"
  let count := decoded.commands.foldl (fun n command => n + countHexSyntax command.stx) 0
  check (count > 0 && hexPaths.length == count && decoded.authoredNumerals.length ≥ count)
    s!"Actual Colors did not expose all genuine hexadecimal numeric tokens: {hexPaths.length}/{count}"
  let some paper := outlineEntry? colors "def paper" | throw (IO.userError "Missing actual paper color")
  let paperView ← focusEntry give colors paper
  snap out "numeric-colors-original" paperView
  let (edited,_,_) ← editNumericSource give colors "def paper" "0xFCFBF8" "0X00A0B0"
  let back ← play give edited "<c-[>"
  snap out "numeric-colors-edited" back
  let (checked,report) ← reportNumericCheck give back
  check (report.checked && report.errors == 0) "Actual edited hexadecimal Colors did not check directly"
  snap out "numeric-colors-checked" checked
  let finished ← play give checked "<esc>"
  let undone ← play give finished "<c-z>"
  check (sameDoc undone.m.doc colors.m.doc) "Undo changed original Colors graph"
  let redone ← play give undone "<c-s-z>"
  check (sameDoc redone.m.doc edited.m.doc) "Redo lost actual hexadecimal spelling"
  let save ← chooseMenu give redone .saveAs
  let saved ← enterPath give save "Colors-typed.lean.gid"
  let .ok text ← files.read "Colors-typed.lean.gid" |
    throw (IO.userError "Actual numeric Colors Save As failed")
  let stored ← LeanSyntax.getOK (← GidText.parse text)
  check (sameDoc saved.m.doc edited.m.doc && sameDoc stored edited.m.doc)
    "Actual edited Colors Save changed graph identities"
  let result ← get (LeanAuthoritative.decodeEditor stored)
  check (result.decoded.source == decoded.decoded.source.replace "0xFCFBF8" "0X00A0B0" &&
    result.decoded.anchors.map Prod.snd == decoded.decoded.anchors.map Prod.snd &&
    (← IO.FS.readBinFile actual) == original)
    "Exact Colors lexeme or source authority changed unexpectedly"
  IO.FS.writeFile (out / "Colors-typed.lean.gid") text
  IO.FS.writeFile (out / "Colors-typed-export.lean") result.decoded.source
  IO.println s!"Actual Colors: all {count} hex tokens editable; live paper 0xFCFBF8 → 0X00A0B0, direct check, exact Undo/Redo/Save and unchanged input passed"

private unsafe def verifyOrbitAuthority (give : Outside.Effects) (files : Outside.Files)
    (start : Boxed.Window) (ws : NativeSourceWorkspace.Workspace) (out : System.FilePath) : IO Unit := do
  let path := ws.root / "Progred/OrbitCamera.lean.gid"
  let original ← IO.FS.readFile path
  let originalDoc ← get (← GidText.parse original)
  let chooser ← chooseMenu give start .sourceWorkspace
  let picker ← if (← browser chooser).view == .sourceWorkspacePath then enterPath give chooser ws.root.toString
    else if chooser.m.sourceFolder == some ws.root.toString then pure chooser
    else do
      let folder ← click give chooser (.prompt Model.browserSourceFolder)
      enterPath give folder ws.root.toString
  let orbit ← chooseSource give picker "OrbitCamera.lean.gid" "Progred/OrbitCamera.lean.gid"
  check (sameDoc orbit.m.doc originalDoc && orbit.m.file == some path.toString)
    "Actual saved OrbitCamera authority was not opened exactly"
  let originalModule ← get (LeanAuthoritative.decodeEditor orbit.m.doc)
  let (edited,_,_) ← editNumericSource give orbit "def OrbitCamera.of" "720" "360"
  let back ← play give edited "<c-[>"
  snap out "orbit-authority-edited" back
  let (checked,report) ← reportNumericCheck give back
  check (report.checked && report.errors == 0) "Actual edited OrbitCamera did not directly check"
  let finished ← play give checked "<esc>"
  let undone ← play give finished "<c-z>"
  check (sameDoc undone.m.doc orbit.m.doc) "Undo changed actual OrbitCamera identity"
  let redone ← play give undone "<c-s-z>"
  check (sameDoc redone.m.doc edited.m.doc) "Redo did not restore actual OrbitCamera edit"
  let saved ← enterPath give (← chooseMenu give redone .saveAs) "OrbitCamera-edited.lean.gid"
  let .ok text ← files.read "OrbitCamera-edited.lean.gid" | throw (IO.userError "Actual OrbitCamera Save As failed")
  let stored ← get (← GidText.parse text)
  let after ← get (LeanAuthoritative.decodeEditor stored)
  check (sameDoc saved.m.doc edited.m.doc && sameDoc stored edited.m.doc &&
    after.decoded.source == originalModule.decoded.source.replace "/720" "/360" &&
    after.decoded.anchors.map Prod.snd == originalModule.decoded.anchors.map Prod.snd &&
    (← IO.FS.readFile path) == original) "OrbitCamera export or original authority changed unexpectedly"
  IO.FS.writeFile (out / "OrbitCamera-edited.lean.gid") text
  IO.FS.writeFile (out / "OrbitCamera-edited-export.lean") after.decoded.source
  IO.println "Actual OrbitCamera: visible angle 720 → 360, direct check, exact Undo/Redo/Save, original authority unchanged"

/-- Dogfood the source reader's own implementation, now a saved graph.
The fallback summary limit is an ordinary source-backed numeric field,
not a special setting or copied fixture. -/
private unsafe def verifyLeanImportAuthority (give : Outside.Effects) (files : Outside.Files)
    (start : Boxed.Window) (ws : NativeSourceWorkspace.Workspace) (out : System.FilePath) : IO Unit := do
  let path := ws.root / "Progred/LeanImport.lean.gid"
  let original ← IO.FS.readFile path
  let originalDoc ← get (← GidText.parse original)
  let chooser ← chooseMenu give start .sourceWorkspace
  let picker ← if (← browser chooser).view == .sourceWorkspacePath then enterPath give chooser ws.root.toString
    else if chooser.m.sourceFolder == some ws.root.toString then pure chooser
    else do
      let folder ← click give chooser (.prompt Model.browserSourceFolder)
      enterPath give folder ws.root.toString
  let t ← IO.monoMsNow
  let imported ← chooseSource give picker "LeanImport.lean.gid" "Progred/LeanImport.lean.gid"
  check (sameDoc imported.m.doc originalDoc && imported.m.file == some path.toString &&
    imported.m.undo.isEmpty && imported.m.can .checkLean)
    "Actual saved LeanImport authority did not open with exact identity"
  IO.println s!"Actual saved LeanImport workspace open and scene: {(← IO.monoMsNow)-t}ms"
  let originalModule ← get (LeanAuthoritative.decodeEditor imported.m.doc)
  let some entry := outlineEntry? imported "def summary" |
    throw (IO.userError "Missing real fallback summary definition")
  let view ← focusEntry give imported entry
  snap out "leanimport-authority-before" view
  let (edited,_,_) ← editNumericSource give imported "def summary" "72" "40"
  snap out "leanimport-authority-edited" edited
  let (checked,report) ← reportNumericCheck give edited
  check (report.checked && report.errors == 0) "Actual edited LeanImport did not directly check"
  let finished ← play give checked "<esc>"
  let undone ← play give finished "<c-z>"
  check (sameDoc undone.m.doc imported.m.doc) "Undo changed actual LeanImport identity"
  let redone ← play give undone "<c-s-z>"
  check (sameDoc redone.m.doc edited.m.doc) "Redo did not restore actual LeanImport edit"
  let saved ← enterPath give (← chooseMenu give redone .saveAs) "LeanImport-edited.lean.gid"
  let .ok text ← files.read "LeanImport-edited.lean.gid" | throw (IO.userError "Actual LeanImport Save As failed")
  let stored ← get (← GidText.parse text)
  let after ← get (LeanAuthoritative.decodeEditor stored)
  check (sameDoc saved.m.doc edited.m.doc && sameDoc stored edited.m.doc &&
    after.decoded.source == originalModule.decoded.source.replace "first.take 72" "first.take 40" &&
    after.decoded.anchors.map Prod.snd == originalModule.decoded.anchors.map Prod.snd &&
    (← IO.FS.readFile path) == original) "LeanImport export or original authority changed unexpectedly"
  IO.FS.writeFile (out / "LeanImport-edited.lean.gid") text
  IO.FS.writeFile (out / "LeanImport-edited-export.lean") after.decoded.source
  IO.println "Actual LeanImport: visible fallback summary limit 72 → 40, direct check, exact Undo/Redo/Save, original authority unchanged"

private unsafe def verifyNumericMath (give : Outside.Effects) (files : Outside.Files)
    (start : Boxed.Window) (ws : NativeSourceWorkspace.Workspace) (out : System.FilePath) : IO Unit := do
  let file := (ws.root / "examples/NumericMath.lean").toString
  let original ← IO.FS.readBinFile file
  let math ← importNumericSource give start file
  let source ← get (LeanData.exportBytes math.m.doc)
  check (source == original.data.toList) "Mathematical numeric import lost exact bytes"
  let paths ← get (LeanAuthoritative.editablePaths math.m.doc)
  let present := paths.filterMap fun (_,_,p) => (math.m.doc.at? p).bind Value.text?
  check (["0x2A","0b10_1010","0O52","4_2","1.25","1.25E+0","12_5e-2","0xA"].all present.contains)
    "Actual mathematical numeric spellings were not source-backed"
  let (hex,_,_) ← editNumericSource give math "def hexAnswer" "0x2A" "0b101010"
  let (edited,_,_) ← editNumericSource give hex "def decimalFraction" "1.25" "125e-2"
  let shown ← play give edited "<c-[>"
  snap out "numeric-math-edited" shown
  let (checked,report) ← reportNumericCheck give shown
  check (report.checked && report.errors == 0) "Equivalent typed numeral/scientific changes broke actual mathematical proof"
  let finished ← play give checked "<esc>"
  let saved ← enterPath give (← chooseMenu give finished .saveAs) "NumericMath-typed.lean.gid"
  let .ok serialized ← files.read "NumericMath-typed.lean.gid" |
    throw (IO.userError "Actual numeric math save failed")
  let savedDoc ← LeanSyntax.getOK (← GidText.parse serialized)
  let after ← get (LeanAuthoritative.decodeEditor savedDoc)
  let text := (String.fromUTF8? original).getD ""
  check (sameDoc saved.m.doc edited.m.doc && sameDoc savedDoc edited.m.doc &&
    after.decoded.source == (text.replace "0x2A" "0b101010").replace "1.25\ndef" "125e-2\ndef" &&
    (← IO.FS.readBinFile file) == original)
    "Equivalent numeric edits failed exact ordinary source export"
  IO.FS.writeFile (out / "NumericMath-typed.lean.gid") serialized
  IO.FS.writeFile (out / "NumericMath-typed-export.lean") after.decoded.source

  -- Invalid isolated syntax and contextual token merging are different
  -- failure modes. The former is rejected by the pure typed decoder,
  -- the latter by the real Lean token scanner on the existing source.
  let (invalid,anchor,_) ← editNumericSource give saved "def hexAnswer" "0b101010" "0x_"
  let (rejected,report) ← reportNumericCheck give invalid
  check (!report.checked && report.errors > 0 && report.diagnostics.any (fun d =>
    d.message.contains "Invalid natural" && d.message.contains anchor.hex))
    "Invalid empty-radix numeral was not rejected at its actual anchor"
  let restore ← play give (← play give rejected "<esc>") "<c-z>"
  check (sameDoc restore.m.doc savedDoc) "Undo malformed numeral changed exact graph"
  let (boundary,boundaryAnchor,_) ← editNumericSource give restore "def adjacent" "0xA" "10"
  check ((LeanAuthoritative.decodeEditor boundary.m.doc).isOk)
    "Valid isolated decimal spelling should not be misclassified as lexical syntax error"
  let (badContext,report) ← reportNumericCheck give boundary
  check (!report.checked && report.errors > 0 && report.diagnostics.any (fun d =>
    d.message.contains "lexical boundary" && d.message.contains boundaryAnchor.hex))
    "Actual Lean contextual token merge did not reject with its source anchor"
  snap out "numeric-context-rejected" badContext
  IO.FS.writeFile (out / "NumericMath-invalid-boundary.lean.gid") (GidText.writeCompactIds boundary.m.doc)
  let restored ← play give (← play give badContext "<esc>") "<c-z>"
  check (sameDoc restored.m.doc savedDoc) "Undo contextual boundary changed exact graph"
  IO.println "Actual mathematical numerals: real radix and scientific equivalence edits check; malformed and contextual merges rejected; Save and exact Undo passed"

  -- Outside bounded typed editing, real supported Lean numerals remain
  -- fixed, readable and normally compilable; no decoder or link guesses.
  let fixed := (out / "NumericUnsupported.lean").toString
  let huge := String.ofList (List.replicate (LeanNumeric.maxLength+1) '9')
  let fixedText := "def huge : Nat := " ++ huge ++ "\ndef giantExponent : Float := 1e301\n"
  IO.FS.writeFile fixed fixedText
  let unsupported ← importNumericSource give start fixed
  let paths ← get (LeanAuthoritative.editablePaths unsupported.m.doc)
  let spellings := paths.filterMap fun (_,_,p) => (unsupported.m.doc.at? p).bind Value.text?
  check (!spellings.contains huge && !spellings.contains "1e301" &&
    (← get (LeanData.exportBytes unsupported.m.doc)) == fixedText.toUTF8.data.toList)
    "Unsupported bounded numeric tokens did not remain fixed and exact"
  let (_,report) ← reportNumericCheck give unsupported
  check (report.checked && report.errors == 0)
    "Unsupported authoring form ceased to be genuine directly compilable Lean"
  IO.println "Actual oversized natural and exponent outside authoring bounds remain fixed, exact and directly checkable"

private unsafe def checkedProof (give : Outside.Effects) (start : Boxed.Window)
    (heading : String) : IO (Boxed.Window × CheckReport × ProofInspection) := do
  let some entry := outlineEntry? start heading | throw (IO.userError s!"Missing actual proof {heading}")
  let focused ← focusEntry give start entry
  let (checked,report) ← reportNumericCheck give focused
  let some proof := Graph.currentProof? checked.m report | throw (IO.userError s!"Missing actual proof report: {report.checked}, {report.proof.map (·.problem)}")
  check (proof.request.owner == entry.id && proof.request.revision == focused.m.documentRevision &&
    proof.problem.isNone && !proof.tactics.isEmpty) "Tactic report lost source identity or actual goals"
  let reread ← get (CheckReport.fromWire (CheckReport.toWire report))
  check (reread == report) "Actual proof report did not round trip exactly"
  check (checked.m.documentRevision == focused.m.documentRevision) "Read-only check advanced document revision"
  return (checked,report,proof)

private unsafe def proofDetail (give : Outside.Effects) (w : Boxed.Window) (report : CheckReport)
    (tacticIndex : Nat) : IO Boxed.Window := do
  let rows := w.m.browseRows (← browser w)
  let index := report.diagnostics.length + tacticIndex
  let some (_,rowIndex) := rows.zipIdx.find? (fun (row,_) => match row.target with
    | .inspect view => view == .checkDiagnostic report index
    | _ => false) |
    throw (IO.userError "Actual tactic row missing")
  let detail ← click give w (.prompt (Model.browserRow + rowIndex))
  check ((← browser detail).view == .checkDiagnostic report index) "Actual tactic row did not open checked state"
  let shown := detail.m.browseRows (← browser detail)
  check (shown.any (fun r => r.name.startsWith "Before tactic") && shown.any (fun r => r.name.startsWith "After tactic") &&
    shown.any (fun r => r.name.contains "⊢")) "Actual goal context not visible to ordinary native browser"
  sameReading w detail
  return detail

/-- Actual captured parser nodes, not a second text/tactic parser. -/
private partial def proofNodes (p : LeanData.Piece) : List LeanData.Piece :=
  p :: (match p with | .node _ ps => ps.flatMap proofNodes | _ => [])

set_option synthInstance.maxSize 512 in
private def proofCoverage (ps : List LeanData.Piece) (rs : List LeanSequence.Region) : IO Unit :=
  check (LeanSequence.bytes rs == LeanData.piecesBytes ps &&
    LeanSequence.regionLeaves rs == LeanSequence.piecesLeaves ps)
    "Proof reading changed exact parser bytes or original leaf provenance"

private def actualProofTree (w : Boxed.Window) (entry : SourceLibrary.Entry) : IO LeanData.Piece := do
  let some value := w.m.doc.definition? entry.id | throw (IO.userError "Missing actual theorem record")
  let some tree := LeanData.blockPiece? value | throw (IO.userError "Missing actual theorem parser tree")
  return tree

private def proofChildTags (p : LeanData.Piece) : List String :=
  match p with | .node _ ps => ps.map LeanData.Piece.category | _ => []

private def verifySavedTactical (ws : NativeSourceWorkspace.Workspace) : IO Unit := do
  -- This is the repository's actual captured Face.inverse_inverse proof.
  let doc ← get (← GidText.parse (← IO.FS.readFile (ws.root / "examples/editor-source.gid")))
  let nodes := doc.cells.toList.flatMap fun (_,v) =>
    (LeanData.blockPiece? v).toList.flatMap proofNodes
  let some tactical := nodes.find? (·.category == "Lean.Parser.Tactic.«tactic_<;>_»") |
    throw (IO.userError "Actual stored <;> parser node missing")
  check ((LeanSequence.proofTacticPlan? tactical).isNone) "Composite <;> tactic was split"
  let some seq := nodes.find? (fun p => p.category == "Lean.Parser.Tactic.tacticSeq1Indented" &&
    (proofNodes p).any (·.category == tactical.category)) |
    throw (IO.userError "Actual tactical sequence missing")
  let some rs := LeanSequence.proofTacticPlan? seq |
    throw (IO.userError s!"Actual <;> containing sequence fell back: {proofChildTags seq}")
  proofCoverage [seq] rs
  check ((rs.filter (·.role == .flow)).length == 1) "Actual <;> sequence is not one semantic item"
  IO.println "Actual stored Face.inverse_inverse compound tactical remains one source-owned step"

private unsafe def openProofReading (give : Outside.Effects) (start : Boxed.Window)
    (entry : SourceLibrary.Entry) : IO Boxed.Window := do
  let focused ← focusEntry give start entry
  let shown ← if Display.containerClosed focused.m.paneFolds entry.path then do
      let p ← proofPoint focused entry.path
      play give focused s!"@{p.x.count},{p.y.count}"
    else pure focused
  check (!Display.containerClosed shown.m.paneFolds entry.path) "Actual proof not expanded"
  sameReading start shown
  return shown

private def proofRowAt (w : Boxed.Window) (text : String) : Option Point := do
  let bits := w.presented.placed.flatMap fun (base,piece) =>
    (bitsOf piece.fitted.placed).map (fun (p,s) => (base+p,s))
  let ys := (bits.map (·.1.y.count)).eraseDups
  let y ← ys.find? fun y =>
    let row := (bits.filter (·.1.y.count == y)).mergeSort (fun a b => a.1.x.count ≤ b.1.x.count)
    (String.join (row.map Prod.snd)).contains text
  let first ← ((bits.filter (fun (p,s) => p.y.count == y && !s.trimAscii.isEmpty)).mergeSort
    (fun a b => a.1.x.count ≤ b.1.x.count)).head?
  return first.1

private unsafe def checkMathProofReading (give : Outside.Effects) (start : Boxed.Window)
    (out : System.FilePath) : IO Unit := do
  let some entry := outlineEntry? start "theorem tally_append" |
    throw (IO.userError "Missing actual equation theorem")
  let tree ← actualProofTree start entry
  let some decl := LeanData.equationDeclaration? tree | throw (IO.userError "Missing actual proof equations")
  check decl.proof "Actual tally_append is not proof equations"
  let mut found := 0
  for item in decl.equations do
    if let .clause c := item then
      let some byTerm := c.rhs.find? (·.category == "Lean.Parser.Term.byTactic") |
        throw (IO.userError "Missing genuine equation by term")
      let some rs := LeanSequence.proofTacticPlan? byTerm |
        throw (IO.userError s!"Actual equation proof fell back: {proofChildTags byTerm}")
      proofCoverage [byTerm] rs
      found := found+1
  check (found == 2) "Actual tally_append did not retain both proof cases"
  let view ← openProofReading give start entry
  check ((sourceRows view).any (·.contains "simp")) "Actual equation proof not visible"
  snap out "proof-reading-equation-wide" view
  let narrow ← play give view "%760,900"
  sameReading view narrow
  check ((sourceRows narrow).any (·.contains "simp")) "Narrow equation proof not visible"
  snap out "proof-reading-equation-narrow" narrow
  IO.println "Actual tally_append proof cases retained exact parser terms at wide/narrow widths"

/-- Measure actual placed source-linked text rooms, not only text presence.
    We require every original identifier in these target term regions to
    retain its anchor and fit horizontally in the ordinary visible pane. -/
private def checkWrappedBounds (w : Boxed.Window) (ps : List LeanData.Piece) (label : String) : IO Unit := do
  let anchors := (LeanSequence.piecesLeaves ps).filterMap fun x =>
    if x.1 == "identifier" then x.2.2.map Prod.snd else none
  check (!anchors.isEmpty) s!"No actual source identifiers in {label}"
  let mut seen : List CellId := []
  for (base,piece) in w.presented.placed do
    for (mark,origin,room) in piece.fitted.placed.rooms do
      if let .textLink link := mark then
        if let some anchor := link.address.anchor then
          if anchors.contains anchor then
            let at_ := w.origin + base + origin
            check (at_.x.count ≥ 0 && (at_.x + room.width).count ≤ w.width.count - 4)
              s!"Actual wrapped {label}: {link.expected} outside horizontal room ({at_.x.count}, {(at_.x + room.width).count}, {w.width.count})"
            seen := anchor :: seen
  check (anchors.all (seen.contains ·)) s!"Actual wrapped {label} lost a source-linked identifier"
  -- Measure all native text shapes on those actual source rows, including
  -- unlinked punctuation and separators, using the native shaped width.
  let mut measured := 0
  for (base,piece) in w.presented.placed do
    let rows := piece.fitted.placed.rooms.filterMap fun (mark,origin,_) =>
      match mark with
      | .textLink link => if link.address.anchor.any (anchors.contains ·) then some origin.y.count else none
      | _ => none
    for (origin,_,shapes) in piece.fitted.placed.leaves do
      if rows.contains origin.y.count then
        for shape in shapes do
          if let .text start font size _ text := shape then
            let x := (w.origin+base+origin+start).x.count
            let right := x + Int.ofNat (Font.width font (UInt32.ofNat size.count) text)
            check (x ≥ 0 && right ≤ w.width.count)
              s!"Actual {label} row text {text} clipped ({x}, {right}, {w.width.count})"
            measured := measured+1
  check (measured > 0) "No native shaped source text on the measured rows"
  IO.println s!"Actual {label}: {seen.eraseDups.length} original identifier rooms and {measured} shaped text runs within {w.width.count}px"

/-- Find the actual shaped row of a unique source-owned identifier, not a
    matching text elsewhere in the document. -/
private def proofAnchorRow? (w : Boxed.Window) (anchor : CellId) : Option String := Id.run do
  for (_,piece) in w.presented.placed do
    for (mark,origin,_) in piece.fitted.placed.rooms do
      if let .textLink link := mark then
        if link.address.anchor == some anchor then
          let bits := (bitsOf piece.fitted.placed).filter (fun (p,_) => p.y.count == origin.y.count)
          let ordered := bits.mergeSort (fun a b => a.1.x.count ≤ b.1.x.count)
          return some (normalizedLine (String.join (ordered.map Prod.snd)))
  return none

private def proofAnchorCountRows (w : Boxed.Window) (p : LeanData.Piece) : Nat :=
  let anchors := (LeanSequence.pieceLeaves p).filterMap fun x =>
    if x.1 == "identifier" then x.2.2.map Prod.snd else none
  ((w.presented.placed.flatMap fun (base,piece) =>
    piece.fitted.placed.rooms.filterMap fun (mark,origin,_) =>
      match mark with
      | .textLink link => if link.address.anchor.any (anchors.contains ·)
          then some (base+origin).y.count else none
      | _ => none).eraseDups).length

/-- A real source-owned occurrence, measured in full-page coordinates
    then translated by the ordinary scroll origin. Invisible rooms are
    deliberately measurable; identity is not inferred from display text. -/
private def readingAnchorRoom? (w : Boxed.Window) (anchor : CellId) : Option (TextLink × Point × Boxes.Extent) := Id.run do
  for (base,piece) in w.page.placed do
    for (mark,origin,room) in piece.fitted.placed.rooms do
      if let .textLink link := mark then
        if link.address.anchor == some anchor then
          return some (link,w.origin+base+origin,room)
  return none

private def getReadingAnchor (w : Boxed.Window) (anchor : CellId) : IO (TextLink × Point × Boxes.Extent) := do
  let some found := readingAnchorRoom? w anchor |
    throw (IO.userError "Reading anchor occurrence disappeared")
  return found

private def anchorScreenY (w : Boxed.Window) (anchor : CellId) : IO Int := do
  let (_,p,_) ← getReadingAnchor w anchor
  return p.y.count - w.bar.count

private unsafe def wheelToReadingAnchor (give : Outside.Effects) (w : Boxed.Window)
    (anchor : CellId) : IO Boxed.Window := do
  let current ← anchorScreenY w anchor
  let dy := (60 - current).toFloat / (w.d.px 40).count.toFloat
  let moved ← playEvents give w [.scroll 25 120 0 dy] "manual wheel to reading occurrence"
  let y ← anchorScreenY moved anchor
  check (y ≥ 45 && y ≤ 75) s!"Reading occurrence could not be placed near content top: {y}"
  sameReading w moved
  return moved

private unsafe def measureReadingPosition (give : Outside.Effects) (view : Boxed.Window)
    (statement proof : List LeanData.Piece) (simpNode : LeanData.Piece) : IO Unit := do
  let some anchor := ((LeanSequence.piecesLeaves proof).filterMap fun x =>
    if x.1 == "identifier" && x.2.1 == "List.mem_cons.mp".toUTF8.data.toList
      then x.2.2.map Prod.snd else none).head? |
    throw (IO.userError "Missing actual rcases source occurrence")
  let short ← play give view "%1200,180"
  let wide ← wheelToReadingAnchor give short anchor
  let (link,_,_) ← getReadingAnchor wide anchor
  let wideY ← anchorScreenY wide anchor
  let narrow ← play give wide "%760,180"
  let (newLink,_,_) ← getReadingAnchor narrow anchor
  let narrowY ← anchorScreenY narrow anchor
  let restored ← play give narrow "%1200,180"
  let (lastLink,_,_) ← getReadingAnchor restored anchor
  let restoredY ← anchorScreenY restored anchor
  check (newLink == link && lastLink == link) "Reading resize changed owned occurrence identity"
  sameReading wide narrow
  sameReading wide restored
  -- Evaluate the actual preceding simp list on the entire page even if
  -- it is no longer in the displayed vertical clip.
  let countRows := fun (w : Boxed.Window) =>
    let anchors := (LeanSequence.pieceLeaves simpNode).filterMap fun x =>
      if x.1 == "identifier" then x.2.2.map Prod.snd else none
    ((w.page.placed.flatMap fun (base,piece) =>
      piece.fitted.placed.rooms.filterMap fun (mark,origin,_) =>
        match mark with
        | .textLink l => if l.address.anchor.any (anchors.contains ·)
            then some (base+origin).y.count else none
        | _ => none).eraseDups).length
  let wideRows := countRows wide
  let narrowRows := countRows narrow
  check (wideRows > 0 && narrowRows > wideRows) "Reading experiment did not actually wrap the earlier simp list"
  IO.println s!"Native reading position: actual rcases List.mem_cons.mp occurrence Y relative to content top wide/narrow/wide {wideY}/{narrowY}/{restoredY}px, scroll {wide.scroll.count}/{narrow.scroll.count}/{restored.scroll.count}px, preceding simp rows {wideRows}/{narrowRows}, narrow drift {narrowY-wideY}px"
  check ((narrowY-wideY).natAbs ≤ 2 && (restoredY-wideY).natAbs ≤ 2)
    "Actual source-owned reading occurrence moved during responsive reflow"
  -- At the document top there was no reading scroll to retain.
  let atTop ← playEvents give short [.scroll 25 120 0 100] "manual scroll to actual page top"
  check (atTop.scroll.count == 0) "Reading fallback precondition: page was not at top"
  let narrowTop ← play give atTop "%760,180"
  check (narrowTop.scroll.count == 0) "Width resize moved a reader at the document top"
  sameReading atTop narrowTop
  IO.println "Native reading position fallback: document top retained"
  -- Positive control: select a real editable statement occurrence.
  -- This linked edit deliberately visits its canonical source field.
  let statementAnchors := (LeanSequence.piecesLeaves statement).filterMap fun x =>
    if x.1 == "identifier" then x.2.2.map Prod.snd else none
  let mut target : Option (TextLink × Point) := none
  for (base,piece) in view.presented.placed do
    for (mark,origin,room) in piece.fitted.placed.rooms do
      if let .textLink l := mark then
        let p := view.origin+base+origin+(⟨room.width.half,0⟩ : Point)
        if target.isNone && l.address.anchor.any (statementAnchors.contains ·) &&
            LeanData.textLinkAllowed view.m.doc view.m.library l &&
            p.x.count ≥ 0 && p.x.count < view.width.count &&
            p.y.count ≥ view.bar.count && p.y.count < view.height.count &&
            (Boxed.textLinkUnder view.m view.presented (p-view.origin)).any (fun (a,_,_) => a == l) then
          target := some (l,p)
  let some (selectedLink,p) := target | throw (IO.userError "No visible authorized statement occurrence for resize negative")
  let selected ← play give view s!"@c:{p.x.count},{p.y.count}"
  check (selected.m.focus.any (·.path == selectedLink.path) &&
    (selected.m.selection.bind (·.editing)).isSome) "Negative did not select actual editable statement occurrence"
  -- Positive control: a visible field that is actively being edited
  -- retains its ordinary reveal priority through the same resize.
  let visibleNarrow ← play give selected "%760,180"
  let some (visibleAt,visibleRoom) := visibleNarrow.page.selectedRoom |
    throw (IO.userError "Visible editing selection disappeared on resize")
  check ((visibleNarrow.origin.y+visibleAt.y-visibleRoom.ascent).count ≥ visibleNarrow.bar.count &&
    (visibleNarrow.origin.y+visibleAt.y+visibleRoom.descent).count ≤ visibleNarrow.height.count)
    "Resize lost the active visible typing field"
  sameReading selected visibleNarrow
  IO.println "Native reading position positive: active visible typing/reveal retained"
  -- Real baseline drift was 143px. The actual same owned occurrence
  -- must now remain on its reading line, without moving an active field.

/-- Independent ordinary selection in a real, non-Lean notebook. A linked
    Ctrl-click source edit intentionally visits its canonical field; it
    cannot be used to keep another source row in that old pane. -/
private unsafe def measureOffscreenSelection (give : Outside.Effects) (files : Outside.Files)
    (start : Boxed.Window) (ws : NativeSourceWorkspace.Workspace) : IO Unit := do
  let source ← IO.FS.readFile (ws.root / "examples/tour.gid")
  let doc ← get (← GidText.parse source)
  let file := "Reading-position-tour.gid"
  let _ ← get (← files.create file source)
  let view ← enterPath give (← chooseMenu give start .open_) file
  check (view.m.prompt.isNone && view.m.file == some file && sameDoc view.m.doc doc)
    "Actual generic tour could not open"
  let some first := view.m.entryPositions.head? |
    throw (IO.userError "Actual generic tour has no first entry")
  let path := Display.entryAt first
  check (view.m.at? path ==
    some (.text "Progred, in Lean. Click anything to select it; the arrow keys move."))
    "Actual generic tour first owned text entry changed"
  let mut target : Option Point := none
  for (base,piece) in view.presented.placed do
    for (mark,origin,room) in piece.fitted.placed.rooms do
      if let some o := mark.stop? then
        if o.path == path && o.kind == .value then
          let hitPoint := origin+(⟨room.width.half,0⟩ : Point)
          let p := view.origin+base+hitPoint
          if p.x.count ≥ 0 && p.x.count < view.width.count &&
              p.y.count ≥ view.bar.count && p.y.count < view.height.count &&
              (Boxed.hitAt piece hitPoint).any (fun h => h.target.path == path) then
            target := some p
  let some p := target | throw (IO.userError "Generic tour actual first text hit missing")
  let selected ← play give view s!"@{p.x.count},{p.y.count}"
  check (selected.m.selection.any (·.path == path) && selected.m.focus == view.m.focus &&
    (selected.m.selection.bind (·.editing)).isSome)
    "Ordinary generic text hit did not select its original editable occurrence"
  sameReading view selected
  let short ← play give selected "%1200,180"
  let offscreen ← playEvents give short [.scroll 25 120 0 (-5)] "manual generic page scroll"
  let some (selectedAt,selectedRoom) := offscreen.page.selectedRoom |
    throw (IO.userError "Negative generic selection room missing")
  check (offscreen.scroll.count > short.scroll.count &&
    (offscreen.origin.y+selectedAt.y+selectedRoom.descent).count < offscreen.bar.count)
    "Negative generic selection was not deliberately above the viewport"
  let resized ← play give offscreen "%760,180"
  let some (afterAt,afterRoom) := resized.page.selectedRoom |
    throw (IO.userError "Negative generic selection disappeared after resize")
  let remainsOffscreen := decide ((resized.origin.y+afterAt.y+afterRoom.descent).count < resized.bar.count)
  sameReading offscreen resized
  check (resized.m.selection == offscreen.m.selection && resized.m.focus == offscreen.m.focus)
    "Resize changed ordinary generic selected occurrence"
  IO.println s!"Native reading position negative: ordinary tour text selection stayed offscreen={remainsOffscreen}, scroll {offscreen.scroll.count}/{resized.scroll.count}px"
  check remainsOffscreen "Resize unexpectedly revealed the deliberately offscreen generic field"

private unsafe def checkProductionProofReading (give : Outside.Effects) (start : Boxed.Window)
    (out : System.FilePath) : IO Unit := do
  let some entry := outlineEntry? start "theorem along" |
    throw (IO.userError "Missing actual production proof")
  let tree ← actualProofTree start entry
  let some (statement,proof) := LeanData.theoremParts? tree |
    throw (IO.userError "Actual along has no parser proof")
  let some sig := LeanData.theoremSignature? statement | throw (IO.userError "Missing actual along signature")
  let some conclusion := LeanData.signatureConclusionTerm? sig.conclusion |
    throw (IO.userError "Missing actual along conclusion")
  let some wrappedConclusion := LeanSequence.termWrap? conclusion |
    throw (IO.userError s!"Actual conclusion wrapping fell back: {conclusion.category} {proofChildTags conclusion}")
  proofCoverage [conclusion] wrappedConclusion
  let terms := proofNodes conclusion
  let some forallTerm := terms.find? (fun p =>
    ["Lean.Parser.Term.forall","Lean.Parser.Term.«forall»"].contains p.category) |
    throw (IO.userError "Missing actual quantified conclusion")
  let some quantPlan := LeanSequence.termWrap? forallTerm |
    throw (IO.userError "Actual quantifier regions missing")
  proofCoverage [forallTerm] quantPlan
  let [intro,body] := quantPlan | throw (IO.userError "Actual forall region shape changed")
  let [relation] := body.parts.filter (!LeanSequence.white ·) |
    throw (IO.userError "Actual forall body is not one term")
  let some relPlan := LeanSequence.termWrap? relation |
    throw (IO.userError "Actual membership regions missing")
  proofCoverage [relation] relPlan
  let [subject,_,_] := relPlan | throw (IO.userError "Actual membership region shape changed")
  check (relation.category == "«term_∈_»") "Actual quantified body not membership"
  let anchorFor := fun (ps : List LeanData.Piece) (word : String) =>
    ((LeanSequence.piecesLeaves ps).filterMap fun x =>
      if x.1 == "identifier" && x.2.1 == word.toUTF8.data.toList then x.2.2.map Prod.snd else none).head?
  let some binderAnchor := anchorFor intro.parts "ribbon" |
    throw (IO.userError "Missing actual forall binder occurrence")
  let some subjectAnchor := anchorFor subject.parts "o" |
    throw (IO.userError "Missing actual membership subject occurrence")
  let some projection := terms.find? (fun p => p.category == "Lean.Parser.Term.proj" &&
    (proofNodes p).any (fun c => c.category == "identifier" && c.bytes == "filterMap".toUTF8.data.toList)) |
    throw (IO.userError "Missing actual parser projection with filterMap")
  let some projPlan := LeanSequence.termWrap? projection |
    throw (IO.userError s!"Actual filterMap projection fell back: {proofChildTags projection}")
  proofCoverage [projection] projPlan
  let some paren := (proofNodes projection).find? (·.category == "Lean.Parser.Term.paren") |
    throw (IO.userError "Missing actual parenthesized receiver")
  let some parenPlan := LeanSequence.termWrap? paren |
    throw (IO.userError s!"Actual parenthesized receiver fell back: {proofChildTags paren}")
  proofCoverage [paren] parenPlan
  IO.println s!"Actual along direct parser projection and parenthesized receiver retained: {proofChildTags projection}, {proofChildTags paren}"
  let some plan := LeanSequence.proofBody? proof |
    throw (IO.userError "Actual along body plan fell back")
  proofCoverage proof plan
  let nodes := proof.flatMap proofNodes
  let some simpNode := nodes.find? (fun p => p.category == "Lean.Parser.Tactic.simp" &&
    (String.fromUTF8? ⟨p.bytes.toArray⟩).any (·.contains "List.mem_append")) |
    throw (IO.userError "Missing actual long simp only list")
  let some wrappedSimp := LeanSequence.simpWrap? simpNode |
    throw (IO.userError s!"Actual simp wrap fell back: {reprStr (((proofNodes simpNode).map (fun p => (p.category,proofChildTags p))).take 28)}")
  proofCoverage [simpNode] wrappedSimp
  check ((wrappedSimp.filter (·.role == .nested)).length == 4) "Actual simp lemma count changed"
  let some induction := nodes.find? (·.category == "Lean.Parser.Tactic.induction") |
    throw (IO.userError s!"Actual induction tag not found: {(nodes.map LeanData.Piece.category).eraseDups}")
  let some branches := LeanSequence.proofTacticPlan? induction |
    throw (IO.userError s!"Actual induction alternatives fell back: {reprStr (((proofNodes induction).map (fun p => (p.category,proofChildTags p))).take 28)}")
  proofCoverage [induction] branches
  check ((branches.filter (·.role == .nested)).length == 1) "Actual induction has no nested branch region"
  let view ← openProofReading give start entry
  let some head := proofRowAt view "induction bs" | throw (IO.userError "Missing actual induction row")
  let some left := proofRowAt view "| nil" | throw (IO.userError "Missing actual nil branch")
  let some right := proofRowAt view "| cons" | throw (IO.userError "Missing actual cons branch")
  check (head.y.count < left.y.count && left.y.count < right.y.count &&
    left.x.count == right.x.count && head.x.count < left.x.count)
    "Actual production proof did not show ordered sibling alternatives under induction"
  checkWrappedBounds view [conclusion] "wide theorem conclusion"
  checkWrappedBounds view [simpNode] "wide simp list"
  snap out "proof-reading-production-wide" view
  let narrow ← play give view "%760,900"
  sameReading view narrow
  let some head := proofRowAt narrow "induction bs" | throw (IO.userError "Narrow induction row missing")
  let some left := proofRowAt narrow "| nil" | throw (IO.userError "Narrow nil branch missing")
  check (head.y.count < left.y.count && head.x.count < left.x.count)
    "Narrow actual proof did not retain branch indentation"
  IO.println s!"Actual narrow along rows: {reprStr ((sourceRows narrow).take 40)}"
  checkWrappedBounds narrow [conclusion] "narrow theorem conclusion"
  checkWrappedBounds narrow [simpNode] "narrow simp list"
  -- The exact original quantified binder and membership subject must
  -- stay on their semantic connective/relation row at both widths.
  for (label,w) in [("wide",view),("narrow",narrow)] do
    let some binderRow := proofAnchorRow? w binderAnchor |
      throw (IO.userError s!"Missing actual {label} quantified binder row")
    let some subjectRow := proofAnchorRow? w subjectAnchor |
      throw (IO.userError s!"Missing actual {label} membership subject row")
    check (binderRow.contains "∧ ∀ ribbon spare,")
      s!"Actual {label} connective and quantifier separated: {binderRow}"
    check (subjectRow.contains "o ∈")
      s!"Actual {label} subject and relation separated: {subjectRow}"
    IO.println s!"Actual {label} grouped rows: {binderRow} / {subjectRow}"
  let wideRows := proofAnchorCountRows view conclusion
  let narrowRows := proofAnchorCountRows narrow conclusion
  check (wideRows > 0 && wideRows ≤ narrowRows)
    "Wider theorem has more source-owned conclusion rows than narrow theorem"
  IO.println s!"Actual conclusion source-owned rows wide/narrow: {wideRows}/{narrowRows}"
  let some intro := proofRowAt narrow "simp only" | throw (IO.userError "Narrow simp heading missing")
  let some last := proofRowAt narrow "List.mem_append" | throw (IO.userError "Narrow last actual lemma missing")
  check (intro.y.count < last.y.count && intro.x.count < last.x.count)
    "Narrow actual simp list did not stack original lemma rows under its heading"
  snap out "proof-reading-production-narrow" narrow
  measureReadingPosition give view statement proof simpNode
  -- Stable proof identifiers are not automatically editable source tokens.
  -- The authoritative identifier whitelist deliberately excludes tactic
  -- syntax; preserve the actual addresses without bypassing its guard.
  let origins := (LeanSequence.piecesLeaves proof).filterMap fun x =>
    if x.1 == "identifier" && x.2.1 == "rest".toUTF8.data.toList then x.2.2.map Prod.snd
    else none
  check (origins.eraseDups.length ≥ 2 &&
    origins.all (fun anchor => (LeanData.activeEditableSpelling? view.m.doc anchor).isNone))
    "Actual repeated proof identifier authorization unexpectedly changed"
  let mut seen := 0
  for (_,piece) in view.presented.placed do
    for (mark,_,_) in piece.fitted.placed.rooms do
      if let .textLink link := mark then
        if link.expected == "rest" && link.address.anchor.any (origins.contains ·) then
          check (!LeanData.textLinkAllowed view.m.doc view.m.library link)
            "Read-only proof identifier acquired an editable link"
          seen := seen+1
  check (seen > 0) "Actual proof projection omitted its original repeated identifier links"
  let raw ← chooseMenu give view .presetRaw
  check (raw.m.preset == .raw && sameDoc raw.m.doc view.m.doc) "Actual proof Raw fallback changed the graph"
  snap out "proof-reading-production-raw" raw
  let normal ← chooseMenu give raw .presetAll
  sameReading view normal
  IO.println "Actual along proof hierarchy, repeated read-only identifier addresses, Raw and normal graph unchanged"

/-- Authoritative numeric spelling markers are permitted inside proof terms,
    unlike identifiers under tactic syntax. Exercise real compiler capture,
    actual visible occurrence selection and ordinary writes, not a bypass. -/
private unsafe def checkRepeatedProofNumerals (give : Outside.Effects) (start : Boxed.Window)
    (out : System.FilePath) : IO Unit := do
  let file := out / "ProofReadingRepeat.lean"
  let source := "theorem repeatedProof : (7 : Nat) + 0 = 7 := by\n  simp only [show (7 : Nat) + 0 = 7 from rfl, Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.one_mul, Nat.mul_zero, Nat.zero_mul, Nat.add_assoc, Nat.add_comm]\n"
  IO.FS.writeFile file source
  let opened ← importNumericSource give start file.toString
  let (originalChecked,originalReport) ← reportNumericCheck give opened
  check (originalReport.checked && originalReport.errors == 0) "Original actual numeral proof did not directly elaborate"
  let loaded ← play give originalChecked "<esc>"
  let some entry := outlineEntry? loaded "theorem repeatedProof" |
    throw (IO.userError "Missing real repeated-numeral proof")
  let tree ← actualProofTree loaded entry
  let some (_,proof) := LeanData.theoremParts? tree |
    throw (IO.userError "Missing real numeric proof body")
  let some plan := LeanSequence.proofBody? proof |
    throw (IO.userError "Numeric proof reading fell back")
  proofCoverage proof plan
  let some simpNode := (proof.flatMap proofNodes).find? (·.category == "Lean.Parser.Tactic.simp") |
    throw (IO.userError "Missing actual wrapped numeral simp list")
  let some wrapped := LeanSequence.simpWrap? simpNode |
    throw (IO.userError "Actual numeral-bearing simp list fell back")
  proofCoverage [simpNode] wrapped
  let wide ← openProofReading give loaded entry
  checkWrappedBounds wide [simpNode] "wide numeral simp list"
  snap out "proof-reading-numerals-wide" wide
  let view ← play give wide "%760,900"
  sameReading wide view
  checkWrappedBounds view [simpNode] "narrow numeral simp list"
  snap out "proof-reading-numerals-narrow" view
  let origins := (LeanSequence.piecesLeaves proof).filterMap fun x =>
    if x.2.1 == "7".toUTF8.data.toList then x.2.2.map Prod.snd else none
  let eligible := origins.filterMap fun anchor =>
    (LeanData.activeEditableSpelling? view.m.doc anchor).map fun path => (anchor,path)
  check (eligible.length == 2 && (eligible.map Prod.fst).eraseDups.length == 2 &&
    (eligible.map Prod.snd).eraseDups.length == 2)
    "Expected two distinct real authorized proof numeral occurrences"
  let targetsFor := fun (w : Boxed.Window) => Id.run do
    let mut targets : List (TextLink × Point) := []
    for (base,piece) in w.presented.placed do
      for (mark,origin,room) in piece.fitted.placed.rooms do
        if let .textLink link := mark then
          if link.expected == "7" && eligible.any (fun (anchor,path) =>
              link.address.anchor == some anchor && link.path == path) then
            let point := w.origin + base + origin + (⟨room.width.half,0⟩ : Point)
            if point.x.count ≥ 0 && point.y.count ≥ 0 && point.x.count < w.width.count &&
                point.y.count < w.height.count &&
                (Boxed.textLinkUnder w.m w.presented (point-w.origin)).any
                  (fun (l,_,_) => l == link) then
              targets := (link,point) :: targets
    return targets
  let wideTargets := targetsFor wide
  let targets := targetsFor view
  let distinct := fun (xs : List (TextLink × Point)) => (xs.map fun (link,_) => link.path).eraseDups
  check ((distinct wideTargets).length == 2 && (distinct targets).length == 2 &&
    (distinct targets).all ((distinct wideTargets).contains ·))
    "Both actual proof numeral occurrences must be visible, authorized and identical across widths"
  let some (link,point) := targets.head? | throw (IO.userError "Actual numeric proof link missing")
  let selected ← play give view s!"@c:{point.x.count},{point.y.count}"
  check (selected.m.focus.any (·.path == link.path)) "Proof link did not reach its real graph occurrence"
  let edited ← playEvents give selected (script "<c-a>" ++ [.text "8"] ++ script "<enter>")
    "actual proof numeral edit"
  let some expected := view.m.doc.set link.path (.text "8") |
    throw (IO.userError "Missing exact expected proof edit")
  check (sameDoc edited.m.doc expected && edited.m.undo.length == view.m.undo.length+1 &&
    !(link.matches edited.m.doc edited.m.library)) "Proof edit affected another occurrence or reused stale link"
  let restored ← play give edited "<c-z>"
  check (sameDoc restored.m.doc view.m.doc &&
    (← get (LeanData.exportBytes restored.m.doc)) == source.toUTF8.data.toList &&
    (← IO.FS.readFile file) == source)
    "Actual proof numeral edit Undo did not restore exact graph/source bytes"
  let restoredWide ← play give restored "%1200,900"
  let (_checked,report) ← reportNumericCheck give restoredWide
  check (report.checked && report.errors == 0) "Restored actual numeral proof did not directly elaborate"
  IO.println "Actual repeated authorized proof numerals: two distinct visible links, exact single occurrence edit/Undo and fresh checked proof"

private unsafe def verifyTacticMath (give : Outside.Effects) (start : Boxed.Window)
    (ws : NativeSourceWorkspace.Workspace) (out : System.FilePath) : IO Unit := do
  let file := (ws.root / "examples/EquationMath.lean").toString
  let original ← IO.FS.readBinFile file
  let math ← importNumericSource give start file
  checkMathProofReading give math out
  let (checked,report,proof) ← checkedProof give math "theorem tally_append"
  check (proof.tactics.length == 2 && proof.omitted == 0 && proof.tactics.all (fun t =>
    t.spelling.startsWith "simp" && t.before.total == 1 && t.after.total == 0 &&
    t.before.goals.any (fun g => g.contains "⊢ tally" && g.contains "ys : List Nat")))
    "Expected actual tally_append goals and contexts"
  snap out "proof-math-list" checked
  let detail ← proofDetail give checked report 0
  check ((detail.m.browseRows (← browser detail)).any (·.name == "No goals")) "Actual solved tactic didn't show no goals"
  snap out "proof-math-detail" detail
  IO.FS.writeFile (out / "proof-math-report.json") (CheckReport.toWire report).compress
  let clean ← play give checked "<esc>"
  let (edited,_,_) ← editNumericSource give clean "def tally" "0" "1"
  check (edited.m.documentRevision > proof.request.revision && (Graph.currentProof? edited.m report).isNone &&
    (Graph.rows edited.m (.checkDiagnostic report report.diagnostics.length)).isEmpty)
    "Stale actual proof state remained available after write"
  let some entry := outlineEntry? edited "theorem tally_append" | throw (IO.userError "Missing edited theorem")
  let focused ← focusEntry give edited entry
  let (rejected,bad) ← reportNumericCheck give focused
  check (!bad.checked && bad.proof.isNone && bad.errors > 0) "Invalid mathematical edit presented checked proof goals"
  snap out "proof-math-rejected" rejected
  let restored ← play give (← play give rejected "<esc>") "<c-z>"
  check (sameDoc restored.m.doc math.m.doc && (Graph.currentProof? restored.m report).isNone &&
    restored.m.documentRevision > edited.m.documentRevision) "Exact Undo reused a stale proof request"
  let (_fresh,freshReport,fresh) ← checkedProof give restored "theorem tally_append"
  check (fresh.request.nonce != proof.request.nonce && fresh.request.revision > proof.request.revision &&
    fresh.tactics == proof.tactics && freshReport.checked &&
    (← get (LeanData.exportBytes restored.m.doc)) == original.data.toList && (← IO.FS.readBinFile file) == original)
    "Fresh proof after exact Undo failed identity, actual state, or source bytes"
  IO.println "Actual tally_append: two canonical simp states, 1→0 goals, real context; invalid edit rejected without proof; old state expired after write/Undo; fresh check restored exact states/source"

private unsafe def verifyTacticProduction (give : Outside.Effects) (start : Boxed.Window)
    (out : System.FilePath) : IO Unit := do
  checkProductionProofReading give start out
  checkRepeatedProofNumerals give start out
  let (checked,report,proof) ← checkedProof give start "theorem along"
  let some (split,i) := proof.tactics.zipIdx.find? (fun (t,_) => t.spelling.startsWith "rcases") |
    throw (IO.userError "Missing actual production rcases state")
  check (split.before.total == 1 && split.after.total == 2 && split.after.goals.length == 2 &&
    proof.tactics.any (fun t => t.spelling.startsWith "simp" && t.before.total == 1 && t.after.total == 1) &&
    proof.tactics.any (fun t => t.spelling.startsWith "exact" && t.after.total == 0))
    "Actual production tactic transitions not captured"
  -- The check-result card includes all diagnostics before tactic rows. Use
  -- its real filter to reach the nontrivial branch regardless of CI size.
  let filtered ← playEvents give checked [.text "Tactic · rcases"] "filter actual production tactic"
  let detail ← proofDetail give filtered report i
  snap out "proof-production-detail" detail
  IO.FS.writeFile (out / "proof-production-report.json") (CheckReport.toWire report).compress
  sameReading start detail
  IO.println s!"Actual ProjectionFields.along: {proof.tactics.length} canonical tactic states, actual rcases 1→2 local goals, simp 1→1, exact closes"

private unsafe def awaitSwap (give : Outside.Effects) (start : Boxed.Window) : IO Boxed.Window := do
  let deadline := (← IO.monoMsNow) + 65000
  let mut w := start
  while w.m.prompt.any (fun | .browse b => (b.view matches .equationSwapWorking _ _) | _ => false) do
    check ((← IO.monoMsNow) < deadline) "Actual native equation worker did not finish"
    IO.sleep 10
    w := (← Outside.given give w).1.sent
    checkWindow w
  return w

private unsafe def focusEquation (give : Outside.Effects) (start : Boxed.Window) (heading : String) :
    IO (Boxed.Window × SourceLibrary.Entry) := do
  let some entry := outlineEntry? start heading | throw (IO.userError s!"Missing equation {heading}")
  let focused ← focusEntry give start entry
  check (Graph.equationOwner? focused.m == some entry.id && focused.m.can .swapEquations)
    "Expected native actual equation declaration focus"
  return (focused,entry)

private unsafe def chooseFirstPair (give : Outside.Effects) (focused : Boxed.Window) (entry : SourceLibrary.Entry) :
    IO (Boxed.Window × LeanEquationEdit.Request) := do
  let chooser ← chooseMenu give focused .swapEquations
  let b ← browser chooser
  check (b.view == .equationSwap entry.id) "Edit menu did not open actual focused equation chooser"
  let some row := (chooser.m.browseRows b).head? | throw (IO.userError "Expected adjacent graph equation choices")
  let .swapEquations req := row.target | throw (IO.userError "Expected actual swap request")
  return (chooser,req)

private unsafe def checkSuccessfulSwap (give : Outside.Effects) (before pending : Boxed.Window)
    (req : LeanEquationEdit.Request) : IO Boxed.Window := do
  check ((← browser pending).view matches .equationSwapWorking _ _)
    "Equation move was not acknowledged as cancellable checking"
  sameReading before pending
  let moved ← awaitSwap give pending
  if let some (.browse b) := moved.m.prompt then
    throw (IO.userError (b.problem.getD "Actual graph swap left a modal card open"))
  get (NativeEquationSwap.verifyReturned before.m.doc moved.m.doc req)
  check (moved.m.undo.length == before.m.undo.length+1 && moved.m.dirty &&
    moved.m.documentRevision > before.m.documentRevision && moved.m.focus == before.m.focus)
    "Actual checked swap was not one ordinary history step with focus retained"
  return moved

/-- Generic graph reorder must not offer a second, unchecked path
through the compiler-owned command/alternative lists. Test the actual
whole-document keyboard selection and the selected real Raw clause;
an ordinary extra field does not make an alias writable. -/
private unsafe def verifyProtectedReorder (give : Outside.Effects) (whole focused : Boxed.Window)
    (entry : SourceLibrary.Entry) (out : System.FilePath) : IO Unit := do
  let command ← play give whole "<tab>"
  let some selected := command.m.selection | throw (IO.userError "No actual source command selection")
  check ([Step.key Kinds.entries].isPrefixOf selected.path && command.m.focus.isNone &&
    ((Display.notebookEntries? command.m.doc.root).any (·.size > 1)) &&
    !command.m.can .moveEarlier && !command.m.can .moveLater)
    "Generic list reorder advertised an unchecked source command mutation"
  let denied ← play give command "<c-s-f> <c-s-b>"
  sameReading command denied
  check (denied.m.selection == command.m.selection && denied.m.documentRevision == command.m.documentRevision) "Refused source reorder changed selection/revision"
  let some stored := focused.m.doc.definition? entry.id | throw (IO.userError "Missing actual equation owner")
  let some choice := (LeanEquationEdit.choices stored).head? | throw (IO.userError "Missing actual clause choice")
  let listPath := entry.path ++ choice.listPath.map TreeStep.step
  let clausePath := listPath ++ [.element choice.leftPos]
  let some holder := focused.m.doc.location? listPath | throw (IO.userError "Missing actual compiler list storage")
  check (!focused.m.sourceListAllowed listPath holder) "Compiler list path was not protected"
  let raw ← play give focused "<c-3>"
  -- Reveal existing Raw ancestors/selection before playing the real command
  -- key; no graph or source bytes are synthesized for this negative test.
  let prefixes := (List.range (clausePath.length+1)).map (fun n => (clausePath.take n,false))
  let expanded := raw.m.folding (prefixes ++ raw.m.paneFolds.filter (fun (p,_) => !p.isPrefixOf clausePath))
  let selection := { expanded.rest clausePath with reveal := true }
  let selected := (raw.edited selection.emitted).settled.sent
  check (selected.m.selection.any (·.path == clausePath) && selected.reading.drawn selected.m &&
    !selected.m.can .moveEarlier && !selected.m.can .moveLater)
    "Actual Raw compiler clause not selected/protected"
  let unchanged ← play give selected "<c-s-f> <c-s-b>"
  sameReading selected unchanged
  check (unchanged.m.selection == selected.m.selection && unchanged.m.documentRevision == selected.m.documentRevision) "Refused Raw clause reorder changed selection/revision"
  let context ← play give unchanged "<s-f10>"
  let some menu := context.m.contextMenu? | throw (IO.userError "Missing actual selected-clause context menu")
  check (context.m.menu.any (·.1 == Menu.contextIndex) &&
    menu.commands.contains .swapEquations && !menu.commands.contains .moveEarlier &&
    !menu.commands.contains .moveLater && menu.commands.all context.m.can)
    "Context must offer only checked source Swap, not competing generic Move"
  snap out "equation-swap-context" context
  let some swapIndex := menu.commands.findIdx? (· == .swapEquations) | throw (IO.userError "Missing legal checked Swap")
  let chooser ← click give context (.menu (Menu.entryTag+swapIndex))
  check ((← browser chooser).view == .equationSwap entry.id) "Context did not dispatch to the existing checked equation chooser"
  sameReading unchanged chooser
  let closed ← play give chooser "<esc>"
  sameReading unchanged closed

  -- Mixed ordinary metadata remains editable, but an ordinary extra
  -- field referring to a compiler anchor does not acquire write access.
  let label ← CellId.new
  let some (.record fields) := focused.m.doc.root | throw (IO.userError "Missing source root")
  let ordinaryDoc : Document := {root := some (.record (fields.set label trivial (Value.listOf [.text "a",.text "b"]))), cells := focused.m.doc.cells.insert label (Builtin.named "ordinary annotation")}
  let mixed : Model := {doc := ordinaryDoc}
  check (mixed.sourceListAllowed [.key label] ⟨.root,[.key label]⟩)
    "Ordinary extra root list in a known source graph must remain ordinary"
  let editable ← get (LeanAuthoritative.editablePaths focused.m.doc)
  let some (anchor,_,_) := editable.head? | throw (IO.userError "Expected actual compiler edit anchor")
  let some (.record fields) := ordinaryDoc.root | throw (IO.userError "Missing mixed data root")
  let aliasDoc := {ordinaryDoc with root := some (.record (fields.set label trivial (.cell anchor)))}
  let alias : Model := {doc := aliasDoc}
  let aliasPath : Path := [.key label,.follow,.key LeanData.modeKey]
  let some aliasLocation := aliasDoc.location? aliasPath | throw (IO.userError "Missing real compiler cell alias")
  check ((alias.at? aliasPath).any (fun | .list _ => true | _ => false) &&
    !alias.sourceListAllowed aliasPath aliasLocation) "Ordinary alias bypassed compiler cell ownership"
  let unknownDoc := {ordinaryDoc with root := some (.record (fields.set LeanData.compilerGraphVersionField trivial (.text "unknown compiler version")))}
  let unknown : Model := {doc := unknownDoc}
  check (!unknown.sourceListAllowed [.key label] ⟨.root,[.key label]⟩ &&
    !(LibraryAttach.validate unknownDoc).isOk)
    "Unknown source schema must not acquire ordinary reorder or static-library trust"
  IO.println "Compiler-owned actual command/Raw clause reorder inert, ordinary extra data allowed, real compiler anchor alias and unknown schema refused"

private unsafe def verifyEquationSwaps (give : Outside.Effects) (work : NativeEquationSwap.Work)
    (files : Outside.Files) (initial : Boxed.Window) (ws : NativeSourceWorkspace.Workspace)
    (out : System.FilePath) : IO Unit := do
  let toolPath := (ws.root / "Progred/Toolpaths.lean.gid").toString
  let originalGraph ← IO.FS.readFile toolPath
  let expectedDoc ← get (← GidText.parse originalGraph)
  let original : ByteArray := ⟨(← get (LeanData.exportBytes expectedDoc)).toArray⟩
  check (!(← (ws.root / ".lake/build/gid-source/Progred/Toolpaths.lean").pathExists) &&
    (← IO.FS.readBinFile (ws.root / ".lake/build/gid-direct-input/Progred/Toolpaths.lean.gid")) == originalGraph.toUTF8)
    "Equation swap must open the actual direct-compiled Toolpaths authority"
  let chooser ← chooseMenu give initial .sourceWorkspace
  let picker ← if (← browser chooser).view == .sourceWorkspacePath then enterPath give chooser ws.root.toString
    else if chooser.m.sourceFolder == some ws.root.toString then pure chooser
    else do
      let folder ← click give chooser (.prompt Model.browserSourceFolder)
      enterPath give folder ws.root.toString
  let tool ← chooseSource give picker "Toolpaths.lean.gid" "Progred/Toolpaths.lean.gid"
  check (sameDoc tool.m.doc expectedDoc && tool.m.file == some toolPath)
    "Actual saved Toolpaths authority did not open with exact graph identities"
  let (focused,entry) ← focusEquation give tool "def Face.inverse"
  verifyProtectedReorder give tool focused entry out
  let (chooser,_req) ← chooseFirstPair give focused entry
  let rows := chooser.m.browseRows (← browser chooser)
  check (rows.length == 5 && rows.head?.any (fun r => r.name.contains "| .top" && r.name.contains "| .bottom"))
    "Expected the five actual adjacent choices of six production cases"
  snap out "equation-swap-chooser" chooser
  -- Cancel a real pending worker without mutating current graph/history.
  let pending ← click give chooser (.prompt Model.browserRow)
  sameReading focused pending
  snap out "equation-swap-checking" pending
  let w := (← Outside.given give pending).1.sent
  check (← work.busy) "Real equation worker was not active or queued"
  let cancelled ← play give w "<esc>"
  sameReading focused cancelled
  check cancelled.m.prompt.isNone "Escape did not dismiss checking card"
  let mut stable := cancelled
  let deadline := (← IO.monoMsNow) + 65000
  while ← work.busy do
    check ((← IO.monoMsNow) < deadline) "Cancelled worker was not reaped"
    IO.sleep 10
    stable := (← Outside.given give stable).1.sent
  sameReading focused stable
  -- A forged stale revision is not executed, even with the correct owner.
  let (chooser,req) ← chooseFirstPair give stable entry
  let rejected := chooser.edited (← give.respond {chooser.m with equationSwapAsked := some {req with revision := req.revision+1}})
  check (!(← work.busy) && sameDoc rejected.m.doc focused.m.doc && rejected.m.equationSwapAsked.isNone)
    "Stale proof revision started a graph-changing task"
  let t ← IO.monoMsNow
  let pending ← click give rejected.sent (.prompt Model.browserRow)
  let ack := (← IO.monoMsNow)-t
  let moved ← checkSuccessfulSwap give focused pending req
  let elapsed := (← IO.monoMsNow)-t
  let text := (String.fromUTF8? original).getD ""
  let wanted := text.replace "| .top => .top | .bottom => .bottom" "| .bottom => .bottom | .top => .top"
  let exported ← get (LeanData.exportBytes moved.m.doc)
  check (wanted != text && wanted.toUTF8.data.toList == exported &&
    (← IO.FS.readFile toolPath) == originalGraph) "Production swap didn't preserve exact bytes outside the two clauses or original authority"
  let oldPlan ← get (LeanAuthoritative.sourcePlan focused.m.doc)
  let newPlan ← get (LeanAuthoritative.sourcePlan moved.m.doc)
  check (oldPlan.activeEntries == newPlan.activeEntries && oldPlan.anchors.length == newPlan.anchors.length &&
    oldPlan.anchors.all newPlan.anchors.contains && oldPlan.anchors != newPlan.anchors)
    "Actual production source anchors or command identities were recreated"
  snap out "equation-swap-production" moved
  let undone ← play give moved "<c-z>"
  check (sameDoc undone.m.doc focused.m.doc && undone.m.redo.length == focused.m.redo.length+1)
    "Equation move Undo did not restore every original graph value"
  let redone ← play give undone "<c-s-z>"
  check (sameDoc redone.m.doc moved.m.doc) "Equation move Redo did not restore the checked graph"
  let saved ← enterPath give (← chooseMenu give redone .saveAs) "Toolpaths-equation-moved.lean.gid"
  let .ok serialized ← files.read "Toolpaths-equation-moved.lean.gid" | throw (IO.userError "Actual equation graph Save missing")
  let .ok restored ← GidText.parse serialized | throw (IO.userError "Saved equation graph unreadable")
  check (sameDoc restored moved.m.doc && sameDoc saved.m.doc moved.m.doc) "Equation Save changed exact graph"
  let reopened ← enterPath give (← chooseMenu give saved .open_) "Toolpaths-equation-moved.lean.gid"
  check (sameDoc reopened.m.doc moved.m.doc && reopened.m.undo.isEmpty) "Equation Open changed stored identities"
  let (checked,report) ← reportNumericCheck give reopened
  check (report.checked && report.errors == 0) "Direct check of saved moved production equations failed"
  IO.FS.writeFile (out / "Toolpaths-equation-original.lean.gid") (GidText.writeCompactSelective focused.m.doc)
  IO.FS.writeFile (out / "Toolpaths-equation-request.txt") s!"{req.owner.hex} {req.left.hex} {req.right.hex} {req.revision}\n"
  IO.FS.writeFile (out / "Toolpaths-equation-moved.lean.gid") serialized
  IO.FS.writeFile (out / "Toolpaths-equation-moved-export.lean") wanted
  IO.println s!"Actual native production equation move: ack {ack}ms, checked commit {elapsed}ms; existing six cases, exact anchors/source, cancel/stale request, one-step Undo/Redo, Save/Open, independent direct check passed"
  let done ← play give checked "<esc>"
  let mathPath := (ws.root / "examples/EquationSwapMath.lean").toString
  let originalMath ← IO.FS.readBinFile mathPath
  let math ← importNumericSource give done mathPath
  let (bit,bitEntry) ← focusEquation give math "def bitCode"
  let picker ← play give bit "<c-s-m>"
  check ((← browser picker).view == .equationSwap bitEntry.id) "Actual equation swap shortcut didn't open its focused chooser"
  let some firstRow := (picker.m.browseRows (← browser picker)).head? | throw (IO.userError "Missing real math swap row")
  let .swapEquations bitReq := firstRow.target | throw (IO.userError "Missing actual math swap intent")
  let edited ← checkSuccessfulSwap give bit (← click give picker (.prompt Model.browserRow)) bitReq
  let mathText := (String.fromUTF8? originalMath).getD ""
  let mathWanted := mathText.replace "| false => 0\n  | true => 1\n\ntheorem bitCode_true" "| true => 1\n  | false => 0\n\ntheorem bitCode_true"
  check (mathWanted != mathText && (← get (LeanData.exportBytes edited.m.doc)) == mathWanted.toUTF8.data.toList)
    "First actual math equation command did not preserve exact rest of source"
  let (verified,report) ← reportNumericCheck give edited
  check (report.checked && report.errors == 0) "Moved mathematical theorem claims failed direct check"
  let afterBit ← play give verified "<esc>"
  let (classifier,entry) ← focusEquation give afterBit "def classifier"
  let (invalid,_) ← chooseFirstPair give classifier entry
  let refused ← awaitSwap give (← click give invalid (.prompt Model.browserRow))
  let b ← browser refused
  check (b.problem.isSome && b.view == .equationSwap entry.id &&
    refused.m.documentRevision == classifier.m.documentRevision) "Invalid overlapping equation order committed or lacked compiler rejection"
  sameReading classifier refused
  snap out "equation-swap-rejected" refused
  let afterReject ← play give refused "<esc>"
  let (comments,cEntry) ← focusEquation give afterReject "def commented"
  let unavailable ← chooseMenu give comments .swapEquations
  check ((← browser unavailable).view == .equationSwap cEntry.id &&
    (unavailable.m.browseRows (← browser unavailable)).isEmpty && !(← work.busy))
    "Comment-owned ambiguous clauses offered unsafe reordering"
  sameReading comments unavailable
  snap out "equation-swap-comments" unavailable
  let restored ← play give (← play give unavailable "<esc>") "<c-z>"
  check (sameDoc restored.m.doc math.m.doc &&
    (← get (LeanData.exportBytes restored.m.doc)) == originalMath.data.toList &&
    (← IO.FS.readBinFile mathPath) == originalMath)
    "Math equation Undo or refused swap changed original graph/source"
  IO.FS.writeFile (out / "Math-equation-moved.lean.gid") (GidText.writeCompactSelective edited.m.doc)
  IO.FS.writeFile (out / "Math-equation-moved-export.lean") mathWanted
  IO.println "Actual math first-command swap: true/false laws directly checked; ordered wildcard rejected atomically; comment ambiguity unavailable; exact Undo/source bytes passed"

private unsafe def awaitInsert (give : Outside.Effects) (start : Boxed.Window) : IO Boxed.Window := do
  let deadline := (← IO.monoMsNow) + 65000
  let mut w := start
  while w.m.prompt.any (fun | .browse b => (b.view matches .equationInsertWorking _ _) | _ => false) do
    check ((← IO.monoMsNow) < deadline) "Actual native insertion worker did not finish"
    IO.sleep 10
    w := (← Outside.given give w).1.sent
    checkWindow w
  return w

private unsafe def openInsertSite (give : Outside.Effects) (focused : Boxed.Window)
    (entry : SourceLibrary.Entry) (targetText : String) (shortcut : Bool := false) : IO Boxed.Window := do
  let picker ← if shortcut then play give focused "<c-s-t>" else chooseMenu give focused .insertEquation
  let browserState ← browser picker
  check (browserState.view == .equationInsert entry.id .equation) "Expected real insertion site chooser"
  let rows := picker.m.browseRows browserState
  let some i := rows.findIdx? (fun row => row.name.contains targetText) | throw (IO.userError "Missing actual insertion target case")
  let moved ← play give picker (String.intercalate " " (List.replicate i "<down>"))
  let b ← browser moved
  check (b.choice == i && i < rows.length) "Actual insertion site keyboard navigation failed"
  let draft ← click give moved (.prompt (Model.browserRow+i))
  let .equationInsertDraft owner _ revision .equation := (← browser draft).view |
    throw (IO.userError "Actual insertion site did not open typed draft")
  check (owner == entry.id && revision == focused.m.documentRevision) "Draft anchored to wrong revision or declaration"
  sameReading focused draft
  return draft

private unsafe def typeInsert (give : Outside.Effects) (draft : Boxed.Window) (text : String) :
    IO (Boxed.Window × LeanEquationEdit.InsertRequest) := do
  let field ← click give draft (.prompt Prompt.fieldTag)
  let typed ← playEvents give field (script "<c-a>" ++ [.text text]) "actual Lean equation draft"
  let b ← browser typed
  check (b.query.text == text && typed.inputAt.isSome) "Native draft did not keep exact authored text and visible caret"
  let some row := (typed.m.browseRows b).head? | throw (IO.userError "Missing actual Insert and check action")
  let .insertEquation req := row.target | throw (IO.userError "Wrong typed insertion request")
  check (req.text == text) "Native draft request changed its actual text"
  return (typed,req)

private unsafe def successfulInsert (give : Outside.Effects) (before pending : Boxed.Window)
    (req : LeanEquationEdit.InsertRequest) : IO Boxed.Window := do
  check ((← browser pending).view matches .equationInsertWorking _ _)
    "Insertion was not acknowledged as cancellable checking"
  sameReading before pending
  let inserted ← awaitInsert give pending
  if let some (.browse b) := inserted.m.prompt then
    throw (IO.userError (b.problem.getD "Actual insertion left a modal card open"))
  get (NativeEquationSwap.verifyInserted before.m.doc inserted.m.doc req)
  check (inserted.m.undo.length == before.m.undo.length+1 && inserted.m.dirty &&
    inserted.m.documentRevision > before.m.documentRevision && inserted.m.focus == before.m.focus)
    "Actual checked insertion was not one ordinary history step with focus retained"
  return inserted

private unsafe def verifyEquationInserts (give : Outside.Effects) (work : NativeEquationSwap.Work)
    (files : Outside.Files) (initial : Boxed.Window) (ws : NativeSourceWorkspace.Workspace)
    (out : System.FilePath) : IO Unit := do
  let path := (ws.root / "Progred/Slim.lean").toString
  let original ← IO.FS.readBinFile path
  let slim ← importNumericSource give initial path
  let (focused,entry) ← focusEquation give slim "def Operator.ofName"
  let draftText := "| \"power\" => some ⟨\"^\", 80, .right⟩"
  let draft ← openInsertSite give focused entry "| _ => none"
  let (typed,req) ← typeInsert give draft draftText
  snap out "equation-insert-draft" typed
  let pending ← click give typed (.prompt Model.browserRow)
  sameReading focused pending
  snap out "equation-insert-checking" pending
  let running := (← Outside.given give pending).1.sent
  check (← work.running.get).isSome "Actual insertion task did not start"
  let cancelled ← play give running "<esc>"
  sameReading focused cancelled
  let mut stable := cancelled
  let deadline := (← IO.monoMsNow) + 65000
  while ← work.busy do
    check ((← IO.monoMsNow) < deadline) "Cancelled insertion task was not reaped"
    IO.sleep 10
    stable := (← Outside.given give stable).1.sent
  sameReading focused stable
  let draft ← openInsertSite give stable entry "| _ => none"
  let (typed,req) ← typeInsert give draft draftText
  -- Request identity is checked against exact current text and revision.
  let stale := typed.edited (← give.respond { typed.m with equationInsertAsked := some {req with revision := req.revision+1} })
  check (!(← work.busy) && sameDoc stale.m.doc focused.m.doc && stale.m.equationInsertAsked.isNone)
    "Stale insertion request started a graph-changing task"
  let started ← IO.monoMsNow
  let pending ← click give stale.sent (.prompt Model.browserRow)
  let ack := (← IO.monoMsNow)-started
  let inserted ← successfulInsert give focused pending req
  let elapsed := (← IO.monoMsNow)-started
  let text := (String.fromUTF8? original).getD ""
  let wanted := text.replace "| _ => none" (draftText ++ "\n  | _ => none")
  check (wanted != text && wanted.toUTF8.data.toList == (← get (LeanData.exportBytes inserted.m.doc)) &&
    (← IO.FS.readBinFile path) == original) "Production insertion changed bytes beyond the new clause"
  let oldPlan ← get (LeanAuthoritative.sourcePlan focused.m.doc)
  let newPlan ← get (LeanAuthoritative.sourcePlan inserted.m.doc)
  let fresh := newPlan.anchors.filter (!oldPlan.anchors.contains ·)
  check (oldPlan.activeEntries == newPlan.activeEntries && !fresh.isEmpty &&
    newPlan.anchors.filter (!fresh.contains ·) == oldPlan.anchors &&
    inserted.m.doc.cells.size == focused.m.doc.cells.size+fresh.length)
    "Insertion changed surviving source/command identities or created unrelated cells"
  snap out "equation-insert-production" inserted
  -- Newly parsed numeric literal is a genuine ordinary editable anchor.
  let (numeric,anchor,_) ← editNumericSource give inserted "def Operator.ofName" "80" "81"
  check (fresh.contains anchor) "New equation numeric was not its fresh source-backed token"
  let (numericChecked,nReport) ← reportNumericCheck give numeric
  check (nReport.checked && nReport.errors == 0) "Newly authored numeric token cannot directly check after normal editing"
  let numericUndo ← play give (← play give numericChecked "<esc>") "<c-z>"
  check (sameDoc numericUndo.m.doc inserted.m.doc) "New token Undo did not restore insertion"
  let undone ← play give numericUndo "<c-z>"
  check (sameDoc undone.m.doc focused.m.doc && fresh.all (fun c => !undone.m.doc.cells.contains c))
    "Insertion Undo did not restore all old graph values or remove new cells"
  let redone ← play give undone "<c-s-z>"
  check (sameDoc redone.m.doc inserted.m.doc) "Redo recreated or lost new stable identities"
  let saved ← enterPath give (← chooseMenu give redone .saveAs) "Slim-equation-inserted.lean.gid"
  let .ok serialized ← files.read "Slim-equation-inserted.lean.gid" | throw (IO.userError "Actual inserted graph Save missing")
  let .ok restored ← GidText.parse serialized | throw (IO.userError "Saved inserted graph unreadable")
  check (sameDoc restored inserted.m.doc && sameDoc saved.m.doc inserted.m.doc) "Insertion Save changed graph"
  let reopened ← enterPath give (← chooseMenu give saved .open_) "Slim-equation-inserted.lean.gid"
  check (sameDoc reopened.m.doc inserted.m.doc && reopened.m.undo.isEmpty) "Insertion Open lost identities"
  let (checked,report) ← reportNumericCheck give reopened
  check (report.checked && report.errors == 0) "Saved inserted production graph failed independent direct check"
  IO.FS.writeFile (out / "Slim-equation-original.lean.gid") (GidText.writeCompactSelective focused.m.doc)
  IO.FS.writeFile (out / "Slim-equation-insert-request.txt") s!"{req.owner.hex} {req.target.hex} {req.revision}\n"
  IO.FS.writeFile (out / "Slim-equation-draft.txt") draftText
  IO.FS.writeFile (out / "Slim-equation-inserted.lean.gid") serialized
  IO.FS.writeFile (out / "Slim-equation-inserted-export.lean") wanted
  IO.println s!"Actual production equation insertion: ack {ack}ms, checked commit {elapsed}ms, {fresh.length} genuine fresh source anchors; new numeric token live edit, cancel/stale, exact Undo/Redo, Save/Open and direct check passed"
  let done ← play give checked "<esc>"
  let mathPath := (ws.root / "examples/EquationInsertMath.lean").toString
  let mathBytes ← IO.FS.readBinFile mathPath
  let math ← importNumericSource give done mathPath
  let (classify,cEntry) ← focusEquation give math "def classify"
  let draft ← openInsertSite give classify cEntry "| 0 => 7" true
  let (typed,mathReq) ← typeInsert give draft "| 1 => 11"
  let edited ← successfulInsert give classify (← click give typed (.prompt Model.browserRow)) mathReq
  let mathText := (String.fromUTF8? mathBytes).getD ""
  let mathWanted := mathText.replace "| 0 => 7" "| 1 => 11\n  | 0 => 7"
  check (mathWanted != mathText && (← get (LeanData.exportBytes edited.m.doc)) == mathWanted.toUTF8.data.toList)
    "First-case insertion changed source outside the intended new equation"
  let (verified,report) ← reportNumericCheck give edited
  check (report.checked && report.errors == 0) "New mathematical case and old proof did not directly check"
  let good ← play give verified "<esc>"
  let (view,cEntry) ← focusEquation give good "def classify"
  let draft ← openInsertSite give view cEntry "| _ => 99"
  let (typed,_) ← typeInsert give draft "| 0 => 123"
  let rejected ← awaitInsert give (← click give typed (.prompt Model.browserRow))
  let b ← browser rejected
  check (b.problem.any (·.contains "Redundant alternative") && rejected.m.documentRevision == view.m.documentRevision)
    "Unreachable duplicate case was not rejected by actual Lean"
  sameReading view rejected
  snap out "equation-insert-rejected" rejected
  -- The same typed draft is corrigible. Extra actual parser clauses and
  -- comment ownership are refused before the selected command executes.
  let (multi,_) ← typeInsert give rejected "| 2 => 12 | 3 => 13"
  let refused ← awaitInsert give (← click give multi (.prompt Model.browserRow))
  check ((← browser refused).problem.any (·.contains "exactly one equation")) "Multiple parser alternatives escaped single-clause guard"
  sameReading view refused
  let (comment,_) ← typeInsert give refused "| 2 /- commentary -/ => 12"
  let commentRefused ← awaitInsert give (← click give comment (.prompt Model.browserRow))
  check ((← browser commentRefused).problem.any (·.contains "Comments in new equations")) "New comment ownership was guessed"
  sameReading view commentRefused
  let afterReject ← play give commentRefused "<esc>"
  let (comments,commentEntry) ← focusEquation give afterReject "def commented"
  let unavailable ← chooseMenu give comments .insertEquation
  check ((← browser unavailable).view == .equationInsert commentEntry.id .equation &&
    (unavailable.m.browseRows (← browser unavailable)).isEmpty && !(← work.busy))
    "Comment-owned existing gap offered unsafe insertion"
  sameReading comments unavailable
  let restored ← play give (← play give unavailable "<esc>") "<c-z>"
  check (sameDoc restored.m.doc math.m.doc && (← get (LeanData.exportBytes restored.m.doc)) == mathBytes.data.toList &&
    (← IO.FS.readBinFile mathPath) == mathBytes) "Math insertion Undo or rejection changed original graph/source"
  IO.FS.writeFile (out / "Math-equation-inserted.lean.gid") (GidText.writeCompactSelective edited.m.doc)
  IO.FS.writeFile (out / "Math-equation-inserted-export.lean") mathWanted
  IO.println "Actual math first-case insertion: old proof checked; duplicate, extra parser clauses, and comment ambiguity rejected; exact original graph/source Undo passed"

private unsafe def focusTerm (give : Outside.Effects) (w : Boxed.Window) (heading : String) :
    IO (Boxed.Window × SourceLibrary.Entry) := do
  let some entry := outlineEntry? w heading | throw (IO.userError s!"Missing definition {heading}")
  let focused ← focusEntry give w entry
  check (Graph.draftOwner? focused.m .term == some entry.id && focused.m.can .replaceTerm)
    "Expected actual ordinary declaration focus"
  return (focused,entry)

private unsafe def openTermSite (give : Outside.Effects) (focused : Boxed.Window)
    (entry : SourceLibrary.Entry) (target : String) (shortcut : Bool := false) : IO Boxed.Window := do
  let picker ← if shortcut then play give focused "<c-s-h>" else chooseMenu give focused .replaceTerm
  let b ← browser picker
  check (b.view == .equationInsert entry.id .term) "Expected actual term chooser"
  let rows := picker.m.browseRows b
  let some i := rows.findIdx? (fun row => row.name == target) | throw (IO.userError s!"No term target {target}")
  let moved ← play give picker (String.intercalate " " (List.replicate i "<down>"))
  let draft ← click give moved (.prompt (Model.browserRow+i))
  let .equationInsertDraft owner _ revision .term := (← browser draft).view |
    throw (IO.userError "Expected actual replacement draft")
  check (owner == entry.id && revision == focused.m.documentRevision && (← browser draft).query.text == target)
    "Replacement draft did not retain selected real source and revision"
  sameReading focused draft
  return draft

private unsafe def successfulTerm (give : Outside.Effects) (before pending : Boxed.Window)
    (req : LeanEquationEdit.InsertRequest) : IO Boxed.Window := do
  check ((← browser pending).view matches .equationInsertWorking _ _)
    "Term splice not acknowledged as cancellable checking"
  sameReading before pending
  let edited ← awaitInsert give pending
  if let some (.browse b) := edited.m.prompt then throw (IO.userError (b.problem.getD "Term splice left prompt open"))
  get (NativeEquationSwap.verifyReplaced before.m.doc edited.m.doc req)
  check (edited.m.undo.length == before.m.undo.length+1 && edited.m.dirty &&
    edited.m.documentRevision > before.m.documentRevision && edited.m.focus == before.m.focus)
    "Term splice must be one ordinary history step, retaining focus"
  return edited

private unsafe def verifyTermSplices (give : Outside.Effects) (work : NativeEquationSwap.Work)
    (files : Outside.Files) (initial : Boxed.Window) (ws : NativeSourceWorkspace.Workspace)
    (out : System.FilePath) : IO Unit := do
  let path := ws.root / "Progred/Scrub.lean.gid"
  let originalGraph ← IO.FS.readBinFile path
  let originalDoc ← get (← GidText.parse (← IO.FS.readFile path))
  let original : ByteArray := ⟨(← get (LeanData.exportBytes originalDoc)).toArray⟩
  check (!(← (ws.root / "Progred/Scrub.lean").pathExists) &&
    !(← (ws.root / ".lake/build/gid-source/Progred/Scrub.lean").pathExists) &&
    originalGraph == (← IO.FS.readBinFile (ws.root / ".lake/build/gid-direct-input/Progred/Scrub.lean.gid")))
    "Term splice fixture must be the actual sole-authority Scrub graph"
  let chooser ← chooseMenu give initial .sourceWorkspace
  let picker ← if (← browser chooser).view == .sourceWorkspacePath then enterPath give chooser ws.root.toString
    else if chooser.m.sourceFolder == some ws.root.toString then pure chooser
    else do
      let folder ← click give chooser (.prompt Model.browserSourceFolder)
      enterPath give folder ws.root.toString
  let w ← chooseSource give picker "Scrub.lean.gid" "Progred/Scrub.lean.gid"
  check (sameDoc w.m.doc originalDoc && w.m.file == some path.toString &&
    w.m.undo.isEmpty && w.m.can .checkLean)
    "Actual saved Scrub authority was not opened exactly"
  let (view,entry) ← focusTerm give w "def gain"
  let target := "(1 + y.abs / 48).log / Float.log 1.5"
  let draftText := "Float.log (1 + y.abs / 60) / Float.log 2"
  let draft ← openTermSite give view entry target
  let (typed,req) ← typeInsert give draft draftText
  check (req.kind == .term) "Term chooser returned an equation request"
  snap out "term-splice-draft" typed
  let pending ← click give typed (.prompt Model.browserRow)
  sameReading view pending
  let running := (← Outside.given give pending).1.sent
  check (← work.running.get).isSome "Replacement worker did not start"
  let cancelled ← play give running "<esc>"
  let mut stable := cancelled
  let deadline := (← IO.monoMsNow)+65000
  while ← work.busy do
    check ((← IO.monoMsNow)<deadline) "Cancelled term worker was not reaped"
    IO.sleep 10
    stable := (← Outside.given give stable).1.sent
  sameReading view stable
  let (typed,req) ← typeInsert give (← openTermSite give stable entry target true) draftText
  let stale := typed.edited (← give.respond {typed.m with equationInsertAsked := some {req with revision := req.revision+1}})
  sameReading view stale
  check (!(← work.busy) && stale.m.equationInsertAsked.isNone) "Stale term draft started a worker"
  let started ← IO.monoMsNow
  let pending ← click give stale.sent (.prompt Model.browserRow)
  let ack := (← IO.monoMsNow)-started
  let changed ← successfulTerm give view pending req
  let elapsed := (← IO.monoMsNow)-started
  let expected := ((String.fromUTF8? original).getD "").replace target draftText
  check ((← get (LeanData.exportBytes changed.m.doc)) == expected.toUTF8.data.toList &&
    (← IO.FS.readBinFile path) == originalGraph) "Term splice changed unrelated source or original authority"
  let oldPlan ← get (LeanAuthoritative.sourcePlan view.m.doc)
  let newPlan ← get (LeanAuthoritative.sourcePlan changed.m.doc)
  let retired := oldPlan.anchors.filter (!newPlan.anchors.contains ·)
  let fresh := newPlan.anchors.filter (!oldPlan.anchors.contains ·)
  check (oldPlan.activeEntries == newPlan.activeEntries && !fresh.isEmpty && !retired.isEmpty &&
    newPlan.anchors.filter (!fresh.contains ·) == oldPlan.anchors.filter (!retired.contains ·) &&
    retired.all (fun id => !changed.m.doc.cells.contains id)) "Term splice did not precisely retire and allocate source anchors"
  snap out "term-splice-production" changed
  let (numeric,anchor,_) ← editNumericSource give changed "def gain" "60" "61"
  check (fresh.contains anchor) "Newly authored number was not backed by a fresh term anchor"
  let (numericChecked,nReport) ← reportNumericCheck give numeric
  check (nReport.checked && nReport.errors == 0) "New term numeric edit did not directly check"
  let numericUndo ← play give (← play give numericChecked "<esc>") "<c-z>"
  check (sameDoc numericUndo.m.doc changed.m.doc) "New numeric Undo lost replacement identities"
  let undone ← play give numericUndo "<c-z>"
  check (sameDoc undone.m.doc view.m.doc && fresh.all (fun id => !undone.m.doc.cells.contains id))
    "Term splice Undo lost retired identities or retained new ones"
  let redone ← play give undone "<c-s-z>"
  check (sameDoc redone.m.doc changed.m.doc) "Term splice Redo regenerated identities"
  let saved ← enterPath give (← chooseMenu give redone .saveAs) "Scrub-term-replaced.lean.gid"
  let .ok serialized ← files.read "Scrub-term-replaced.lean.gid" | throw (IO.userError "Term graph Save missing")
  let reopened ← enterPath give (← chooseMenu give saved .open_) "Scrub-term-replaced.lean.gid"
  check (sameDoc reopened.m.doc changed.m.doc && reopened.m.undo.isEmpty) "Term graph Open lost identities"
  let (checked,report) ← reportNumericCheck give reopened
  check (report.checked && report.errors == 0) "Saved term graph failed independent direct check"
  IO.FS.writeBinFile (out / "Scrub-term-original.lean.gid") originalGraph
  IO.FS.writeFile (out / "Scrub-term-replaced.lean.gid") serialized
  IO.FS.writeFile (out / "Scrub-term-replaced-export.lean") expected
  IO.FS.writeFile (out / "Scrub-term-request.txt") s!"{req.owner.hex} {req.target.hex} {req.revision}
"
  IO.FS.writeFile (out / "Scrub-term-draft.txt") draftText
  IO.println s!"Actual native Scrub.gain let replacement: ack {ack}ms, commit {elapsed}ms; {retired.length} retired/{fresh.length} fresh anchors, exact unaffected source, cancellation/stale, one-step Undo/Redo, Save/Open checked"
  let mathPath := (ws.root / "examples/TermSpliceMath.lean").toString
  let mathSource ← IO.FS.readFile mathPath
  let math ← importNumericSource give (← play give checked "<esc>") mathPath
  let (view,entry) ← focusTerm give math "def total"
  let draft ← openTermSite give view entry "n + 1"
  let (typed,req) ← typeInsert give draft "Nat.succ n"
  let edited ← successfulTerm give view (← click give typed (.prompt Model.browserRow)) req
  let mathWanted := mathSource.replace "let x := n + 1" "let x := Nat.succ n"
  check ((← get (LeanData.exportBytes edited.m.doc)) == mathWanted.toUTF8.data.toList) "Math replacement changed unrelated bytes"
  let (checked,report) ← reportNumericCheck give edited
  check (report.checked && report.errors == 0) "Original mathematical theorem does not check after equivalent term splice"
  let ready ← play give checked "<esc>"
  let (view,entry) ← focusTerm give ready "def total"
  let draft ← openTermSite give view entry "Nat.succ n"
  let (typed,_) ← typeInsert give draft "unknownLocal"
  let rejected ← awaitInsert give (← click give typed (.prompt Model.browserRow))
  check ((← browser rejected).problem.isSome) "Ill-scoped term accepted"
  sameReading view rejected
  snap out "term-splice-rejected" rejected
  let (typed,_) ← typeInsert give rejected "n +"
  let rejected ← awaitInsert give (← click give typed (.prompt Model.browserRow))
  check ((← browser rejected).problem.isSome) "Incomplete lexical/parser term accepted"
  sameReading view rejected
  let (typed,_) ← typeInsert give rejected "n; n + 1"
  let rejected ← awaitInsert give (← click give typed (.prompt Model.browserRow))
  check ((← browser rejected).problem.isSome) "Draft escaped chosen term context"
  sameReading view rejected
  let (typed,_) ← typeInsert give rejected "n /- trivia -/ + 1"
  let rejected ← awaitInsert give (← click give typed (.prompt Model.browserRow))
  check ((← browser rejected).problem.any (·.contains "Comments in replacement")) "Comment ownership was guessed"
  sameReading view rejected
  let (typed,_) ← typeInsert give rejected "n + 2"
  let rejected ← awaitInsert give (← click give typed (.prompt Model.browserRow))
  check ((← browser rejected).problem.isSome) "Replacement breaking original theorem committed"
  sameReading view rejected
  let back ← play give rejected "<esc>"
  let (base,baseEntry) ← focusTerm give back "def base"
  let draft ← openTermSite give base baseEntry "6"
  let (typed,baseReq) ← typeInsert give draft "3 + 3"
  let baseEdited ← successfulTerm give base (← click give typed (.prompt Model.browserRow)) baseReq
  check ((← get (LeanData.exportBytes baseEdited.m.doc)) == (mathWanted.replace "def base : Nat := 6" "def base : Nat := 3 + 3").toUTF8.data.toList)
    "Simple definition splice changed unrelated source"
  let baseUndo ← play give baseEdited "<c-z>"
  check (sameDoc baseUndo.m.doc edited.m.doc) "Simple definition Undo lost previous let replacement"
  let (comments,commentEntry) ← focusTerm give baseUndo "def noCommentGuess"
  let picker ← chooseMenu give comments .replaceTerm
  check ((← browser picker).view == .equationInsert commentEntry.id .term &&
    (picker.m.browseRows (← browser picker)).isEmpty) "Comment-owned value offered unsafe replacement"
  sameReading comments picker
  let restored ← play give (← play give picker "<esc>") "<c-z>"
  check (sameDoc restored.m.doc math.m.doc && (← IO.FS.readFile mathPath) == mathSource) "Rejected math replacement or Undo changed original graph/source"
  IO.FS.writeFile (out / "Math-term-replaced.lean.gid") (GidText.writeCompactSelective edited.m.doc)
  IO.FS.writeFile (out / "Math-term-replaced-export.lean") mathWanted
  IO.println "Actual math let replacement: equivalent changed Syntax retains original proof; ill-scoped, escaped context, comment and theorem-breaking drafts rejected atomically"

private def checkSelectiveSave (doc : Document) (serialized : String) : IO Unit := do
  let written ← get (GidText.read serialized)
  check (!written.binders.isEmpty && written.binders.length ≤ 12 &&
    serialized == GidText.writeCompactSelective doc)
    "Actual authoritative Save did not use bounded deterministic aliases"

-- This physical end-to-end test composes many independent native actions.
set_option maxRecDepth 4096 in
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
  let swapWork ← NativeEquationSwap.Work.new
  let give := NativeEquationSwap.withSwap swapWork give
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
  checkSelectiveSave saved.m.doc serialized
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
  verifyEquationMath give directStart ws out
  verifyNumericColors give files directStart ws out
  verifyOrbitAuthority give files directStart ws out
  verifyNumericMath give files directStart ws out
  verifyTacticProduction give opened out
  verifyTacticMath give directStart ws out
  verifyEquationSwaps give swapWork files directStart ws out
  verifyEquationInserts give swapWork files directStart ws out
  verifyTermSplices give swapWork files directStart ws out
  IO.FS.writeFile (out / "verified.txt") "true\n"
  IO.println s!"Native workspace: {ws.modules.length} modules discovered; {entries.length} actual ordered declarations, exact {source.length} source bytes, local focus/reference/Back, duplicate focus, discard/cancel, module switch, direct source authority/edit/check, exact failed-source fallback, mixed catalog, no re-execution, generic outline and Save/Open passed"

/-- Focused native verification of actual parser equation and proof cases.
Use the same full editor host; this is a test entry point, not a product
launch mode or projection flag. -/
unsafe def equationsOnly (root outPath : String) : IO Unit := do
  let out := System.FilePath.mk outPath
  IO.FS.createDirAll out
  let ws ← NativeSourceWorkspace.discover root
  let rt ← Run.Runtime.load
  let files ← Outside.Files.inMemory
  let host := NativeCheck.withCheck (Outside.edits rt (← IO.mkRef {}) (← IO.mkRef []) (← IO.mkRef {}) files .none
    (← Outside.Clipboard.inMemory))
  let work ← NativeSourceWorkspace.SourceWork.new
  let give := NativeSourceWorkspace.withWorkspace (← IO.mkRef none) work host
  let m := NativeSourceWorkspace.available {} ws.root.toString
  let w : Boxed.Window := {m := m.taken,d := ⟨1,1⟩,width := .ofDevice 1200,height := .ofDevice 900}
  let initial := (← Outside.given give w).1.sent
  let chooser ← chooseMenu give initial .sourceWorkspace
  let picker ← if (← browser chooser).view == .sourceWorkspacePath then enterPath give chooser ws.root.toString else pure chooser
  let tool ← chooseSource give picker "Toolpaths.lean.gid" "Progred/Toolpaths.lean.gid"
  verifyEquationSource give tool out
  verifyEquationMath give tool ws out
  IO.FS.writeFile (out / "equations-verified.txt") "true\n"

unsafe def numericOnly (root outPath : String) : IO Unit := do
  let out := System.FilePath.mk outPath
  IO.FS.createDirAll out
  let ws ← NativeSourceWorkspace.discover root
  let rt ← Run.Runtime.load
  let files ← Outside.Files.inMemory
  let host := NativeCheck.withCheck (Outside.edits rt (← IO.mkRef {}) (← IO.mkRef []) (← IO.mkRef {}) files .none
    (← Outside.Clipboard.inMemory))
  let give := NativeSourceWorkspace.withWorkspace (← IO.mkRef none) (← NativeSourceWorkspace.SourceWork.new) host
  let m := NativeSourceWorkspace.available {} ws.root.toString
  let w : Boxed.Window := {m := m.taken,d := ⟨1,1⟩,width := .ofDevice 1200,height := .ofDevice 900}
  let initial := (← Outside.given give w).1.sent
  verifyNumericColors give files initial ws out
  verifyNumericMath give files initial ws out
  IO.FS.writeFile (out / "numeric-verified.txt") "true\n"

/-- The native executable calls the real compiled parser-reader function.
An independent ordinary Lean consumer makes the same observation after a
GID-only source edit; no editor preview is substituted for behavior. -/
def leanImportLinkedProbe (expected : Nat) : IO Unit := do
  let text := String.ofList (List.replicate 100 'x')
  let stx := Lean.Syntax.atom (.synthetic ⟨0⟩ ⟨text.utf8ByteSize⟩ true) text
  let r := LeanImport.fromSyntax text.toUTF8 .missing #[stx] [] [] false
  let heading := r.blocks.head?.map (·.heading) |>.getD ""
  check (heading.length == expected && heading == (text.take expected).toString &&
    r.blocks.flatMap (·.piece.bytes) == text.toUTF8.data.toList)
    s!"Actual native LeanImport fallback has length {heading.length}, expected {expected}"
  IO.println s!"Actual native linked LeanImport fallback: {heading.length} characters, source bytes unchanged."

unsafe def leanImportOnly (root outPath : String) : IO Unit := do
  let out := System.FilePath.mk outPath
  IO.FS.createDirAll out
  let ws ← NativeSourceWorkspace.discover root
  let rt ← Run.Runtime.load
  let files ← Outside.Files.inMemory
  let host := NativeCheck.withCheck (Outside.edits rt (← IO.mkRef {}) (← IO.mkRef []) (← IO.mkRef {}) files .none
    (← Outside.Clipboard.inMemory))
  let give := NativeSourceWorkspace.withWorkspace (← IO.mkRef none) (← NativeSourceWorkspace.SourceWork.new) host
  let m := NativeSourceWorkspace.available {} ws.root.toString
  let w : Boxed.Window := {m := m.taken,d := ⟨1,1⟩,width := .ofDevice 1200,height := .ofDevice 900}
  let initial := (← Outside.given give w).1.sent
  verifyLeanImportAuthority give files initial ws out
  IO.FS.writeFile (out / "leanimport-verified.txt") "true\n"

unsafe def proofOnly (root outPath : String) : IO Unit := do
  let out := System.FilePath.mk outPath
  IO.FS.createDirAll out
  let ws ← NativeSourceWorkspace.discover root
  let rt ← Run.Runtime.load
  let files ← Outside.Files.inMemory
  let host := NativeCheck.withCheck (Outside.edits rt (← IO.mkRef {}) (← IO.mkRef []) (← IO.mkRef {}) files .none
    (← Outside.Clipboard.inMemory))
  let give := NativeSourceWorkspace.withWorkspace (← IO.mkRef none) (← NativeSourceWorkspace.SourceWork.new) host
  let m := NativeSourceWorkspace.available {} ws.root.toString
  let w : Boxed.Window := {m := m.taken,d := ⟨1,1⟩,width := .ofDevice 1200,height := .ofDevice 900}
  let initial := (← Outside.given give w).1.sent
  verifySavedTactical ws
  verifyTacticMath give initial ws out
  let production ← importNumericSource give initial (ws.root / "Progred/ProjectionFields.lean").toString
  verifyTacticProduction give production out
  measureOffscreenSelection give files initial ws
  IO.FS.writeFile (out / "proof-verified.txt") "true\n"

unsafe def swapOnly (root outPath : String) : IO Unit := do
  let out := System.FilePath.mk outPath
  IO.FS.createDirAll out
  let ws ← NativeSourceWorkspace.discover root
  let rt ← Run.Runtime.load
  let files ← Outside.Files.inMemory
  let host := NativeCheck.withCheck (Outside.edits rt (← IO.mkRef {}) (← IO.mkRef []) (← IO.mkRef {}) files .none
    (← Outside.Clipboard.inMemory))
  let swapWork ← NativeEquationSwap.Work.new
  let host := NativeEquationSwap.withSwap swapWork host
  let give := NativeSourceWorkspace.withWorkspace (← IO.mkRef none) (← NativeSourceWorkspace.SourceWork.new) host
  let m := NativeSourceWorkspace.available {} ws.root.toString
  let w : Boxed.Window := {m := m.taken,d := ⟨1,1⟩,width := .ofDevice 1200,height := .ofDevice 900}
  let initial := (← Outside.given give w).1.sent
  verifyEquationSwaps give swapWork files initial ws out
  IO.FS.writeFile (out / "equation-swap-verified.txt") "true\n"

private def sameExportState (a b : Model) : Bool :=
  sameDoc a.doc b.doc && a.file == b.file && a.stepsFromSave == b.stepsFromSave &&
  a.undo.length == b.undo.length && a.redo.length == b.redo.length &&
  a.documentRevision == b.documentRevision && a.focus == b.focus &&
  a.selection == b.selection && a.typingRun == b.typingRun

private unsafe def exportReject (give : Outside.Effects) (w : Boxed.Window) (path : String) (reason : String) : IO Boxed.Window := do
  let choosing ← chooseMenu give w .exportLean
  let rejected ← enterPath give choosing path
  let some (.path (.export_ .leanSource _) _ (some problem)) := rejected.m.prompt |
    throw (IO.userError "Expected actual export failure card")
  check (problem.contains reason && sameExportState w.m rejected.m && rejected.m.exportAsked.isNone)
    s!"Export failure differs from promised read-only behavior: {problem}"
  return rejected

/-- Actual native File menu, fallback path field and real disk publisher.
No separate CLI participates. All test destinations are private evidence
paths; original repository source files are never written. -/
unsafe def exportOnly (root outPath : String) : IO Unit := do
  let out := System.FilePath.mk outPath
  IO.FS.createDirAll out
  let ws ← NativeSourceWorkspace.discover root
  let rt ← Run.Runtime.load
  let files := Outside.Files.onDisk
  let clipboard ← Outside.Clipboard.inMemory
  let host := NativeCheck.withCheck (Outside.edits rt (← IO.mkRef {}) (← IO.mkRef []) (← IO.mkRef {})
    files .none clipboard NativeExport.payload)
  let give := NativeSourceWorkspace.withWorkspace (← IO.mkRef none) (← NativeSourceWorkspace.SourceWork.new) host
  let m := NativeSourceWorkspace.available {nativeExport := true} ws.root.toString
  let start : Boxed.Window := {m := m.taken,d := ⟨1,1⟩,width := .ofDevice 1200,height := .ofDevice 900}
  let initial := (← Outside.given give start).1.sent
  check (!initial.m.can .exportLean && !({nativeExport := true} : Model).can .exportLean)
    "Ordinary graph incorrectly eligible for Lean source export"
  let actual := ws.root / "Progred/Slim.lean"
  let original ← IO.FS.readBinFile actual
  let imported ← importNumericSource give initial actual.toString
  check (imported.m.can .exportLean && imported.m.file.isNone) "Authoritative imported GID lacks native export"
  let (edited,_,_) ← editNumericSource give imported "def pipeline" "1" "2"
  let view ← play give edited "<c-[>"
  let destination := out / "Slim-native-export.lean"
  let wanted := ((String.fromUTF8? original).getD "").replace "⟨\"|>\", 1, .left⟩" "⟨\"|>\", 2, .left⟩"
  check (wanted.toUTF8 != original && view.m.dirty) "Native export fixture not actually edited"
  let picker ← chooseMenu give view .exportLean
  let some (.path (.export_ .leanSource revision) typed _) := picker.m.prompt |
    throw (IO.userError "File menu did not offer ordinary source export path")
  check (revision == view.m.documentRevision && typed.text.endsWith ".export.lean")
    "Export destination/revision not distinct from GID Save"
  snap out "lean-export-path" picker
  let cancelled ← click give picker (.prompt Prompt.cancelTag)
  check (sameExportState view.m cancelled.m && cancelled.m.prompt.isNone && !(← destination.pathExists))
    "Cancel exported or changed active graph"
  let started ← IO.monoMsNow
  let exported ← enterPath give (← play give cancelled "<c-s-x>") destination.toString
  let elapsed := (← IO.monoMsNow)-started
  check (exported.m.prompt.isNone && sameExportState view.m exported.m &&
    (← IO.FS.readBinFile destination) == wanted.toUTF8 && (← IO.FS.readBinFile actual) == original)
    "Actual native source export did not write exact dirty graph bytes"
  snap out "lean-export-complete" exported
  let rejected ← exportReject give exported destination.toString "already exists"
  check ((← IO.FS.readBinFile destination) == wanted.toUTF8) "Export clobbered existing destination"
  snap out "lean-export-refused" rejected
  let ready ← play give rejected "<esc>"
  let wrong := out / "bad.gid"
  let rejected ← exportReject give ready wrong.toString "ending in .lean"
  check (!(← wrong.pathExists)) "Wrong extension created a file"
  let ready ← play give rejected "<esc>"
  let rejected ← exportReject give ready actual.toString "new export file"
  check ((← IO.FS.readBinFile actual) == original) "Export changed original imported source"
  let ready ← play give rejected "<esc>"
  -- Existing platform dialog answer transition, captured exact revision.
  let simulated := { ready.m with prompt := some (.file (.export_ .leanSource ready.m.documentRevision) "" true) }
  let fromDialog := Protocol.dialog simulated (.fileChosen (out / "Slim-dialog-export.lean").toString)
  let (dialogDone,_) ← Outside.syncPass files .none clipboard fromDialog NativeExport.payload
  check (sameExportState ready.m dialogDone && dialogDone.prompt.isNone &&
    (← IO.FS.readBinFile (out / "Slim-dialog-export.lean")) == wanted.toUTF8) "Native dialog reply did not publish exact separate export"
  let stale := out / "stale-export.lean"
  let (rejected,_) ← Outside.syncPass files .none clipboard
    {ready.m with exportAsked := some ⟨.leanSource,ready.m.documentRevision+1,stale.toString⟩} NativeExport.payload
  check (sameExportState ready.m rejected && rejected.prompt.isSome && !(← stale.pathExists)) "Stale export wrote or changed document"
  -- Corrupt a real authoritative command seal while retaining source bytes.
  let ids ← get (LeanAuthoritative.rootEntries ready.m.doc)
  let some owner := ids[1]? | throw (IO.userError "Missing real command")
  let some record := ready.m.doc.definition? owner | throw (IO.userError "Missing real command record")
  let (slot,_) ← get (LeanAuthoritative.astSlot record)
  let some damaged := record.set (slot.take 3 ++ [.key LeanAuthoritative.astSealKey]) (LeanSyntax.natVal 0) |
    throw (IO.userError "Could not corrupt AST seal")
  let invalid := ready.m.enact [.write ⟨.cell owner,[]⟩ (some damaged)] false
  let invalidPath := out / "invalid-ast.lean"
  let (bad,_) ← Outside.syncPass files .none clipboard
    {invalid with exportAsked := some ⟨.leanSource,invalid.documentRevision,invalidPath.toString⟩} NativeExport.payload
  check (sameExportState invalid bad && bad.prompt.isSome && !(← invalidPath.pathExists)) "Malformed compiler graph exported"
  let graphPath := out / "Slim-native-export.lean.gid"
  let saved ← enterPath give (← chooseMenu give ready .saveAs) graphPath.toString
  check (saved.m.file == some graphPath.toString && !saved.m.dirty && sameDoc saved.m.doc ready.m.doc) "Save remains distinct authoritative GID action"
  let savedExport ← enterPath give (← chooseMenu give saved .exportLean) (out / "Slim-saved-export.lean").toString
  check (sameExportState saved.m savedExport.m && (← IO.FS.readBinFile (out / "Slim-saved-export.lean")) == wanted.toUTF8)
    "Export from saved GID changed active filename or state"
  IO.println s!"Actual native Slim export: {wanted.utf8ByteSize} exact unsaved source bytes, {elapsed}ms path+publish, cancel/retry/stale/AST/path/existing/source refusal, saved GID separate"
  let mathPath := ws.root / "examples/NumericMath.lean"
  let mathOriginal ← IO.FS.readFile mathPath
  let math ← importNumericSource give savedExport mathPath.toString
  let (edited,_,_) ← editNumericSource give math "def hexAnswer" "0x2A" "0b101010"
  let shown ← play give edited "<c-[>"
  let mathOut := out / "NumericMath-native-export.lean"
  let exported ← enterPath give (← chooseMenu give shown .exportLean) mathOut.toString
  let expected := mathOriginal.replace "0x2A" "0b101010"
  check (sameExportState shown.m exported.m && (← IO.FS.readFile mathOut) == expected)
    "Actual mathematics ordinary export changed graph or source bytes"
  let (bad,_,_) ← editNumericSource give exported "def adjacent" "0xA" "10"
  check ((LeanAuthoritative.decodeEditor bad.m.doc).isOk) "Expected a true lexical-boundary negative control"
  let badPath := out / "invalid-lexical.lean"
  let rejected ← exportReject give bad badPath.toString "lexical boundary"
  check (!(← badPath.pathExists) && sameExportState bad.m rejected.m &&
    (← IO.FS.readFile mathPath) == mathOriginal) "Invalid lexical extent was exported"
  let undone ← play give (← play give rejected "<esc>") "<c-z>"
  check (sameDoc undone.m.doc exported.m.doc) "Export failure altered normal Undo history"
  IO.FS.writeFile (out / "lean-export-verified.txt") "true
"
  IO.println "Actual native math export retains exact Unicode/lexeme bytes and original proof; contextual numeral merge rejected locally, normal Undo exact"

/-- Actual native exclusive publisher negative controls. Existing regular,
hard-link, symbolic-link and dangling-link names (and directories) must
not be touched. Two concurrent exports of one fresh name allow exactly
one fully written payload. -/
unsafe def exportStorage (path : String) (existing : List String) : IO Unit := do
  let fs := Outside.Files.onDisk
  for p in existing do
    check (!(← fs.create p "must not overwrite").isOk) s!"Export clobbered {p}"
  let a := String.ofList (List.replicate 20000 'a') ++ "\x00é"
  let b := String.ofList (List.replicate 30000 'b') ++ "π"
  let first ← IO.asTask (fs.create path a)
  let second ← IO.asTask (fs.create path b)
  let p ← IO.ofExcept first.get
  let q ← IO.ofExcept second.get
  check (p.isOk != q.isOk) "Concurrent fresh exports did not have exactly one winner"
  let bytes ← IO.FS.readBinFile path
  check (bytes == (if p.isOk then a else b).toUTF8) "Fresh export visible bytes were partial or mixed"
  IO.println "Exclusive publication: regular, hardlink, symlink, dangling symlink and directory rejected; concurrent fresh output exact, one winner"

unsafe def insertOnly (root outPath : String) (terms : Bool := false) : IO Unit := do
  let out := System.FilePath.mk outPath
  IO.FS.createDirAll out
  let ws ← NativeSourceWorkspace.discover root
  let rt ← Run.Runtime.load
  let files ← Outside.Files.inMemory
  let host := NativeCheck.withCheck (Outside.edits rt (← IO.mkRef {}) (← IO.mkRef []) (← IO.mkRef {}) files .none
    (← Outside.Clipboard.inMemory))
  let work ← NativeEquationSwap.Work.new
  let host := NativeEquationSwap.withSwap work host
  let give := NativeSourceWorkspace.withWorkspace (← IO.mkRef none) (← NativeSourceWorkspace.SourceWork.new) host
  let m := NativeSourceWorkspace.available {} ws.root.toString
  let w : Boxed.Window := {m := m.taken,d := ⟨1,1⟩,width := .ofDevice 1200,height := .ofDevice 900}
  let initial := (← Outside.given give w).1.sent
  if terms then verifyTermSplices give work files initial ws out
  else verifyEquationInserts give work files initial ws out
  IO.FS.writeFile (out / "equation-insert-verified.txt") "true\n"

/-- Dogfood two actual implementation authorities through the existing native
workspace and checked editor, rather than synthesizing their saved graphs. -/
private unsafe def verifyAuthoringAuthority (give : Outside.Effects) (files : Outside.Files)
    (start : Boxed.Window) (ws : NativeSourceWorkspace.Workspace) (out : System.FilePath)
    (moduleName : String) (projection : Bool) : IO Unit := do
  let filename := moduleName ++ ".lean.gid"
  let path := ws.root / ("Progred/" ++ filename)
  let original ← IO.FS.readFile path
  let originalDoc ← get (← GidText.parse original)
  let originalModule ← get (LeanAuthoritative.decodeEditor originalDoc)
  check (!(← (ws.root / ("Progred/" ++ moduleName ++ ".lean")).pathExists))
    "Expected sole actual implementation authority, not a text twin"
  let chooser ← chooseMenu give start .sourceWorkspace
  let picker ← if (← browser chooser).view == .sourceWorkspacePath then enterPath give chooser ws.root.toString
    else if chooser.m.sourceFolder == some ws.root.toString then pure chooser
    else do
      let folder ← click give chooser (.prompt Model.browserSourceFolder)
      enterPath give folder ws.root.toString
  let t ← IO.monoMsNow
  let opened ← chooseSource give picker filename ("Progred/" ++ filename)
  check (sameDoc opened.m.doc originalDoc && opened.m.file == some path.toString &&
    opened.m.undo.isEmpty && opened.m.can .checkLean) "Actual saved authoring authority failed exact Open"
  IO.println s!"Actual saved {moduleName} Open and scene: {(← IO.monoMsNow)-t}ms"
  let (edited,expected) ← if projection then do
    let (view,entry) ← focusTerm give opened "def caption"
    snap out "ProjectionStarter-before" view
    let old := r#"call faint [(faintContent, .text (name.replace "\n" " " |>.replace "\r" " " |>.append ": "))]"#
    let new := old.replace ": " " — "
    -- Retain the existing whole RHS edit and prove exact Undo before
    -- attempting the same semantic change at the smaller literal site.
    let draft ← openTermSite give view entry old
    let (typed,req) ← typeInsert give draft new
    let broad ← successfulTerm give view (← click give typed (.prompt Model.browserRow)) req
    let expected := originalModule.decoded.source.replace old new
    check ((← get (LeanData.exportBytes broad.m.doc)) == expected.toUTF8.data.toList)
      "Existing whole RHS replacement changed unrelated source"
    let beforePlan ← get (LeanAuthoritative.sourcePlan view.m.doc)
    let broadPlan ← get (LeanAuthoritative.sourcePlan broad.m.doc)
    let broadRetired := beforePlan.anchors.filter (!broadPlan.anchors.contains ·)
    let broadFresh := broadPlan.anchors.filter (!beforePlan.anchors.contains ·)
    check (beforePlan.activeEntries == broadPlan.activeEntries && !broadFresh.isEmpty && !broadRetired.isEmpty &&
      broadPlan.anchors.filter (!broadFresh.contains ·) == beforePlan.anchors.filter (!broadRetired.contains ·))
      "Existing whole RHS edit changed unrelated anchors"
    let (checked,report) ← reportNumericCheck give broad
    check (report.checked && report.errors == 0) "Existing whole RHS edit failed direct check"
    let view ← play give (← play give checked "<esc>") "<c-z>"
    check (sameDoc view.m.doc originalDoc) "Whole RHS Undo failed to restore original authority"
    let oldLiteral := r#"": ""#
    let newLiteral := r#"" — ""#
    let some record := view.m.doc.definition? entry.id | throw (IO.userError "Actual caption declaration missing")
    let [site] := (LeanEquationEdit.termSites record).filter (fun s => s.literal && s.text == oldLiteral) |
      throw (IO.userError "Expected exactly one ordinary nested caption literal")
    let some value := record.at? site.path | throw (IO.userError "Missing actual literal occurrence")
    let owned := (← get (LeanAuthoritative.collectChunks value)).map (·.anchor)
    check (!owned.isEmpty && owned.head? == some site.target && owned.length < broadRetired.length)
      "New literal site did not narrow the real source ownership"
    -- A duplicate active target in an otherwise ordinary source-looking
    -- record must not become a selectable extra site. This is an in-memory
    -- selector-negative only; never save or compile this forged record.
    let some rival := (LeanEquationEdit.termSites record).find? (fun s => s.literal && s.target != site.target) |
      throw (IO.userError "Expected another actual nested caption string")
    let some ambiguous := LeanEquationEdit.replaceTerm record rival value |
      throw (IO.userError "Could not exercise ambiguous literal selector")
    check (!((LeanEquationEdit.termSites ambiguous).any (fun s => s.literal && s.target == site.target)))
      "Ambiguous graph string anchor incorrectly appeared as a target"
    let mut draft ← openTermSite give view entry oldLiteral
    for invalid in [r##"r#"x"#"##, r#"s!"{1}""#, r#"`("x")"#,
        r#""x" ++ "y""#, r#""x" /- extra -/"#, r#""\q""#, r#""unterminated"#] do
      let (typed,_) ← typeInsert give draft invalid
      draft ← awaitInsert give (← click give typed (.prompt Model.browserRow))
      check ((← browser draft).problem.isSome) "Unsupported/invalid nested string replacement committed"
      sameReading view draft
    let (typed,req) ← typeInsert give draft newLiteral
    check (req.target == site.target && req.owner == entry.id && req.kind == .term) "Literal draft lost exact occurrence"
    let stale := typed.edited (← give.respond {typed.m with equationInsertAsked := some {req with revision := req.revision+1}})
    sameReading view stale
    check stale.m.equationInsertAsked.isNone "Stale literal draft was accepted"
    let changed ← successfulTerm give view (← click give stale.sent (.prompt Model.browserRow)) req
    let afterPlan ← get (LeanAuthoritative.sourcePlan changed.m.doc)
    let retired := beforePlan.anchors.filter (!afterPlan.anchors.contains ·)
    let fresh := afterPlan.anchors.filter (!beforePlan.anchors.contains ·)
    let some changedRecord := changed.m.doc.definition? entry.id | throw (IO.userError "Changed caption declaration missing")
    let some newValue := changedRecord.at? site.path | throw (IO.userError "Replacement literal lost original positioned graph slot")
    let freshOwned := (← get (LeanAuthoritative.collectChunks newValue)).map (·.anchor)
    check (beforePlan.activeEntries == afterPlan.activeEntries && retired == owned &&
      fresh == freshOwned && !fresh.isEmpty && retired.length < broadRetired.length &&
      afterPlan.anchors.filter (!fresh.contains ·) == beforePlan.anchors.filter (!retired.contains ·))
      "Nested literal edit did not preserve exact unrelated source positions/identities"
    -- successfulTerm also independently checks all unchanged cells, root
    -- list positions, the graph value outside site.path and one history step.
    IO.println s!"Actual nested literal: {retired.length} retired/{fresh.length} fresh anchors versus whole RHS {broadRetired.length}/{broadFresh.length}"
    pure (changed, expected)
  else do
    let some entry := outlineEntry? opened "def fields?" | throw (IO.userError "Missing actual record kind eligibility")
    snap out "KindAuthoring-before" (← focusEntry give opened entry)
    let (changed,_,_) ← editNumericSource give opened "def fields?" "0" "1"
    pure (changed, originalModule.decoded.source.replace "fields.size != 0" "fields.size != 1")
  check (expected != originalModule.decoded.source &&
    (← get (LeanData.exportBytes edited.m.doc)) == expected.toUTF8.data.toList)
    "Implementation edit changed unrelated source bytes"
  let back ← if projection then pure edited else play give edited "<c-[>"
  snap out (moduleName ++ "-edited") back
  let (checked,report) ← reportNumericCheck give back
  check (report.checked && report.errors == 0) "Edited actual implementation failed direct compiler check"
  let undone ← play give (← play give checked "<esc>") "<c-z>"
  check (sameDoc undone.m.doc originalDoc) "Implementation Undo lost original graph identities"
  let redone ← play give undone "<c-s-z>"
  check (sameDoc redone.m.doc edited.m.doc) "Implementation Redo lost edited graph identities"
  let savedName := moduleName ++ "-edited.lean.gid"
  let saved ← enterPath give (← chooseMenu give redone .saveAs) savedName
  let .ok serialized ← files.read savedName | throw (IO.userError "Implementation Save As missing")
  let reopened ← enterPath give (← chooseMenu give saved .open_) savedName
  check (sameDoc reopened.m.doc edited.m.doc && reopened.m.undo.isEmpty &&
    sameDoc (← get (← GidText.parse serialized)) edited.m.doc &&
    (← IO.FS.readFile path) == original) "Implementation Save/Open changed graph or original file"
  let (_,report) ← reportNumericCheck give reopened
  check (report.checked && report.errors == 0) "Reopened graph does not directly check"
  IO.FS.writeFile (out / savedName) serialized
  IO.FS.writeFile (out / (moduleName ++ "-edited-export.lean")) expected
  IO.println s!"Actual graph-backed {moduleName} edit, direct check, Undo/Redo, Save/Open verified"

unsafe def authoringAuthoritiesOnly (root outPath : String) : IO Unit := do
  let out := System.FilePath.mk outPath
  IO.FS.createDirAll out
  let ws ← NativeSourceWorkspace.discover root
  let rt ← Run.Runtime.load
  let files ← Outside.Files.inMemory
  let host := NativeCheck.withCheck (Outside.edits rt (← IO.mkRef {}) (← IO.mkRef []) (← IO.mkRef {}) files .none
    (← Outside.Clipboard.inMemory))
  let host := NativeEquationSwap.withSwap (← NativeEquationSwap.Work.new) host
  let give := NativeSourceWorkspace.withWorkspace (← IO.mkRef none) (← NativeSourceWorkspace.SourceWork.new) host
  let m := NativeSourceWorkspace.available {} ws.root.toString
  let w : Boxed.Window := {m := m.taken,d := ⟨1,1⟩,width := .ofDevice 1200,height := .ofDevice 900}
  let initial := (← Outside.given give w).1.sent
  verifyAuthoringAuthority give files initial ws out "KindAuthoring" false
  verifyAuthoringAuthority give files initial ws out "ProjectionStarter" true
  IO.FS.writeFile (out / "authoring-verified.txt") "true\n"

/-- The real linked product implementations, not a duplicated probe
definition. The deliberately disposable edit rejects one-field records
and changes only the actual starter caption; neither change ships. -/
def authoringLinkedProbe (singleField : Bool) (caption : String) : IO Unit := do
  let single := Value.record ((.nil : Fields Any).set Kinds.name trivial (.text "sample"))
  check ((KindAuthoring.fields? single).isSome == singleField &&
    (ProjectionStarter.caption "gear").field? Builtin.Layout.faintContent == some (.text caption))
    "Compiled authoring behavior does not agree with graph authority"
  IO.println s!"Actual linked authoring behavior: one field eligible {singleField}; caption {caption}"

private def rowAt (w : Boxed.Window) (text : String) : Option Point := do
  let bits := w.presented.placed.flatMap fun (base,piece) =>
    (bitsOf piece.fitted.placed).map (fun (p,s) => (base+p,s))
  let ys := (bits.map (·.1.y.count)).eraseDups
  let y ← ys.find? fun y =>
    let row := (bits.filter (·.1.y.count == y)).mergeSort (fun a b => a.1.x.count ≤ b.1.x.count)
    (String.join (row.map Prod.snd)).contains text
  let first ← ((bits.filter (fun (p,s) => p.y.count == y && !s.trimAscii.isEmpty)).mergeSort
    (fun a b => a.1.x.count ≤ b.1.x.count)).head?
  return first.1

private def requireRow (w : Boxed.Window) (text : String) : IO Point := do
  let some row := rowAt w text | throw (IO.userError s!"Missing actual semantic row {text}: {reprStr (sourceRows w)}")
  return row

private unsafe def savedSequence (give : Outside.Effects) (start : Boxed.Window)
    (file : System.FilePath) : IO Boxed.Window := do
  let w ← enterPath give (← chooseMenu give start .open_) file.toString
  check (w.m.prompt.isNone && LeanData.isAuthoritative w.m.doc && w.m.file == some file.toString)
    "Actual saved source graph could not open"
  let original ← LeanSyntax.getOK (← GidText.parse (← IO.FS.readFile file))
  check (sameDoc original w.m.doc) "Saved source reading changed identities"
  return w

set_option synthInstance.maxSize 512 in
private def bodyPlanCount (record : Value) : IO Nat := do
  let some p := LeanData.blockPiece? record | throw (IO.userError "Missing actual source tree")
  let some (signature,body) := LeanData.definitionParts? p | throw (IO.userError "Expected ordinary definition")
  let some tel := LeanSequence.telescope? signature | throw (IO.userError "Actual definition has no telescope")
  check (LeanSequence.bytes tel == LeanData.piecesBytes signature &&
    LeanSequence.regionLeaves tel == LeanSequence.piecesLeaves signature) "Telescope changed original leaves"
  let some rs := LeanSequence.body? body | throw (IO.userError "Actual definition has no complete body")
  check (LeanSequence.bytes rs == LeanData.piecesBytes body &&
    LeanSequence.regionLeaves rs == LeanSequence.piecesLeaves body) "Body partition changed source provenance"
  return (rs.filter (·.role == .flow)).length

/-- Real saved repository graphs and a checked math source, on the ordinary
native File/Open/Outline and linked-token path. No alternate projection mode
or source file is introduced by the semantic layout. -/
unsafe def sequencesOnly (root outPath : String) (splice : Option String := none) : IO Unit := do
  let out := System.FilePath.mk outPath
  IO.FS.createDirAll out
  let ws ← NativeSourceWorkspace.discover root
  let rt ← Run.Runtime.load
  let host := NativeCheck.withCheck (Outside.edits rt (← IO.mkRef {}) (← IO.mkRef []) (← IO.mkRef {})
    .onDisk .none (← Outside.Clipboard.inMemory))
  let give := NativeSourceWorkspace.withWorkspace (← IO.mkRef none) (← NativeSourceWorkspace.SourceWork.new) host
  let m := NativeSourceWorkspace.available {} ws.root.toString
  let initial : Boxed.Window := {m := m.taken,d := ⟨1,1⟩,width := .ofDevice 1200,height := .ofDevice 900}
  let initial := (← Outside.given give initial).1.sent
  let scrubPath := ws.root / "Progred/Scrub.lean.gid"
  let scrubBytes ← IO.FS.readBinFile scrubPath
  let start ← IO.monoMsNow
  let scrub ← savedSequence give initial scrubPath
  let opened := (← IO.monoMsNow)-start
  let some gain := outlineEntry? scrub "def gain" | throw (IO.userError "Missing actual gain")
  let some record := scrub.m.doc.definition? gain.id | throw (IO.userError "Missing actual gain record")
  check ((← bodyPlanCount record) == 1) "Actual gain term is not one graph-owned body"
  let view ← focusEntry give scrub gain
  let letLine ← requireRow view "let decades :="
  let tail ← requireRow view "Float.pow 10"
  check (letLine.y.count < tail.y.count && letLine.x.count == tail.x.count)
    "Actual let continuation not a same-level sequential reading"
  check (((sourceRows view).filter (·.contains "private def gain")).length == 1)
    "Semantic source introduced a duplicate declaration heading"
  sameReading scrub view
  snap out "sequence-scrub-wide" view
  let narrow ← play give view "%360,900"
  let head ← requireRow narrow "let decades :="
  let rhs ← requireRow narrow "(1 + y.abs / 48)"
  let tail ← requireRow narrow "Float.pow 10"
  check (head.y.count < rhs.y.count && head.x.count < rhs.x.count &&
    rhs.y.count < tail.y.count && tail.x.count == head.x.count)
    "Narrow body failed to stack the actual binding RHS above its same-level continuation"
  sameReading view narrow
  snap out "sequence-scrub-narrow" narrow
  let (edited,_,_) ← editNumericSource give narrow "def gain" "48" "60"
  let back ← play give edited "<c-[>"
  check ((sourceRows back).any (·.contains "y.abs / 60") && edited.m.undo.length == 1)
    "Linked source edit did not update genuine reflowed term"
  snap out "sequence-scrub-edited-narrow" back
  -- Narrow chrome collapses into a single Menu button. The actual linked
  -- token is edited while narrow; return wide for existing Check menu helper.
  let back ← play give back "%1200,900"
  let (checked,report) ← reportNumericCheck give back
  check (report.checked && report.errors == 0) "Edited actual reflowed source did not directly compile"
  let restored ← play give (← play give checked "<esc>") "<c-z>"
  check (sameDoc restored.m.doc scrub.m.doc && (← IO.FS.readBinFile scrubPath) == scrubBytes)
    "Exact original saved source graph or undo identity changed"
  IO.println s!"Actual Scrub saved graph opened {opened}ms; wide/narrow real binding and same-level continuation, linked source edit/Undo/direct check passed"
  let ready ← play give restored "%1200,900"
  let completionPath := ws.root / "Progred/Completion.lean.gid"
  let completionBytes ← IO.FS.readBinFile completionPath
  let start ← IO.monoMsNow
  let completion ← savedSequence give ready completionPath
  let opened := (← IO.monoMsNow)-start
  let some enclosing := outlineEntry? completion "def enclosing" | throw (IO.userError "Missing actual enclosing")
  let some enclosingRecord := completion.m.doc.definition? enclosing.id |
    throw (IO.userError "Missing actual enclosing record")
  let some enclosingPiece := LeanData.blockPiece? enclosingRecord |
    throw (IO.userError "Missing actual enclosing syntax")
  let some (_,body) := LeanData.definitionParts? enclosingPiece |
    throw (IO.userError "Actual enclosing no definition body")
  let some [_,{ parts := [app], .. },_] := LeanSequence.body? body |
    throw (IO.userError "Actual enclosing no genuine application")
  check ((LeanSequence.applicationDo? app).isSome) "Actual Id.run do fell back to raw"
  let view ← focusEntry give completion enclosing
  check ((sourceRows view).any (fun line => line.contains ":=" && line.contains "Id.run do"))
    "Actual final do argument did not stay with the definition's real heading"
  let forRow ← requireRow view "for step in path do"
  let first ← requireRow view "let some v := current"
  let cont ← requireRow view "let kind := v.kind?"
  let last ← requireRow view "return context"
  check (forRow.y.count < first.y.count && first.y.count < cont.y.count && cont.y.count < last.y.count &&
    first.x.count > forRow.x.count && cont.x.count == first.x.count && last.x.count == forRow.x.count)
    "Actual pattern-let failure/continuation nested at the wrong semantic level"
  check (((sourceRows view).filter (·.contains "def enclosing")).length == 1)
    "Definition header duplicated"
  sameReading completion view
  snap out "sequence-completion-enclosing" view
  let some signature := outlineEntry? completion "def signature" | throw (IO.userError "Missing actual signature")
  let view ← focusEntry give view signature
  let bind ← requireRow view "let some e ← resolveId? name"
  let cont ← requireRow view "let type ← instantiateMVars"
  let result ← requireRow view "return some"
  check (bind.y.count < cont.y.count && cont.y.count < result.y.count &&
    bind.x.count == cont.x.count && result.x.count == bind.x.count)
    "Actual monadic pattern continuation not preserved at its true level"
  let narrow ← play give view "%560,900"
  sameReading view narrow
  snap out "sequence-completion-signature-narrow" narrow
  let wide ← play give narrow "%1200,900"
  snap out "sequence-completion-signature-wide" wide
  let raw ← chooseMenu give wide .presetRaw
  check (raw.m.preset == .raw && sameDoc raw.m.doc completion.m.doc) "Actual Raw fallback unavailable"
  let normal ← chooseMenu give raw .presetAll
  sameReading wide normal
  check ((← IO.FS.readBinFile completionPath) == completionBytes) "Reading mutated sole-authority source file"
  IO.println s!"Actual Completion saved graph opened {opened}ms; ordered do items, nested branch, pattern failure and correct same-level continuation, Raw/normal exact graph"
  let file := ws.root / "examples/SequenceMath.lean"
  let source ← IO.FS.readBinFile file
  let math ← importNumericSource give normal file.toString
  let some scaled := outlineEntry? math "def scaled" | throw (IO.userError "Missing actual math telescope")
  let view ← focusEntry give math scaled
  snap out "sequence-math-telescope-wide" view
  let narrow ← play give view "%430,900"
  let intro ← requireRow narrow "def scaled"
  let binder ← requireRow narrow "(left right : Nat)"
  let binder2 ← requireRow narrow "(scale : Nat)"
  let binder3 ← requireRow narrow "(offset : Nat)"
  check (intro.y.count < binder.y.count && binder.y.count < binder2.y.count && binder2.y.count < binder3.y.count &&
    intro.x.count < binder.x.count && binder.x.count == binder2.x.count && binder2.x.count == binder3.x.count)
    "Narrow actual telescope did not stack original ordered binders"
  check ((sourceRows narrow).any (·.contains "subtotal * scale;"))
    "Actual semicolon separator disappeared from semantic reading"
  sameReading view narrow
  snap out "sequence-math-telescope-narrow" narrow
  let wide ← play give narrow "%1200,900"
  let some staged := outlineEntry? math "def staged" | throw (IO.userError "Missing actual math do declaration")
  let doView ← focusEntry give wide staged
  let first ← requireRow doView "let doubled := n * 2"
  let comment ← requireRow doView "The next bind may fail"
  let bind ← requireRow doView "let some extra"
  let branch ← requireRow doView "if n = 0 then"
  check (first.y.count < comment.y.count && comment.y.count < bind.y.count && bind.y.count < branch.y.count &&
    first.x.count == bind.x.count && bind.x.count == branch.x.count)
    "Actual comment or monadic continuation misplaced"
  snap out "sequence-math-do" doView
  let (checked,report) ← reportNumericCheck give doView
  check (report.checked && report.errors == 0 && sameDoc checked.m.doc math.m.doc &&
    (← IO.FS.readBinFile file) == source) "Actual original mathematical proofs or exact source failed"
  let restored ← play give checked "<esc>"
  let some bracketed := outlineEntry? math "def bracketed" | throw (IO.userError "Missing bracketed control")
  let fallback ← focusEntry give restored bracketed
  check ((sourceRows fallback).any (·.contains "do { let x := 1; return x }"))
    "Unknown bracketed source not kept in exact ordinary source reading"
  sameReading math fallback
  if let some path := splice then
    -- An actual saved graph from the independently checked term-splice
    -- candidate, not a text re-import or a regenerated graph.
    let file := System.FilePath.mk path
    let bytes ← IO.FS.readBinFile file
    let replaced ← savedSequence give fallback file
    let some entry := outlineEntry? replaced "def gain" | throw (IO.userError "Missing spliced gain")
    let view ← focusEntry give replaced entry
    check ((sourceRows view).any (·.contains "Float.log (1 + y.abs / 60) / Float.log 2"))
      "Actual saved term splice not read as its new graph syntax"
    snap out "sequence-post-splice" view
    let (edited,_,_) ← editNumericSource give view "def gain" "60" "61"
    let (checked,report) ← reportNumericCheck give (← play give edited "<c-[>")
    check (report.checked && report.errors == 0) "New term-splice anchor cannot be edited/check directly"
    let undo ← play give (← play give checked "<esc>") "<c-z>"
    check (sameDoc undo.m.doc replaced.m.doc && (← IO.FS.readBinFile file) == bytes)
      "Saved term splice reading/edit/Undo changed identity or underlying disk"
    IO.println "Actual independently saved term-splice graph: semantic let reading, live new numeric anchor, direct check and exact Undo"
  IO.FS.writeFile (out / "sequence-verified.txt") "true\n"
  IO.println "Actual math telescope responsive, complete semicolon/comment/branch reading, checked proofs and generic bracketed fallback exact"

/-- Actual live text link, no synthesized UI selection. -/
private unsafe def selectTermToken (give : Outside.Effects) (start : Boxed.Window)
    (declaration spelling : String) (occurrence : Nat := 0) : IO (Boxed.Window × CellId) := do
  let some entry := outlineEntry? start declaration | throw (IO.userError s!"Missing term declaration {declaration}")
  let view ← focusEntry give start entry
  let paths ← get (LeanAuthoritative.editablePaths view.m.doc)
  let spellingOccurrences := paths.filter (fun (_,owner,p) =>
    owner == entry.path && view.m.doc.at? p == some (.text spelling))
  let some (anchor,_,path) := spellingOccurrences[occurrence]? |
    throw (IO.userError s!"No actual scalar spelling {spelling} at occurrence {occurrence}")
  let mut target := none
  for (base,piece) in view.presented.placed do
    for (mark,origin,room) in piece.fitted.placed.rooms do
      if let .textLink link := mark then
        if link.path == path && link.address.anchor == some anchor then
          let point := view.origin + base + origin + (⟨room.width.half,0⟩ : Point)
          if (Boxed.textLinkUnder view.m view.presented (point-view.origin)).any
              (fun (l,_,_) => l == link) then target := some point
  let some point := target | throw (IO.userError s!"Actual term token {spelling} not visible")
  let selected ← play give view s!"@c:{point.x.count},{point.y.count}"
  check (Graph.termTarget? selected.m == some (entry.id,anchor)) "Actual source token target lost identity"
  sameReading start selected
  return (selected,anchor)

private unsafe def checkedTerm (give : Outside.Effects) (w : Boxed.Window) (anchor : CellId) :
    IO (Boxed.Window × CheckReport × TermState) := do
  let checkCard ← play give w "<c-s-k>"
  let checked ← click give checkCard (.prompt Model.browserRow)
  let .checkResults report := (← browser checked).view | throw (IO.userError "Missing actual term check")
  let some t := Graph.currentTerm? checked.m report | throw (IO.userError s!"Missing term context: {report.checked}")
  let some state := t.state | throw (IO.userError s!"Unavailable term context: {t.problem}")
  check (report.checked && t.request.anchor == anchor && t.request.revision == w.m.documentRevision &&
    checked.m.documentRevision == w.m.documentRevision && sameExportState checked.m w.m &&
    (← get (CheckReport.fromWire (CheckReport.toWire report))) == report)
    "Term inspection changed document or lost exact checked identity"
  let b ← browser checked
  let rows := checked.m.browseRows b
  if report.diagnostics.isEmpty then
    let unfiltered ← playEvents give checked [.text "no hidden query"] "term-only report ignores hidden text input"
    check ((← browser unfiltered).query.text.isEmpty && (unfiltered.m.browseRows (← browser unfiltered)).map (·.name) == rows.map (·.name))
      "Invisible check filter swallowed term context"
  check (rows.any (·.name.startsWith "Local context ·") &&
    rows.any (·.name == state.spelling ++ " : " ++ (state.type.splitOn "\n").headD "")) "Actual term type/context not displayed"
  return (checked,report,state)

private def knownCell (hex : String) : IO CellId := do
  let some id := CellId.ofHex? hex | throw (IO.userError "Bad pinned actual source identity")
  return id

/-- Use the ordinary browser row and Back, checking the actual canonical
destination rather than merely that a row or matching spelling exists. -/
private unsafe def followCheckedDefinition (give : Outside.Effects)
    (selected checked : Boxed.Window) (report : CheckReport) (expected : TermDefinition) :
    IO (Boxed.Window × Boxed.Window) := do
  let some actual := report.term.bind (·.definition) |
    throw (IO.userError "Checked use has no resolved source anchor")
  check (actual == expected) "Compiler reference reached the wrong source identity"
  let some spelling := LeanData.activeEditableSpelling? checked.m.doc expected.anchor |
    throw (IO.userError "Expected exact active target spelling")
  let some canonical := Graph.sourceDeclaration? checked.m expected.owner |
    throw (IO.userError "Expected exact active declaring command")
  let some place := checked.m.doc.location? spelling |
    throw (IO.userError "Expected exact target location")
  let target : Display.Focus := if expected.localBinder then ⟨spelling,place⟩ else canonical
  let b ← browser checked
  let rows := checked.m.browseRows b
  let label := if expected.localBinder then "Go to binding" else "Go to declaration"
  let some rowIndex := rows.findIdx? (·.name == label) |
    throw (IO.userError "Actual resolved source row absent")
  let some row := rows[rowIndex]? | throw (IO.userError "Missing selected checked source row")
  let .openDefinition offered := row.target |
    throw (IO.userError "Source row did not carry a real focus")
  check (offered == target) "Source row inferred a different location"
  -- A forged self-link cannot acquire a navigation row, even if the
  -- displayed term type agrees.
  let invalid := {report with term := report.term.map fun t =>
    {t with definition := some {expected with anchor := t.request.anchor}}}
  check ((Graph.checkedDefinitionRow? checked.m invalid).isNone &&
    ((CheckReport.fromWire (CheckReport.toWire invalid)) matches .error _))
    "A malformed self-link became an actual destination"
  if !expected.localBinder then
    let invalidOwner := {report with term := report.term.map fun t =>
      {t with definition := some {expected with owner := t.request.owner}}}
    check ((Graph.checkedDefinitionRow? checked.m invalidOwner).isNone)
      "A valid anchor paired with the wrong active command gained a link"
  let some text := (checked.m.doc.at? spelling).bind Value.text? |
    throw (IO.userError "Missing real target text")
  let followed ← click give checked (.prompt (Model.browserRow + rowIndex))
  check (followed.m.prompt.isNone && followed.m.focus == some target &&
    followed.m.documentRevision == selected.m.documentRevision &&
    followed.m.file == selected.m.file && followed.m.stepsFromSave == selected.m.stepsFromSave)
    "Following a reference did not open its exact native destination"
  sameReading selected followed
  check ((sourceRows followed).any (·.contains text)) "Exact destination text not visible in actual scene"
  checkWindow followed
  let backed ← play give followed "<c-[>"
  check (sameExportState selected.m backed.m &&
    backed.m.trail.map (fun v => (v.focus,v.selection)) ==
      selected.m.trail.map (fun v => (v.focus,v.selection)))
    "Back did not return to the original source use and reading trail"
  return (followed,backed)

unsafe def termContextOnly (root outPath : String) : IO Unit := do
  let out := System.FilePath.mk outPath
  IO.FS.createDirAll out
  let ws ← NativeSourceWorkspace.discover root
  let rt ← Run.Runtime.load
  let host := NativeCheck.withCheck (Outside.edits rt (← IO.mkRef {}) (← IO.mkRef []) (← IO.mkRef {})
    .onDisk .none (← Outside.Clipboard.inMemory))
  let give := NativeSourceWorkspace.withWorkspace (← IO.mkRef none) (← NativeSourceWorkspace.SourceWork.new) host
  let m := NativeSourceWorkspace.available {} ws.root.toString
  let initial : Boxed.Window := {m := m.taken,d := ⟨1,1⟩,width := .ofDevice 1200,height := .ofDevice 900}
  let initial := (← Outside.given give initial).1.sent
  let scrubPath := ws.root / "Progred/Scrub.lean.gid"
  let completionPath := ws.root / "Progred/Completion.lean.gid"
  let toolsPath := ws.root / "Progred/Toolpaths.lean.gid"
  let scrubBytes ← IO.FS.readBinFile scrubPath
  let completionBytes ← IO.FS.readBinFile completionPath
  let toolsBytes ← IO.FS.readBinFile toolsPath
  let scrub ← savedSequence give initial scrubPath
  let (selected,anchor) ← selectTermToken give scrub "def gain" "48"
  let (checked,report,state) ← checkedTerm give selected anchor
  check (state.type == "Float" && !state.binder && state.locals.contains "y : Float" &&
    (report.term.bind (·.definition)).isNone &&
    (Graph.checkedDefinitionRow? checked.m report).isNone)
    "Actual Scrub.gain numeric term did not have Float type and y context, or gained a false source link"
  snap out "term-scrub" checked
  IO.FS.writeFile (out / "term-scrub-report.json") (CheckReport.toWire report).compress
  let ready ← play give (← play give checked "<esc>") "<c-[>"
  -- A real overlapping elaborator observation is not guessed from text.
  let (ambiguous,anchor) ← selectTermToken give ready "def beginAt" "y"
  let card ← play give ambiguous "<c-s-k>"
  let unavailable ← click give card (.prompt Model.browserRow)
  let .checkResults ambiguousReport := (← browser unavailable).view |
    throw (IO.userError "Missing ambiguous term report")
  let some inspection := Graph.currentTerm? unavailable.m ambiguousReport |
    throw (IO.userError "Missing unavailable compiler context")
  check (inspection.request.anchor == anchor && inspection.state.isNone && inspection.definition.isNone &&
    (Graph.checkedDefinitionRow? unavailable.m ambiguousReport).isNone &&
    inspection.problem.any (·.contains "Multiple elaborated interpretations"))
    "Ambiguous genuine term info was silently chosen"
  snap out "term-ambiguous" unavailable
  let ready ← play give (← play give unavailable "<esc>") "<c-[>"
  let completion ← savedSequence give ready completionPath
  let (selected,anchor) ← selectTermToken give completion "def enclosing" "path"
  let (checked,report,state) ← checkedTerm give selected anchor
  check (state.type == "Path" && state.binder && state.locals.contains "m : Model" &&
    (report.term.bind (·.definition)).isNone)
    "Actual Completion.enclosing binder context missing, or binder gained a self-link"
  snap out "term-completion" checked
  IO.FS.writeFile (out / "term-completion-report.json") (CheckReport.toWire report).compress
  let ready ← play give (← play give checked "<esc>") "<c-[>"
  let tools ← savedSequence give ready toolsPath
  -- These are actual source anchors in the saved implementation module:
  -- the use in the definition body, not its same-spelled parameter.
  let (selected,anchor) ← selectTermToken give tools "def removeSweeps" "stock" 1
  check (anchor == (← knownCell "1b8a440323d0a8376454d22a10bf4c9e")) "Wrong actual stock use"
  let stockDefinition : TermDefinition := ⟨← knownCell "07c0699a6bc83e635d3a5635fca42720",
    ← knownCell "0adeacea9022083a5edacc0e377e6328",true⟩
  let (checked,report,_) ← checkedTerm give selected anchor
  snap out "term-toolpaths-stock-use" checked
  IO.FS.writeFile (out / "term-toolpaths-stock-report.json") (CheckReport.toWire report).compress
  let (binding,backed) ← followCheckedDefinition give selected checked report stockDefinition
  snap out "term-toolpaths-stock-binding" binding
  let ready ← play give backed "<c-[>"
  let (selected,anchor) ← selectTermToken give ready "def removeSweeps" "sweptVolume"
  check (anchor == (← knownCell "ad970910f86f15f3ca8f27e55178e35d")) "Wrong actual swept-volume use"
  let volumeDefinition : TermDefinition := ⟨← knownCell "994d7dcdb2cd7701c749303d15a1b977",
    ← knownCell "f23899be7eced48356a28086e40acf09",false⟩
  let (checked,report,_) ← checkedTerm give selected anchor
  snap out "term-toolpaths-volume-use" checked
  IO.FS.writeFile (out / "term-toolpaths-volume-report.json") (CheckReport.toWire report).compress
  let (declared,backed) ← followCheckedDefinition give selected checked report volumeDefinition
  snap out "term-toolpaths-volume-declaration" declared
  let ready ← play give backed "<c-[>"
  let mathPath := ws.root / "examples/TermContextMath.lean"
  let original ← IO.FS.readBinFile mathPath
  let math ← importNumericSource give ready mathPath.toString
  -- The scoped variable and actual local binder spell the same. Only the
  -- inner binder in the genuine declaration is an eligible destination.
  let some localEntry := outlineEntry? math "def localShadow" |
    throw (IO.userError "Missing actual shadowing declaration")
  let paths ← get (LeanAuthoritative.editablePaths math.m.doc)
  let [(localAnchor,_,_), (localUse,_,_)] := paths.filter (fun (_,owner,p) =>
    owner == localEntry.path && math.m.doc.at? p == some (.text "x")) |
    throw (IO.userError "Missing two original shadowed binder/use occurrences")
  let (selected,anchor) ← selectTermToken give math "def localShadow" "x" 1
  check (anchor == localUse && localAnchor != localUse) "Wrong actual shadowed use"
  let (checked,report,_) ← checkedTerm give selected anchor
  let (binding,backed) ← followCheckedDefinition give selected checked report ⟨localEntry.id,localAnchor,true⟩
  snap out "term-shadowed-local-binding" binding
  IO.FS.writeFile (out / "term-shadowed-local-report.json") (CheckReport.toWire report).compress
  let ready ← play give backed "<c-[>"
  -- Two namespace declarations have identical displayed headings. The
  -- source fixture's ordered inner declaration is the independent oracle;
  -- the product uses only the compiler identity, not this label.
  let [outer,inner] := (Graph.outline ready.m).filter (·.name == "def shared") |
    throw (IO.userError "Missing two distinct same-spelling declarations")
  let some outerId := outer.cell | throw (IO.userError "Outer declaration has no identity")
  let some innerId := inner.cell | throw (IO.userError "Inner declaration has no identity")
  let .openDefinition innerFocus := inner.target | throw (IO.userError "No inner source occurrence")
  let [(innerAnchor,_,_)] := paths.filter (fun (_,owner,p) =>
    owner == innerFocus.path && math.m.doc.at? p == some (.text "shared")) |
    throw (IO.userError "Missing actual inner declaration name anchor")
  check (outerId != innerId) "Shadow declarations share a graph identity"
  let (selected,anchor) ← selectTermToken give ready "def chosen" "shared"
  let (checked,shadowReport,_) ← checkedTerm give selected anchor
  let (declared,backed) ← followCheckedDefinition give selected checked shadowReport ⟨innerId,innerAnchor,false⟩
  snap out "term-shadowed-namespace-declaration" declared
  IO.FS.writeFile (out / "term-shadowed-namespace-report.json") (CheckReport.toWire shadowReport).compress
  let ready ← play give backed "<c-[>"
  let (selected,anchor) ← selectTermToken give ready "def importedType" "Nat"
  let (checked,report,_) ← checkedTerm give selected anchor
  check ((report.term.bind (·.definition)).isNone && (Graph.checkedDefinitionRow? checked.m report).isNone)
    "Imported constant acquired a fabricated same-module source link"
  let math ← play give (← play give checked "<esc>") "<c-[>"
  let (selected,anchor) ← selectTermToken give math "def keep" "v"
  let (checked,dependent,depState) ← checkedTerm give selected anchor
  check (depState.type == "Fin (n + 1)" && depState.binder && depState.locals.contains "n : Nat")
    "Actual dependent mathematics binder did not expose the real type"
  snap out "term-dependent-binder" checked
  IO.FS.writeFile (out / "term-dependent-report.json") (CheckReport.toWire dependent).compress
  let ready ← play give (← play give checked "<esc>") "<c-[>"
  let (selected,anchor) ← selectTermToken give ready "def area" "2"
  let (checked,report,state) ← checkedTerm give selected anchor
  check (state.type == "Nat" && state.locals.contains "n : Nat" && !state.binder) "Actual math context missing"
  snap out "term-math" checked
  IO.FS.writeFile (out / "term-math-report.json") (CheckReport.toWire report).compress
  let ready ← play give (← play give checked "<esc>") "<c-[>"
  let (edited,_,_) ← editNumericSource give ready "def area" "2" "3"
  check ((Graph.currentTerm? edited.m report).isNone && (Graph.checkedTermRows edited.m report).isEmpty &&
    (Graph.currentTerm? edited.m shadowReport).isNone &&
    (Graph.checkedDefinitionRow? edited.m shadowReport).isNone)
    "Edited graph exposed stale checked term context or definition link"
  let card ← play give edited "<c-s-k>"
  let failed ← click give card (.prompt Model.browserRow)
  let .checkResults bad := (← browser failed).view | throw (IO.userError "Missing invalid edit report")
  check (!bad.checked && bad.term.isNone) "Invalid proof reported checked term context"
  let restored ← play give (← play give failed "<esc>") "<c-z>"
  check (sameDoc restored.m.doc math.m.doc && (Graph.currentTerm? restored.m report).isNone &&
    (Graph.checkedDefinitionRow? restored.m shadowReport).isNone)
    "Undo revived stale context/definition or changed graph"
  let redone ← play give restored "<c-y>"
  check (!sameDoc redone.m.doc math.m.doc && (Graph.checkedDefinitionRow? redone.m shadowReport).isNone)
    "Redo revived a stale definition link"
  let restored ← play give redone "<c-z>"
  check (sameDoc restored.m.doc math.m.doc && (Graph.checkedDefinitionRow? restored.m shadowReport).isNone)
    "Undo after Redo revived a stale definition link"
  let ready ← play give restored "<c-[>"
  let (selected,anchor) ← selectTermToken give ready "def area" "2"
  let (checked,fresh,again) ← checkedTerm give selected anchor
  check (again == state && fresh.term.map (·.request.nonce) != report.term.map (·.request.nonce) &&
    (← get (LeanData.exportBytes checked.m.doc)) == original.data.toList &&
    (← IO.FS.readBinFile mathPath) == original &&
    (← IO.FS.readBinFile scrubPath) == scrubBytes &&
    (← IO.FS.readBinFile completionPath) == completionBytes &&
    (← IO.FS.readBinFile toolsPath) == toolsBytes)
    "Fresh checked context after Undo failed exact bytes or identity"
  let ready ← play give (← play give checked "<esc>") "<c-[>"
  let (selected,anchor) ← selectTermToken give ready "def chosen" "shared"
  let (checked,renewed,_) ← checkedTerm give selected anchor
  check ((renewed.term.bind (·.definition)) == some ⟨innerId,innerAnchor,false⟩ &&
    renewed.term.map (·.request.nonce) != shadowReport.term.map (·.request.nonce) &&
    (Graph.checkedDefinitionRow? checked.m renewed).isSome)
    "Fresh checked source link not restored after Undo/Redo"
  IO.FS.writeFile (out / "term-context-verified.txt") "true\n"
  IO.println "Actual native toolpaths binding and declaration source navigation, local and namespace shadowing, external/unlinked and ambiguous/stale guards, Back, exact context and bytes all passed"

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
      ("ids",GidText.writeCompactIds), ("selective",GidText.writeCompactSelective)] do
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
  else if let ["--trusted-equation-swap-worker", input, output, owner, left, right, revision] := args then
    Progred.NativeEquationSwap.worker input output owner left right revision
  else if let "--lean-export-paths" :: path :: existing := args then
    Progred.NativeSourceWorkspaceCheck.exportStorage path existing
  else if let ["--lean-export-only", root, out] := args then
    Progred.NativeSourceWorkspaceCheck.exportOnly root out
  else if let ["--trusted-equation-insert-worker", input, output, owner, target, revision, text] := args then
    Progred.NativeEquationSwap.insertWorker input output owner target revision text
  else if let ["--trusted-term-replace-worker", input, output, owner, target, revision, text] := args then
    Progred.NativeEquationSwap.replaceWorker input output owner target revision text
  else if let ["--term-splice-only", root, out] := args then
    Progred.NativeSourceWorkspaceCheck.insertOnly root out true
  else if let ["--equation-insert-only", root, out] := args then
    Progred.NativeSourceWorkspaceCheck.insertOnly root out
  else if let ["--lean-sequences-splice", root, out, file] := args then
    Progred.NativeSourceWorkspaceCheck.sequencesOnly root out (some file)
  else if let ["--term-context-only", root, out] := args then
    Progred.NativeSourceWorkspaceCheck.termContextOnly root out
  else if let ["--lean-sequences-only", root, out] := args then
    Progred.NativeSourceWorkspaceCheck.sequencesOnly root out
  else if let ["--equation-swap-only", root, out] := args then
    Progred.NativeSourceWorkspaceCheck.swapOnly root out
  else if let ["--proof-goals-only", root, out] := args then
    Progred.NativeSourceWorkspaceCheck.proofOnly root out
  else if let ["--leanimport-linked-probe", expected] := args then
    let some n := expected.toNat? | throw (IO.userError "Expected numeric heading length")
    Progred.NativeSourceWorkspaceCheck.leanImportLinkedProbe n
  else if let ["--authoring-authorities-only", root, out] := args then
    Progred.NativeSourceWorkspaceCheck.authoringAuthoritiesOnly root out
  else if let ["--authoring-linked-probe", mode, caption] := args then
    unless ["original","edited"].contains mode do throw (IO.userError "Unknown authoring probe mode")
    Progred.NativeSourceWorkspaceCheck.authoringLinkedProbe (mode == "original") caption
  else if let ["--leanimport-only", root, out] := args then
    Progred.NativeSourceWorkspaceCheck.leanImportOnly root out
  else if let ["--numeric-only", root, out] := args then
    Progred.NativeSourceWorkspaceCheck.numericOnly root out
  else if let ["--equations-only", root, out] := args then
    Progred.NativeSourceWorkspaceCheck.equationsOnly root out
  else if let ["--source-open-bench", absolute] := args then
    Progred.NativeSourceWorkspaceCheck.openBench absolute
  else if let ["--saved-graph-open-bench", absolute] := args then
    Progred.NativeSourceWorkspaceCheck.savedOpenBench absolute
  else if let ["--source-transport-bench", absolute] := args then
    Progred.NativeSourceWorkspaceCheck.transportBench absolute
  else Progred.NativeSourceWorkspaceCheck.main args
