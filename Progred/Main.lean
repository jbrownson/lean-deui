import Progred.NativeEquationSwap
import Progred.Outside
import Progred.Clipboard
import Progred.NativeAuthoring
import Progred.NativeSourceWorkspace
import Progred.NativeCheck
import Progred.NativeExport

/-! Progred in a window. Open GID documents or import Lean source from
the File menu; the graph supplies its own projections. -/

open Progred Deui

/-- The window, kept on the screen: what the world outside gives is taken
in, the screen's scene is taken to the window's by the edits the window
noted (`Boxed.Window.frame`), it's drawn, and the events that came are
answered. The screen holds the scene of the window given, as it was sent.
Background reply publication wakes the native event wait; its existing
16 ms polling remains a fallback and drives playback. Idle waits indefinitely. -/
unsafe def loop (screen : Screen.Window) (give : Outside.Effects) (async : Outside.AsyncEval)
    (sourceWork : NativeSourceWorkspace.SourceWork) (swapWork : NativeEquationSwap.Work) (titled : IO.Ref String) (w : Boxed.Window) (redraw : Bool := true)
    (collected : Bool := false) : IO Unit := do
  -- The command or a confirmed discard ends the program.
  if w.m.quitAsked then
    sourceWork.stop
    swapWork.stop
    async.stopSavedOpen
    IO.Process.exit 0
  async.savedViewport w
  let edits ← if collected then pure [] else give.respond w.m
  let prepared ← async.takeSavedReady
  let (w, outsideChanged) :=
    if edits.isEmpty then (w, false)
    else ((SavedOpen.installOrEdit w edits prepared).1.settled.pruneView, true)
  if w.m.quitAsked then
    sourceWork.stop
    swapWork.stop
    async.stopSavedOpen
    IO.Process.exit 0
  -- The window's title is the file's name, marked while there are changes that aren't saved.
  let source := LeanData.sourcePath? w.m.doc
  let kind := if LeanData.isAuthoritative w.m.doc then " · authoritative Lean GID (not live checked)"
    else if (LeanData.importProblem? w.m.doc).isSome then " · source snapshot (authoritative import unavailable)"
    else if source.isSome then " · imported Lean snapshot" else ""
  let name := (w.m.file.map Model.nameOf).getD (source.getD "untitled")
  let title := s!"{if w.m.dirty then "* " else ""}{name} - Progred{kind}"
  if title != (← titled.get) then
    Screen.setTitle title
    titled.set title
  let w ←
    if redraw || outsideChanged then do
      if let some at_ := w.inputAt then
        let rows := Boxed.textRows w.look at_
        screen.inputArea at_.x.count.toNat.toUInt32 rows.top.count.toNat.toUInt32 rows.height.count.toUInt32
      screen.horizontalCursor w.m.scrub.isSome
      screen.edit w.frame
      screen.draw Editor.paper
      pure w.sent
    else pure w
  let waitMs : UInt32 := if (← async.busy) || (← sourceWork.busy) || (← swapWork.busy) || w.m.viewPlaying.isSome then 16 else 4294967295
  let es ← screen.eventsWithin waitMs
  let (next, collected) ← async.sample give screen.eventsWithin w es
  loop screen give async sourceWork swapWork titled next (!es.isEmpty) collected

/-- Parse CLI arguments: `--bench-draw`, repeatable `--lib <file.gid>`, and an
optional document path. -/
def parseArgs : List String → Bool × List String × Option String
  | [] => (false, [], none)
  | "--slim" :: rest => parseArgs rest
  | "--source-root" :: _ :: rest => parseArgs rest
  | "--bench-draw" :: rest =>
    let (_, libs, file) := parseArgs rest
    (true, libs, file)
  | "--lib" :: libPath :: rest =>
    let (bench, libs, file) := parseArgs rest
    (bench, libPath :: libs, file)
  | arg :: rest =>
    let (bench, libs, file) := parseArgs rest
    (bench, libs, file.orElse fun _ => some arg)

unsafe def main (args : List String) : IO Unit := do
  if let ["--trusted-source-worker", absolute, label, output] := args then
    NativeSourceWorkspace.worker absolute label output
    return
  if let ["--trusted-check-worker", input, output] := args then
    NativeCheck.worker input output
    return
  if let ["--trusted-equation-swap-worker", input, output, owner, left, right, revision] := args then
    NativeEquationSwap.worker input output owner left right revision
    return
  if let ["--trusted-equation-insert-worker", input, output, owner, target, revision, text] := args then
    NativeEquationSwap.insertWorker input output owner target revision text
    return
  if let ["--trusted-term-replace-worker", input, output, owner, target, revision, text] := args then
    NativeEquationSwap.replaceWorker input output owner target revision text
    return
  Screen.checkNativeEntry
  -- Private headless regression of this very executable's native entry.
  if args == ["--native-entry-check"] then
    IO.println (← Screen.nativeEntryReport)
    IO.println s!"LEAN_MAIN_USE_THREAD={(← IO.getEnv "LEAN_MAIN_USE_THREAD").getD "<unset>"}"
    return
  if args == ["--native-wake-check"] then
    IO.println (← Screen.nativeWakeCheck)
    return
  let (benchDraw, cliLibs, file) := parseArgs args
  if args.contains "--source-root" then
    throw (IO.userError "Open Lean workspaces directly from the File menu; no source-root option is needed.")
  let sourceBase := (← IO.currentDir).toString
  let rt ← Run.Runtime.load
  let flagLibs ← Outside.loadLibraries Outside.Files.onDisk "" cliLibs
  let memo ← IO.mkRef []
  let projections ← IO.mkRef ({} : Outside.Projections)
  let savedOpen ← SavedOpen.Work.new
  let async ← Outside.AsyncEval.new (wake := some fun _ => Screen.wake) (savedOpen := some savedOpen)
  -- The platform's dialogs, for files of the document's kind. A dialog starts from a whole path.
  let dialogs : Outside.Dialogs := {
    file := fun intent from_ => do
      let here ← IO.currentDir
      let start := if from_.isEmpty || from_.startsWith "/" then from_ else (here / from_).toString
      match intent with
      | .save => Screen.askFile true "GID" "gid" start
      | .open_ => Screen.askFile false "GID" "gid" start
      | .import_ => Screen.askFile false "Lean source" "lean" start
      | .attachLibrary => Screen.askFile false "GID library" "gid" start
      | .export_ .leanSource _ => Screen.askFile true "Lean source" "lean" start
      | .export_ (.staticLibrary _) _ => Screen.askFile true "GID library" "gid" start
      | .export_ (.portableLibrary _) _ => Screen.askFile true "Portable GID library" "gid" start
    answer := Screen.fileAnswer
    ask := fun question accept => Screen.ask "Progred" question accept "Cancel" }
  let give := NativeAuthoring.withAppend (Outside.editsAsync rt memo projections async Outside.Files.onDisk dialogs systemClipboard NativeExport.payload)
  let give := NativeCheck.withCheck give
  let swapWork ← NativeEquationSwap.Work.new
  let give := NativeEquationSwap.withSwap swapWork give
  let sourceWork ← NativeSourceWorkspace.SourceWork.new (some fun _ => Screen.wake)
  let give := NativeSourceWorkspace.withWorkspace (← IO.mkRef none) sourceWork give
  let screen ← Screen.Window.open "Progred" 1000 720 true
  let (width, height) ← screen.size
  let initModel := NativeSourceWorkspace.available {
    sessionLib := flagLibs.cells, sessionSources := flagLibs.sources, extraLib := ⟨flagLibs.cells⟩,
    -- A filename supplied by a launch service is the same File > Open
    -- request as one chosen inside the editor. Even this cannot bypass
    -- the Lean file trust card.
    openAsked := file.map (fun path => if path.endsWith ".lean" then .importFile path else .file path), nativeAppend := true, nativeCheck := true, nativeEquationSwap := true, nativeLibraries := true, nativeExport := true } sourceBase
  let w : Boxed.Window := { m := initModel.taken, d := ← screen.density, width, height }
  if benchDraw then
    -- Include live projections, with their evaluation outside the timings.
    let sync := Outside.edits rt async.index memo projections Outside.Files.onDisk .none (← Outside.Clipboard.inMemory)
    let w := (← Outside.given sync w).1.sent
    let scene := w.scene
    -- Warm up once.
    screen.setScene scene
    screen.draw Editor.paper
    let n := 20
    let mut setTotal := 0
    let mut drawTotal := 0
    for _ in List.range n do
      let t0 ← IO.monoNanosNow
      screen.setScene scene
      let t1 ← IO.monoNanosNow
      screen.draw Editor.paper
      let t2 ← IO.monoNanosNow
      setTotal := setTotal + (t1 - t0)
      drawTotal := drawTotal + (t2 - t1)
    IO.println s!"bench-draw ({file.getD "empty"}): setScene {setTotal / n / 1000} µs, draw {drawTotal / n / 1000} µs, total {(setTotal + drawTotal) / n / 1000} µs (avg of {n})"
    -- A wheel detent delivered as four smaller movements per frame.
    let movements := List.replicate 4 (⟨0, 0, 0, -0.25⟩ : App.Wheel)
    let mut current := w
    let start ← IO.monoNanosNow
    for _ in [:n] do
      let next := current.wheels movements
      screen.edit next.frame
      screen.draw Editor.paper
      current := next.sent
    let finish ← IO.monoNanosNow
    let distance := (current.scroll - w.scroll).count
    IO.println s!"bench-scroll ({distance} px in {n} frames): {(finish - start) / n / 1000} µs per frame"
    screen.close
    return
  -- The scene is set once; from here on the screen is given what changes.
  screen.setScene w.scene
  loop screen give async sourceWork swapWork (← IO.mkRef "Progred") w
  screen.close
