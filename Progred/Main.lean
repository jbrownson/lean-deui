import Progred.Outside
import Deui.Screen

/-! Progred, in a window: `progred [file.gid]`. The File menu opens another
file, saves to this one or another, and quits. -/

open Progred Deui

/-- The window, kept on the screen: what the world outside gives is taken
in, the scene is set and drawn, and the events that came are answered. -/
unsafe def loop (screen : Screen.Window) (give : Model → IO (List Model.Edit)) (titled : IO.Ref String)
    (w : Boxed.Window) : IO Unit := do
  -- Quit, asked from the menu or by its key, ends the program.
  if w.m.quitAsked then IO.Process.exit 0
  let (w, _) ← Outside.given give w
  -- The window's title is the file's name, marked while there are changes that aren't saved.
  let title := s!"{if w.m.dirty then "* " else ""}{(w.m.file.map Model.nameOf).getD "untitled"} - Progred"
  if title != (← titled.get) then
    Screen.setTitle title
    titled.set title
  screen.setScene w.scene
  screen.draw Editor.paper
  let es ← screen.events
  unless es.any (· matches .close) do
    loop screen give titled (es.foldl Boxed.Window.step w)

unsafe def main (args : List String) : IO Unit := do
  let file := args.head?
  let doc ← match file with
    | some path =>
      if ← (System.FilePath.mk path).pathExists then
        match ← GidText.parse (← IO.FS.readFile path) with
        | .ok d => pure d
        | .error e => throw (IO.userError s!"{path}: {e}")
      else pure {}
    | none => pure {}
  let rt ← Run.Runtime.load
  let memo ← IO.mkRef []
  let functions ← IO.mkRef []
  -- The platform's dialogs, for files of the document's kind. A dialog starts from a whole path.
  let dialogs : Outside.Dialogs := {
    file := fun saving from_ => do
      let here ← IO.currentDir
      let start := if from_.isEmpty || from_.startsWith "/" then from_ else (here / from_).toString
      Screen.askFile saving "GID" "gid" start
    answer := Screen.fileAnswer
    ask := fun question accept => Screen.ask "Progred" question accept "Cancel" }
  let give := Outside.edits rt memo functions Outside.Files.onDisk dialogs ⟨Screen.clipboardSet, Screen.clipboardGet⟩
  let screen ← Screen.Window.open "Progred" 1000 720 (pixels := true)
  let (width, height) ← screen.size
  loop screen give (← IO.mkRef "Progred") { m := { doc, file }, d := ← screen.density, width, height }
  screen.close
