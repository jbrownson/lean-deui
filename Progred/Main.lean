import Progred.Outside
import Deui.Screen

/-! Progred, in a window: `progred [file.gid]`. The File menu opens another
file, saves to this one or another, and quits. -/

open Progred

/-- A monospace font, where Arch, Debian and Fedora put one. -/
def fonts : List String := [
  "/usr/share/fonts/liberation/LiberationMono-Regular.ttf",
  "/usr/share/fonts/truetype/liberation/LiberationMono-Regular.ttf",
  "/usr/share/fonts/liberation-mono/LiberationMono-Regular.ttf",
  "/usr/share/fonts/TTF/DejaVuSansMono.ttf",
  "/usr/share/fonts/truetype/dejavu/DejaVuSansMono.ttf"]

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
  let found ← fonts.filterM fun f => (System.FilePath.mk f).pathExists
  let font := found.headD (fonts.headD "")
  -- The platform's dialogs, for files of the document's kind. A dialog starts from a whole path.
  let dialogs : Outside.Dialogs := {
    file := fun saving from_ => do
      let here ← IO.currentDir
      let start := if from_.isEmpty || from_.startsWith "/" then from_ else (here / from_).toString
      Deui.Screen.askFile saving "GID" "gid" start
    answer := Deui.Screen.fileAnswer
    ask := fun question accept => Deui.Screen.ask "Progred" question accept "Cancel" }
  let titled ← IO.mkRef "Progred"
  Deui.Screen.run Editor.app "Progred" font 1000 720 Editor.paper { doc, file, width := 1000, height := 720 }
    (outside := some fun m => do
      -- Quit, asked from the menu or by its key, ends the program.
      if m.quitAsked then IO.Process.exit 0
      let edits ← Outside.edits rt memo functions Outside.Files.onDisk dialogs
        ⟨Deui.Screen.clipboardSet, Deui.Screen.clipboardGet⟩ m
      -- The window's title is the file's name, marked while there are changes that aren't saved: of
      -- the model as these edits leave it, which may be a file just opened or saved to.
      let now := if edits.isEmpty then m else Deui.run Editor.edits edits m
      let title := s!"{if now.dirty then "* " else ""}{(now.file.map Editor.nameOf).getD "untitled"} - Progred"
      if title != (← titled.get) then
        Deui.Screen.setTitle title
        titled.set title
      return edits)
