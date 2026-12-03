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
  -- The file's name is in the menu bar, where it's kept true as files are opened and saved to.
  Deui.Screen.run Editor.app "Progred" font 1000 720 Editor.paper { doc, file, width := 1000, height := 720 }
    (outside := some fun m => do
      -- Quit, asked from the menu or by its key, ends the program.
      if m.quitAsked then IO.Process.exit 0
      Outside.edits rt memo functions Outside.Files.onDisk ⟨Deui.Screen.clipboardSet, Deui.Screen.clipboardGet⟩ m)
