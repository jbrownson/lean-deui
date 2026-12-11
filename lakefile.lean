import Lake
open Lake DSL

package «lean-deui» where
  -- The text's native side opens HarfBuzz with `dlopen`.
  moreLinkArgs := #["-ldl"]

/-- The library: edits, incremental functions, scenes, the column. -/
@[default_target]
lean_lib Deui

/-- The text's native side (native/text.c): how wide text is, and the
outlines it's drawn by, through HarfBuzz, which is opened with `dlopen` when
text is first measured; only its header is needed to build. The two fonts
(assets/) are assembled into it, so they're part of every program. -/
target text.o pkg : System.FilePath := do
  let src ← inputTextFile (pkg.dir / "native" / "text.c")
  let font (name : String) : String := "\"" ++ (pkg.dir / "assets" / name).toString ++ "\""
  buildO (pkg.buildDir / "native" / "text.o") src
    #["-I", (← getLeanIncludeDir).toString,
      s!"-DDEUI_FONT_SANS={font "NotoSans-Regular.ttf"}", s!"-DDEUI_FONT_MONO={font "NotoSansMono-Regular.ttf"}"]
    #["-fPIC", "-O2"] "cc"

extern_lib libtext pkg := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "text") #[← text.o.fetch]

/-- The examples: the to-do list. -/
lean_lib Examples

/-- Plays events through the to-do list. -/
lean_exe todo where
  root := `Examples.TodoPlay

/-- The screen's native side (native/screen.c). SDL3, wgpu-native and ThorVG
are opened with `dlopen` when a window opens; only their headers are needed
to build. -/
target screen.o pkg : System.FilePath := do
  let src ← inputTextFile (pkg.dir / "native" / "screen.c")
  buildO (pkg.buildDir / "native" / "screen.o") src
    #["-I", (← getLeanIncludeDir).toString] #["-fPIC", "-O2"] "cc"

/-- The delimiters the screen draws (native/delim.c). -/
target delim.o pkg : System.FilePath := do
  let src ← inputTextFile (pkg.dir / "native" / "delim.c")
  buildO (pkg.buildDir / "native" / "delim.o") src #[] #["-fPIC", "-O2"] "cc"

target libscreen pkg : System.FilePath := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "screen") #[← screen.o.fetch, ← delim.o.fetch]

/-- The to-do list in a window. -/
lean_exe todo_window where
  root := `Examples.TodoWindow
  moreLinkObjs := #[libscreen]
  moreLinkArgs := #["-ldl"]

/-- The to-do list with 10,000 items, in a window. -/
lean_exe todo_long where
  root := `Examples.TodoLong
  moreLinkObjs := #[libscreen]
  moreLinkArgs := #["-ldl"]

/-- Boxes in a window: forms chosen for its width, in pixels. -/
lean_exe boxes_window where
  root := `Examples.Boxes
  moreLinkObjs := #[libscreen]
  moreLinkArgs := #["-ldl"]

/-- Progred: a projectional editor, on deui. -/
lean_lib Progred

/-- A spike: Lean built as data and run at run time. -/
lean_exe spike where
  root := `Spike.Runtime
  supportInterpreter := true

/-- Reads GID text files and writes them back, to check the two agree. -/
lean_exe gid_round_trip where
  root := `Spike.RoundTrip

/-- Prints GID text files as the editor would show them. -/
lean_exe gid_show where
  root := `Spike.ShowGid

/-- Plays keys through Progred with no window. -/
lean_exe progred_play where
  root := `Spike.Play
  supportInterpreter := true

/-- Progred, in a window. -/
lean_exe progred where
  root := `Progred.Main
  supportInterpreter := true
  moreLinkObjs := #[libscreen]
  moreLinkArgs := #["-ldl"]

/-- Times Progred's projection on files. -/
lean_exe progred_measure where
  root := `Spike.Measure

/-- The forms the view is drawn by, against the ones it was first grown
from: which parts of a file the two draw the same. -/
lean_exe progred_derived where
  root := `Spike.Derived

/-- What the checks of one way of drawing against another share. -/
lean_lib Spike where
  roots := #[`Spike.Selections, `Spike.Script, `Spike.Notebook]

/-- The editor drawn as boxes, tried: in a window, played with none,
against the text in lines, and timed. -/
lean_exe progred_boxes where
  root := `Spike.Boxes
  supportInterpreter := true
  moreLinkObjs := #[libscreen]
  moreLinkArgs := #["-ldl"]

/-- Prints how wide some texts are in each font. -/
lean_exe text_widths where
  root := `Spike.Widths
