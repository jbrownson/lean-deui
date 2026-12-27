import Deui.Font
import Deui.Breaks
import Deui.Screen

open Deui

@[extern "deui_screen_check_dependencies"]
private opaque checkDependencies : IO Unit

private def check (condition : Bool) (why : String) : IO Unit :=
  unless condition do throw (IO.userError why)

def main (args : List String) : IO Unit := do
  Screen.checkNativeEntry
  IO.println (← Screen.nativeEntryReport)
  checkDependencies
  -- These exercise the real embedded fonts, HarfBuzz and ICU, not mocks.
  let text := "office AV"
  let w := Font.sans.width 24 text
  let carets := Font.sans.carets 24 text
  check (w > 0 && carets.size == text.length + 1 && carets.back? == some w) "Text width/caret mismatch"
  check (Breaks.stops "cafe\u0301" == [0, 1, 2, 3, 5]) "Combining accent split"
  check (Breaks.stops "a👨‍👩‍👧b" == [0, 1, 6, 7]) "Emoji grapheme split"
  IO.println s!"Native dependencies, fonts, HarfBuzz and ICU verified (width {w})"
  if args == ["--window"] then
    -- Optional manual GPU gate: actually draw and close twice, which
    -- exercises the same screen/Metal view lifetime on re-open.
    for _ in [0,1] do
      let w ← Screen.Window.open "Progred native check" 240 160 false
      try
        w.draw 0x203040
        let (px, py) ← w.size
        check (px.count > 0 && py.count > 0) "Empty drawable"
      finally w.close
    IO.println "Native GPU window opened, frame requested and closed twice"
