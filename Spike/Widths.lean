import Deui.Font
import Deui.Breaks

/-! Prints how wide some texts are in each font, where carets stand in
them, and where their words are: a check of what's asked of HarfBuzz and
ICU. -/

open Deui

def main (args : List String) : IO Unit := do
  let texts := if args.isEmpty then ["File", "Edit", "iiii", "mmmm", "AV", "A", "V", "→", "x → y", "0x1100", "", " "] else args
  IO.println s!"height at 15: sans {Font.sans.height 15}, mono {Font.mono.height 15}"
  for t in texts do
    IO.println s!"{repr t}: sans {Font.sans.width 15 t}, mono {Font.mono.width 15 t}"
  let texts := if args.isEmpty then
      ["", "office fit", "hello, wide world", "cafe\u0301 au lait", "a👨‍👩‍👧b", "x → y", "don't stop", "3.14 * r2"]
    else args
  for t in texts do
    IO.println s!"{repr t}: {t.length} characters, stops {Breaks.stops t}, words {Breaks.words t}"
    IO.println s!"  carets {Font.sans.carets 15 t}, width {Font.sans.width 15 t}"
    IO.println s!"  from 2: back {Breaks.prev t 2}, on {Breaks.next t 2}, word back {Breaks.wordStart t 2}, word on {Breaks.wordEnd t 2}, word at {Breaks.wordAt t 2}"
