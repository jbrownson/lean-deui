import Deui.Font

/-! Prints how wide some texts are in each font: a check that text is
measured. -/

open Deui

def main (args : List String) : IO Unit := do
  let texts := if args.isEmpty then ["File", "Edit", "iiii", "mmmm", "AV", "A", "V", "→", "x → y", "0x1100", "", " "] else args
  for t in texts do
    IO.println s!"{repr t}: sans {Font.sans.width 15 t}, mono {Font.mono.width 15 t}"
