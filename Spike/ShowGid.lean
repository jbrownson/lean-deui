import Spike.Shown

/-! Prints GID text files as the editor draws them, as plain text:
`gid_show [width] files`. -/

open Progred Deui

def main (args : List String) : IO Unit := do
  let (width, paths) := match args with
    | first :: rest => match first.toNat? with
      | some w => (w, rest)
      | none => (1000, args)
    | [] => (1000, [])
  for path in paths do
    match ← GidText.parse (← IO.FS.readFile path) with
    | .error e => IO.println s!"{path}: {e}"
    | .ok doc =>
      let w : Boxed.Window := { m := { doc }, d := ⟨1, 1⟩, width := .ofDevice width, height := .ofDevice 720 }
      let pieces := w.page.pieces
      let lines := pieces.flatMap fun piece => plainOf piece.fitted.placed
      let occs := pieces.foldl (fun n piece => n + piece.fitted.occs.length) 0
      IO.println s!"== {path}: {lines.length} lines in {pieces.length} parts, {occs} occurrences, {w.page.height.count} pixels high"
      for line in lines do IO.println line
