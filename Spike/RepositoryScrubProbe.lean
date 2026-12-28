import Progred.Scrub

open Progred

/-- A small native linked downstream consumer; this also checks that the
C/object/link phases see the GID change, not merely proof elaboration. -/
def main (args : List String) : IO Unit := do
  let expected ← match args with
    | ["original"] => pure true
    | ["edited"] => pure false
    | _ => throw (IO.userError "Expected original or edited")
  let s := Scrub.beginAt [] 0 0 ⟨1, 1⟩ 100 false
  let at3 := (s.travel [⟨3, 0⟩]).dragging
  let at4 := (s.travel [⟨4, 0⟩]).dragging
  unless at3 == expected && at4 do
    throw (IO.userError s!"Unexpected native scrub behavior: at3={at3}, at4={at4}")
  IO.println s!"Native linked scrub consumer: at3={at3}, at4={at4}"
