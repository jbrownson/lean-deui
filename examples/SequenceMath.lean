/-- Parameters form a genuine ordered telescope; the lets remain
    ordinary Lean and the original equation is checked by Lean. -/
def scaled (left right : Nat) (scale : Nat) (offset : Nat) : Nat :=
  let subtotal := left + right
  let weighted := subtotal * scale;
  weighted + offset

theorem scaled_example : scaled 2 3 2 1 = 11 := rfl

/-- Pattern failure and the subsequent successful computation are
    different parser regions, even in the same do item. -/
def staged (n : Nat) : Option Nat := do
  let doubled := n * 2
  -- The next bind may fail; keep this comment beside the operation.
  let some extra ← some (some 3) | return 0
  if n = 0 then
    return 5
  else
    return (doubled + extra)

theorem staged_example : staged 2 = some 7 := rfl

/-- Explicit bracketed syntax stays available in the ordinary view. -/
def bracketed : Option Nat := do { let x := 1; return x }
