/-- The selected let value can change shape while the rest of the term and
    theorem retain exactly their original graph identity. -/
def total (n : Nat) : Nat :=
  let x := n + 1
  x + 2

theorem total_eq (n : Nat) : total n = n + 3 := rfl

def base : Nat := 6
theorem base_eq : base = 6 := rfl

def noCommentGuess (n : Nat) : Nat :=
  let x := n /- owned note -/ + 1
  x + 2
