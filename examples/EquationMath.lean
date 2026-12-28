/-! Reading a recursive definition and its accompanying law as cases. -/

/-- A sum over a list of natural numbers. -/
def tally : List Nat → Nat
  | [] => 0
  -- Peel one entry, retaining the order of the recursion.
  | x :: xs => x + tally xs

/-- The sum distributes over concatenation. Each case is itself a proof. -/
theorem tally_append : (xs ys : List Nat) → tally (xs ++ ys) = tally xs + tally ys
  | [], ys => by simp [tally]
  | x :: xs, ys => by
    simp [tally, tally_append xs ys, Nat.add_assoc]

/-- A nested lambda arrow belongs to the RHS, not the equation separator. -/
def mapTwice (f : Nat → Nat) : List Nat → List Nat
  | [] => [] | x :: xs => (fun z => f (f z)) x :: mapTwice f xs

#guard tally [1, 2, 3] == 6
