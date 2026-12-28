/-- Independent mathematical cases. Their order should be editable as
    structure without replacing their patterns, terms or source identities. -/
def bitCode : Bool → Nat
  | false => 0
  | true => 1

theorem bitCode_true : bitCode true = 1 := rfl
theorem bitCode_false : bitCode false = 0 := rfl

/-- This is deliberately order-sensitive: moving the catch-all first
    would hide the zero equation and invalidate the law below. -/
def classifier : Nat → Nat
  | 0 => 7
  | _ => 9

theorem classifier_zero : classifier 0 = 7 := rfl

/-- Comment ownership between equations is intentionally not inferred. -/
def commented : Bool → Nat
  | false => 0
  -- The next case has specific commentary.
  | true => 1

#guard bitCode true == 1 && classifier 0 == 7 && commented true == 1
