/-- A new independent case can be inserted without recreating the existing
    zero and fallback equations. -/
def classify : Nat → Nat
  | 0 => 7
  | _ => 99

theorem classify_zero : classify 0 = 7 := rfl

/-- Inter-case commentary does not have guessed ownership. -/
def commented : Bool → Nat
  | false => 0
  -- The following case has specific commentary.
  | true => 1

#guard classify 0 == 7 && commented true == 1
