/-- A real mathematical dependency with a local parameter. -/
def area (n : Nat) : Nat := n + 2
theorem area_three : area 3 = 5 := rfl

/-- A dependent binder and its ordinary term use. -/
def keep (n : Nat) (v : Fin (n + 1)) : Fin (n + 1) := v
theorem keep_value (n : Nat) (v : Fin (n + 1)) : keep n v = v := rfl
