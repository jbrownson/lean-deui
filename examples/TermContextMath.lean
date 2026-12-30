/-- A real mathematical dependency with a local parameter. -/
def area (n : Nat) : Nat := n + 2
theorem area_three : area 3 = 5 := rfl

/-- A dependent binder and its ordinary term use. -/
def keep (n : Nat) (v : Fin (n + 1)) : Fin (n + 1) := v
theorem keep_value (n : Nat) (v : Fin (n + 1)) : keep n v = v := rfl

/- A local binder really shadows a section variable with the same name. -/
section
variable (x : Nat)
def localShadow (x : Nat) : Nat := x
end

/- Two declaration names spell the same, but the compiler resolves the
inner occurrence to a different stored declaration. -/
namespace Outer
def shared : Nat := 1
namespace Inner
def shared : Nat := 2
def chosen : Nat := shared
end Inner
end Outer

def importedType : Type := Nat
