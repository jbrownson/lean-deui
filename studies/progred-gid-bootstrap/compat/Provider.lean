/-! Ordinary Lean text provider: imported scoped notation and an imported
term macro. This file is NOT converted to GID. -/
namespace BootstrapCompat

def combine (a b : Nat) : Nat := a + 2*b

scoped infixl:65 " <+> " => combine

syntax (name := providerTwice) "providerTwice!" term:max : term
macro_rules
  | `(providerTwice! $x) => `(Nat.add $x $x)

end BootstrapCompat
