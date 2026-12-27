import BootstrapCompat.Provider

open scoped BootstrapCompat
namespace BootstrapCompat.Consumer

-- Local syntax introduced by a preceding command, expanding through both
-- the imported macro and imported scoped infix.
syntax (name := consumerBoost) "consumerBoost!" term:max : term
macro_rules
  | `(consumerBoost! $x) => `((providerTwice! $x) <+> 3)

def input : Nat := 7
def score : Nat := consumerBoost! input
def directNotation : Nat := input <+> 4

theorem score_law : score = (input + input) + 2*3 := rfl
theorem notation_law : directNotation = input + 2*4 := rfl

end BootstrapCompat.Consumer
