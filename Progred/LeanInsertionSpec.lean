/-! Typed intent for the bounded native ordinary Nat declaration pilot.
This dependency-light request has no Lean compiler, source parser, or
editor state. Both the draft card and native direct-Syntax builder use
this same typed value. -/
namespace Progred.LeanInsertion

inductive TailNatBody where
  | numeral (value : Nat)
  | successor (reference : String)
  deriving Inhabited, DecidableEq

/-- Semantic simple ASCII name and a typed body, never a line of source. -/
structure TailNatDeclaration where
  name : String
  body : TailNatBody
  deriving DecidableEq

end Progred.LeanInsertion
