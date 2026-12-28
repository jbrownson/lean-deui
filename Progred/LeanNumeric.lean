import Lean

/-!
The editor preserves a numeric token's exact original spelling. These
bounded pure validators recognize the pinned Lean lexer's ordinary
numLitKind and scientificLitKind forms, and obtain semantic values from
Lean's own Syntax decoders (not arithmetic or normalization invented by
the editor). The lexer oracle below also verifies the actual token span
in its source context, without a term or command parse.
-/

open Lean
namespace Progred.LeanNumeric

inductive Radix where
  | binary | octal | decimal | hexadecimal
  deriving BEq, DecidableEq, Repr, Inhabited

private def decimalDigit : Char → Bool := fun c => '0' ≤ c && c ≤ '9'
private def hexDigit (c : Char) : Bool :=
  decimalDigit c || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

private def Radix.digit : Radix → Char → Bool
  | .binary => fun c => c == '0' || c == '1'
  | .octal => fun c => '0' ≤ c && c ≤ '7'
  | .decimal => decimalDigit
  | .hexadecimal => hexDigit

/-- Pinned takeDigitsFn permits repeated and even initial underscores in
a based numeral's digits, but requires a final digit. Decimal mantissas,
fractions and exponents must themselves begin with a decimal digit. -/
private def digits (accept : Char → Bool) (xs : List Char) (first : Bool) : Bool :=
  xs.getLast?.any accept &&
    (!first || xs.head?.any accept) &&
    xs.all (fun c => c == '_' || accept c)

def maxLength := 128
def maxExponent := 300

structure NaturalToken where
  radix : Radix
  value : Nat
  deriving BEq, DecidableEq, Repr

private def naturalRadix? (s : String) : Option Radix := do
  guard (s.length ≤ maxLength)
  let (radix, body, first) := match s.toList with
    | '0' :: x :: rest =>
      if x == 'x' || x == 'X' then (Radix.hexadecimal, rest, false)
      else if x == 'b' || x == 'B' then (Radix.binary, rest, false)
      else if x == 'o' || x == 'O' then (Radix.octal, rest, false)
      else (Radix.decimal,s.toList,true)
    | xs => (Radix.decimal,xs,true)
  guard (digits radix.digit body first)
  return radix

def natural? (s : String) : Option NaturalToken := do
  let radix ← naturalRadix? s
  let n ← Syntax.decodeNatLitVal? s
  return ⟨radix,n⟩

/-- The semantic value of every admitted natural lexeme is precisely the
actual Lean Syntax decoder's value. The lexical shape merely guards
strings the decoder alone permissively accepts, such as empty radix
digits or trailing underscores. -/
theorem natural_leanValue (s : String) (token : NaturalToken)
    (h : natural? s = some token) : Syntax.decodeNatLitVal? s = some token.value := by
  unfold natural? at h
  cases hr : naturalRadix? s with
  | none => simp [hr] at h
  | some r =>
    simp only [hr] at h
    cases hv : Syntax.decodeNatLitVal? s with
    | none => simp [hv] at h
    | some n =>
      simp only [hv] at h
      cases h
      rfl

structure ScientificToken where
  mantissa : Nat
  negativeExponent : Bool
  exponent : Nat
  deriving BEq, DecidableEq, Repr

private def scientificShape? (s : String) : Option Unit := do
  guard (s.length ≤ maxLength)
  let (mantissa,expPart) := s.toList.span (fun c => c != 'e' && c != 'E')
  let (whole,fracPart) := mantissa.span (· != '.')
  guard (digits decimalDigit whole true)
  if let '.' :: fraction := fracPart then
    -- Lean permits the bare decimal point, including 1. and 1.e2.
    guard (fraction.isEmpty || digits decimalDigit fraction true)
  else guard fracPart.isEmpty
  if let _ :: exponent := expPart then
    let body := if exponent.head?.any (fun c => c == '-' || c == '+') then exponent.drop 1 else exponent
    guard (digits decimalDigit body true)
    let magnitude ← (String.ofList (body.filter (· != '_'))).toNat?
    guard (magnitude ≤ maxExponent)
  else guard (!fracPart.isEmpty)
  return ()

def scientific? (s : String) : Option ScientificToken := do
  scientificShape? s
  let (mantissa, negative, exponent) ← Syntax.decodeScientificLitVal? s
  return ⟨mantissa,negative,exponent⟩

theorem scientific_leanValue (s : String) (token : ScientificToken)
    (h : scientific? s = some token) :
    Syntax.decodeScientificLitVal? s = some (token.mantissa, token.negativeExponent, token.exponent) := by
  unfold scientific? at h
  cases hs : scientificShape? s with
  | none => simp [hs] at h
  | some u =>
    simp only [hs] at h
    cases hv : Syntax.decodeScientificLitVal? s with
    | none => simp [hv] at h
    | some p =>
      obtain ⟨n,negative,exponent⟩ := p
      simp only [hv] at h
      cases h
      rfl

/-- Run Lean's real single-number lexer at a given byte position. Return
its actual Syntax and consumed byte boundary. This is not a term or
command parser; numberFnAux does not execute source or consult syntax
extensions. The caller constructs the InputContext once for a module. -/
def lexAt (env : Environment) (ctx : Parser.InputContext)
    (start : String.Pos.Raw) : Option (Syntax × String.Pos.Raw) := do
  let s := ((Parser.numberFnAux false).run ctx {env,options := {}} (Parser.getTokenTable env)
    ((Parser.mkParserState ctx.inputString).setPos start))
  guard (s.allErrors.isEmpty && s.stxStack.size == 1)
  return (s.stxStack.back,s.pos)

def matchesToken (env : Environment) (ctx : Parser.InputContext)
    (start stop : String.Pos.Raw) (kind : SyntaxNodeKind) (spelling : String) : Bool :=
  (lexAt env ctx start).any fun (stx,endPos) =>
    endPos == stop && Syntax.isLit? kind stx == some spelling

end Progred.LeanNumeric
