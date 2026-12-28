import Progred.LeanNumeric

open Lean Progred.LeanNumeric

private inductive Meaning where
  | natural (value : Nat)
  | scientific (mantissa : Nat) (negative : Bool) (exponent : Nat)
  deriving BEq, Repr

private def recognized (text : String) : Option Meaning :=
  if let some n := natural? text then some (.natural n.value)
  else (scientific? text).map fun n => .scientific n.mantissa n.negativeExponent n.exponent

private def oracle (env : Environment) (text : String) : Option Meaning := do
  let ctx := Parser.mkInputContext text "<numeric-oracle>" (normalizeLineEndings := false)
  let (stx,stop) ← lexAt env ctx 0
  guard (stop == text.rawEndPos)
  if let some n := stx.isNatLit? then return .natural n
  else
    let (n,negative,exponent) ← stx.isScientificLit?
    return .scientific n negative exponent

private def words (alphabet : List Char) : Nat → List (List Char)
  | 0 => [[]]
  | n+1 => alphabet.flatMap fun c => (words alphabet n).map (c :: ·)

private def require (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

def main : IO Unit := do
  let env ← mkEmptyEnvironment
  let alphabet := ['0','1','8','9','x','X','b','B','o','O','e','E','+','-','.','_','a','f']
  let mut count := 0
  let mut accepted := 0
  for n in [:5] do
    for chars in words alphabet n do
      let text := String.ofList chars
      let ours := recognized text
      let real := oracle env text
      require (ours == real) s!"Numeric lexer parity difference on {reprStr text}: ours={reprStr ours}, Lean={reprStr real}"
      count := count+1
      if ours.isSome then accepted := accepted+1
  let good := ["0", "1_000_000", "12345678901234567890", "0xFCFBF8", "0X__fF",
    "0b1010_1010", "0B__1", "0o755", "0O_7", "1.", "1.e2", "1.25", "1.25E+0",
    "12_5e-2", "1_2.3_4E+0_2", "1e-300", "1.00e+300"]
  for text in good do
    require ((recognized text).isSome && recognized text == oracle env text)
      s!"Expected actual Lean-supported numeric form {reprStr text}"
  let bad := ["", "0x", "0x_", "0xGG", "0b102", "0o8", "0_1", "_1", "1_", "1__",
    "1e+", "1E", "1e_2", "1.2.", "1._2", "1.2_", "1 2", "-1", "+1", "1; #eval true"]
  for text in bad do
    require ((recognized text).isNone && (oracle env text).isNone)
      s!"Accepted invalid numeric token {reprStr text}"
  require ((recognized "1e301").isNone && (oracle env "1e301").isSome) "Exponent bound not enforced"
  let limit := String.ofList (List.replicate maxLength '9')
  require ((recognized limit).isSome && (recognized (limit ++ "9")).isNone)
    "Numeric token size bound not enforced"
  let ctx₁ := Parser.mkInputContext "0xA.toUInt32" "<context>" false
  let ctx₂ := Parser.mkInputContext "10.toUInt32" "<context>" false
  require (matchesToken env ctx₁ 0 ⟨3⟩ numLitKind "0xA" &&
    !matchesToken env ctx₂ 0 ⟨2⟩ numLitKind "10")
    "Actual Lean token context failed to catch numeric projection boundary"
  IO.println s!"Exact pinned Lean numeric lexer/typed decoder parity on {count} strings, {accepted} accepted; explicit radix/scientific/separators, bounds and lexical-context checks passed."
