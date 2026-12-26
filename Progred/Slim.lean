import Progred.Builtin

/-!
Read-only notation choices for the Slim projection. The graph holds the
operator's cell and named argument slots; spacing, punctuation and
parentheses belong to the view. No decision here changes evaluation or
requires making textual code and parsing it again.

Binding powers below reflect Lean's arithmetic, Boolean and function
notation. Equal powers are handled conservatively: elide grouping only
on the operator's own associative *parse* side, never because arithmetic
happens to be associative for some types (Float addition is not).
-/

namespace Progred.Slim

inductive Associativity where
  | left | right | none
  deriving DecidableEq, Inhabited

structure Operator where
  glyph : String
  power : Nat
  associativity : Associativity
  deriving DecidableEq, Inhabited

def Operator.ofName : String → Option Operator
  | "add" => some ⟨"+", 65, .left⟩
  | "subtract" => some ⟨"−", 65, .left⟩
  | "multiply" => some ⟨"*", 70, .left⟩
  | "divide" => some ⟨"/", 70, .left⟩
  | "remainder" => some ⟨"%", 70, .left⟩
  | "equals" => some ⟨"==", 50, .none⟩
  | "less" => some ⟨"<", 50, .none⟩
  | "greater" => some ⟨">", 50, .none⟩
  | "lessOrEqual" => some ⟨"≤", 50, .none⟩
  | "and" => some ⟨"&&", 35, .left⟩
  | "or" => some ⟨"||", 30, .left⟩
  | "append" => some ⟨"++", 65, .left⟩
  | "Function" => some ⟨"→", 25, .right⟩
  | _ => none

/-- The data-last list functions may read as a chain when their input is
itself computed. This is syntax-directed and does not rewrite the graph. -/
def shouldPipe (f : Builtin.Function) (call : Value) : Bool :=
  ["map", "filter", "fold"].contains f.name &&
    f.params.all (fun (p, _) => (call.field? p).isSome) &&
    (f.params.getLast?.bind fun (p, _) => call.field? p).any (·.kind? == some Kinds.call)

def pipeline : Operator := ⟨"|>", 1, .left⟩

def Operator.ofCell (c : CellId) : Option Operator :=
  (Builtin.function? c).bind (ofName ·.name)

inductive TermClass where
  | atom
  | application
  | prefix (power : Nat)
  | infix (op : Operator)
  | block
  deriving DecidableEq, Inhabited

def TermClass.power : TermClass → Nat
  | .atom => 1025
  | .application => 1024
  | .prefix power => power
  | .infix op => op.power
  | .block => 0

/-- Binding power uses only the value's own syntax and fixed built-in
identities. A user-defined function is an application. Looking into a
referenced definition would make grouping depend on expansion state,
which is not the meaning of a reference. -/
def termClass (v : Value) : TermClass :=
  if v.kind? == some Kinds.lambda || v.kind? == some Kinds.let_ then .block
  else if v.kind? == some Kinds.call then
    match v.field? Kinds.function with
    | some (.cell c) =>
      match Builtin.function? c with
      | some fn =>
        if fn.name == "if" then .block
        else if fn.name == "not" then .prefix 40
        else if fn.name == "neg" then .prefix 75
        else if shouldPipe fn v then .infix pipeline
        else match Operator.ofName fn.name with
          | some op => .infix op
          | none => if fn.params.isEmpty then .atom else .application
      | none => .application
    | _ => .application
  else if (v.f64?).any (fun x => x.toBits.toNat / 2^63 == 1) then .prefix 75
  else .atom

inductive Side where
  | left | right
  deriving DecidableEq, Inhabited

/-- Parentheses retain a stored operand's exact grouping. In particular
the right argument of a left-associative operation is grouped even when
the operator is addition: reassociating Float arithmetic is unsound. -/
def infixParens (op : Operator) (side : Side) (child : TermClass) : Bool :=
  if child.power < op.power then true
  else if child.power > op.power then false
  else
    match child with
    | .infix other =>
      other != op ||
        !((side == .left && op.associativity == .left) ||
          (side == .right && op.associativity == .right))
    | _ => true

def applicationParens (child : TermClass) : Bool :=
  child.power < TermClass.atom.power

def prefixParens (power : Nat) (child : TermClass) : Bool :=
  child.power ≤ power

/-- An operator never absorbs a weaker operand into a different expression. -/
theorem weaker_grouped (parent : Operator) (side : Side) (child : TermClass)
    (h : child.power < parent.power) : infixParens parent side child = true := by
  simp [infixParens, h]

/-- The ungrouped side of a left-associative operator is its left side,
not the right; this preserves the actual syntax tree, not an algebraic law. -/
theorem left_associated (op : Operator) (left : op.associativity = .left) :
    infixParens op .left (.infix op) = false ∧
    infixParens op .right (.infix op) = true := by
  simp [infixParens, TermClass.power, left]

/-- Right-associative arrows reverse the rule. -/
theorem right_associated (op : Operator) (right : op.associativity = .right) :
    infixParens op .left (.infix op) = true ∧
    infixParens op .right (.infix op) = false := by
  simp [infixParens, TermClass.power, right]

/-- A conservative Lean-style identifier display. Names are still exact
GID names; quotation belongs to the presentation. Non-ASCII letters and
subscripts are kept without forced transliteration. -/
def needsQuotes (name : String) : Bool :=
  let chars := name.toList
  !chars.isEmpty &&
    (["def", "fun", "let", "in", "if", "then", "else", "where", "match", "with", "by", "do",
      "theorem", "lemma", "opaque", "structure", "inductive", "namespace", "end", "open", "have",
      "forall", "import", "example", "mutual", "instance", "class", "return"].contains name ||
      (chars.head?.any Char.isDigit) ||
      chars.any fun c => c.isWhitespace ||
        !(c.isAlphanum || c == '_' || c == '\'' || c == '.' ||
          (c.toNat >= 0x80 && c != '«' && c != '»')))

end Progred.Slim
