import Deui.Field
import Progred.LeanInsertionSpec

/-! A transient typed append form. Only the name and one current body
field exist as draft state; the actual source graph changes only when
the native checked builder returns an atomic transaction. -/
namespace Progred

inductive AppendNatMode where
  | number
  | successor
  deriving DecidableEq, Inhabited

inductive AppendNatField where
  | name
  | body
  deriving DecidableEq, Inhabited

structure AppendNatDraft where
  name : Deui.Field := .of ""
  body : Deui.Field := .of "0"
  mode : AppendNatMode := .number
  active : AppendNatField := .name
  problem : Option String := none
  deriving DecidableEq

namespace AppendNatDraft

def field (d : AppendNatDraft) : Deui.Field :=
  match d.active with
  | .name => d.name
  | .body => d.body

def withField (d : AppendNatDraft) (f : Deui.Field) : AppendNatDraft :=
  let problem := if d.field.text == f.text then d.problem else none
  match d.active with
  | .name => { d with name := f, problem }
  | .body => { d with body := f, problem }

def chooseField (d : AppendNatDraft) (f : AppendNatField) : AppendNatDraft :=
  { d with active := f }

def otherField (d : AppendNatDraft) : AppendNatDraft :=
  d.chooseField (if d.active == .name then .body else .name)

def chooseMode (d : AppendNatDraft) (mode : AppendNatMode) : AppendNatDraft :=
  if d.mode == mode then { d with active := .body }
  else { d with mode, body := .of (if mode == .number then "0" else ""), active := .body, problem := none }

/-- Only a natural input or a semantic reference name. No Lean expression
or source-line parser is invoked by the editor. The native builder checks
identifiers, scope, the actual reference type, and the candidate module. -/
def request (d : AppendNatDraft) : Except String LeanInsertion.TailNatDeclaration := do
  if d.name.text.isEmpty then throw "Enter a semantic declaration name"
  let body ← match d.mode with
    | .number => do
      if d.body.text.isEmpty || d.body.text.length > 18 || !(d.body.text.toList.all Char.isDigit) then
        throw "Enter 1–18 decimal digits for a Nat"
      let some n := d.body.text.toNat? | throw "Invalid Nat value"
      pure (LeanInsertion.TailNatBody.numeral n)
    | .successor =>
      if d.body.text.isEmpty then throw "Enter an existing simple Nat name"
      else pure (.successor d.body.text)
  return ⟨d.name.text, body⟩

end AppendNatDraft
end Progred
