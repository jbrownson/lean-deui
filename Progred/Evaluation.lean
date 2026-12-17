import Lean
import Deui.Change

/-!
# Reusing Lean answers

Commands and terms are syntax, including node positions. Keep Lean's
raw answers. Names in diagnostics and the paths of nodes belong to the
current document, even when an answer comes from an earlier one.
-/

namespace Progred.Evaluation

open Lean Deui

local instance : DecidableEq Substring.Raw := fun a b => by
  cases a; cases b; simp; infer_instance

local instance : DecidableEq SourceInfo := fun a b => by
  cases a <;> cases b
  case original.original a b c d e f g h =>
    exact decidable_of_iff ((a, b, c, d) = (e, f, g, h)) (by constructor <;> intro eq <;> cases eq <;> rfl)
  case synthetic.synthetic a b c d e f =>
    exact decidable_of_iff ((a, b, c) = (d, e, f)) (by constructor <;> intro eq <;> cases eq <;> rfl)
  case none.none => exact isTrue rfl
  all_goals exact isFalse (by intro h; cases h)

local instance : DecidableEq Syntax.Preresolved := fun a b => by
  cases a <;> cases b
  case namespace.namespace a b =>
    exact decidable_of_iff (a = b) (by constructor <;> intro eq <;> cases eq <;> rfl)
  case decl.decl a b c d =>
    exact decidable_of_iff ((a, b) = (c, d)) (by constructor <;> intro eq <;> cases eq <;> rfl)
  all_goals exact isFalse (by intro h; cases h)

private def sameSyntax (a b : Syntax) : Decidable (a = b) := by
  cases a <;> cases b
  case missing.missing => exact isTrue rfl
  case atom.atom => simp only [Syntax.atom.injEq]; infer_instance
  case ident.ident => simp only [Syntax.ident.injEq]; infer_instance
  case node.node ai ak as bi bk bs =>
    simp only [Syntax.node.injEq]
    letI : Decidable (as = bs) := by
      by_cases hs : as.size = bs.size
      · letI : ∀ i : Fin as.size, Decidable (as[i] = bs[i.val]'(hs ▸ i.isLt)) :=
          fun i => sameSyntax _ _
        by_cases h : ∀ i : Fin as.size, as[i] = bs[i.val]'(hs ▸ i.isLt)
        · exact isTrue (Array.ext hs fun i hi _ => h ⟨i, hi⟩)
        · exact isFalse (fun e => h (by subst bs; intro; rfl))
      · exact isFalse (fun e => hs (congrArg Array.size e))
    infer_instance
  all_goals exact isFalse (by intro h; cases h)
termination_by sizeOf a
decreasing_by all_goals simp; have h := Array.sizeOf_getElem _ i.val i.isLt; omega

local instance : DecidableEq Syntax := sameSyntax

/-- The entire input to an evaluation or a function projection. -/
structure Request where
  commands : Array Syntax
  term : Syntax
  deriving DecidableEq

variable {α : Type}

/-- A pass adds one request at a time. At its end only the most recent
pass is kept. The same edits describe the list of answers. -/
inductive Edit (α : Type) where
  | add (x : α)
  | keep (count : Nat)

def edits (α : Type) : EditStructure :=
  ⟨List α, Edit α, fun e xs => match e with
    | .add x => x :: xs
    | .keep n => xs.take n⟩

abbrev Answers (α : Type) := List (Request × α)

/-- Ask the runtime only when no identical request has an answer. -/
def ask {m : Type → Type} [Monad m] (run : Request → m α) (known : Answers α)
    (q : Request) : m (α × Answers α) := do
  let a ← match known.find? (fun x => decide (x.1 = q)) with
    | some (_, a) => pure a
    | none => run q
  return (a, (q, a) :: known)

/-- Drop answers from the preceding pass. -/
def keep (known : Answers α) (n : Nat) : Answers α := known.take n

/-- The reference computation runs every request afresh. The derivative
uses the same lookup as the interactive and headless editors. -/
def answers (run : Request → α) : Cached (edits Request) (edits α) where
  Cache := Answers α
  f qs := (qs.map run, qs.map fun q => (q, run q))
  df known edit := match edit with
    | .add q =>
      let (a, next) := ask (m := Id) run known q
      (.add a, next)
    | .keep n => (.keep n, keep known n)

/-- For any fixed evaluator, reusing answers and dropping old ones
gives exactly the answers and cache of a fresh pass. This assumes the
runtime gives the same answer to the same syntax in the same environment. -/
theorem answers_ok (run : Request → α) : (answers run).ok := by
  intro qs edit
  change List Request at qs
  change Edit Request at edit
  cases edit with
  | keep n => simp [answers, edits, keep, List.map_take]
  | add q =>
    have one : ask (m := Id) run (qs.map fun x => (x, run x)) q =
        (run q, (q, run q) :: qs.map fun x => (x, run x)) := by
      unfold ask
      cases h : (qs.map fun x => (x, run x)).find? (fun x => decide (x.1 = q)) with
      | none => rfl
      | some hit =>
        have eq := List.find?_some h
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
        simp at eq
        subst r
        rfl
    simp [answers, edits, one]

end Progred.Evaluation
