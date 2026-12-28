import Progred.LeanEquationEdit
import Progred.Writes

namespace Progred.LeanEquationEdit
open Progred

/-- The exact ordered-slot operation used by the structural move exchanges
    only the two existing values; every other key retains its old value. -/
theorem swapSlots_reads (xs : Elements) (p q : Position) (a b : Value) (different : p ≠ q) :
    let moved := (xs.set p trivial b).set q trivial a
    moved.get? p = some b ∧ moved.get? q = some a ∧
      ∀ k, k ≠ p → k ≠ q → moved.get? k = xs.get? k := by
  dsimp
  refine ⟨?_,?_,?_⟩
  · rw [Ordered.get?_set_other _ _ _ _ _ different, Ordered.get?_set_same]
  · exact Ordered.get?_set_same _ _ _ _
  · intro k hp hq
    rw [Ordered.get?_set_other _ _ _ _ _ hq, Ordered.get?_set_other _ _ _ _ _ hp]

/-- Restoring those two values at their original positions, in reverse
    write order, is exactly the original ordered data (not just its print).
    The existing general graph undo theorem lifts the operation to paths. -/
theorem swapSlots_back (xs : Elements) (p q : Position) (a b : Value) (different : p ≠ q)
    (left : xs.get? p = some a) (right : xs.get? q = some b) :
    (((xs.set p trivial b).set q trivial a).set q trivial b).set p trivial a = xs := by
  have stillRight : (xs.set p trivial b).get? q = some b := by
    rw [Ordered.get?_set_other _ _ _ _ _ (Ne.symm different),right]
  rw [Ordered.set_set, Ordered.set_get _ _ _ _ stillRight, Ordered.set_set, Ordered.set_get _ _ _ _ left]

/-- info: 'Progred.LeanEquationEdit.swapSlots_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.LeanEquationEdit.swapSlots_reads

/-- info: 'Progred.LeanEquationEdit.swapSlots_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.LeanEquationEdit.swapSlots_back

/-- Adding a fresh clause and separator to the two new ordered slots leaves
    every previous key's value unchanged. Erasing just the new slots returns
    the exact old list, hence Undo can remove only newly authored material. -/
theorem insertSlots_back (xs : Elements) (p q : Position) (clause gap : Value)
    (different : p ≠ q) (freshP : xs.get? p = none) (freshQ : xs.get? q = none) :
    (((xs.set p trivial clause).set q trivial gap).erase (fun _ _ _ _ => trivial) q).erase
      (fun _ _ _ _ => trivial) p = xs := by
  have stillFresh : (xs.set p trivial clause).get? q = none := by
    rw [Ordered.get?_set_other _ _ _ _ _ (Ne.symm different),freshQ]
  rw [Ordered.erase_set _ _ _ _ _ stillFresh, Ordered.erase_set _ _ _ _ _ freshP]

/-- info: 'Progred.LeanEquationEdit.insertSlots_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.LeanEquationEdit.insertSlots_back

/-- Removing the retired positions in a source splice leaves every
    surviving positioned value exactly as it was. -/
theorem retireSlots_reads (xs : Elements) (retired : List Position) (k : Position)
    (outside : k ∉ retired) :
    (retired.foldl (fun a p => a.erase (fun _ _ _ _ => trivial) p) xs).get? k = xs.get? k := by
  induction retired generalizing xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.mem_cons, not_or] at outside
    simp only [List.foldl_cons]
    rw [ih _ outside.2, Ordered.get?_erase_other _ _ _ _ outside.1]

end Progred.LeanEquationEdit
