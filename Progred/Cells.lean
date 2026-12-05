import Progred.Writes

/-!
The table of definitions, and its edits: one definition written, written
within or taken away, or all of them at once. And the two ways a document
is written: a value in a slot, and a cell's definition.
-/

namespace Progred.Model

/-- A table of definitions with one written, or taken away. -/
def defined (cells : Std.ExtTreeMap CellId TreeValue) (c : CellId) :
    Option TreeValue → Std.ExtTreeMap CellId TreeValue
  | some t => cells.insert c t
  | none => cells.erase c

/-- Writing one cell's definition leaves every other cell's as it was. -/
theorem defined_other (cells : Std.ExtTreeMap CellId TreeValue) (c : CellId) (t : Option TreeValue) (x : CellId)
    (h : x ≠ c) : (defined cells c t)[x]? = cells[x]? := by
  have ne : compare c x ≠ .eq := fun e => h (Std.LawfulEqCmp.eq_of_compare e).symm
  cases t with
  | some t => simp only [defined, Std.ExtTreeMap.getElem?_insert, ne, ite_false]
  | none => simp only [defined, Std.ExtTreeMap.getElem?_erase, ne, ite_false]

/-- And the cell's own is what was written. -/
theorem defined_self (cells : Std.ExtTreeMap CellId TreeValue) (c : CellId) (t : Option TreeValue) :
    (defined cells c t)[c]? = t := by
  cases t <;> simp [defined]

/-- A table of definitions with one written at steps within it; as it was,
for a cell with no definition. -/
def definedWithin (cells : Std.ExtTreeMap CellId TreeValue) (c : CellId) (s : TreeStep) (rest : TreePath)
    (w : Option Value) : Std.ExtTreeMap CellId TreeValue :=
  match cells[c]? with
  | some t => cells.insert c (t.written s rest w)
  | none => cells

theorem definedWithin_other (cells : Std.ExtTreeMap CellId TreeValue) (c : CellId) (s : TreeStep) (rest : TreePath)
    (w : Option Value) (x : CellId) (h : x ≠ c) : (definedWithin cells c s rest w)[x]? = cells[x]? := by
  have ne : compare c x ≠ .eq := fun e => h (Std.LawfulEqCmp.eq_of_compare e).symm
  simp only [definedWithin]
  split
  · simp only [Std.ExtTreeMap.getElem?_insert, ne, ite_false]
  · rfl

theorem definedWithin_self (cells : Std.ExtTreeMap CellId TreeValue) (c : CellId) (s : TreeStep) (rest : TreePath)
    (w : Option Value) :
    (definedWithin cells c s rest w)[c]? = Option.map (fun t : TreeValue => t.written s rest w) cells[c]? := by
  simp only [definedWithin]
  split
  · next t h => simp [h]
  · next h => simp [h]

/-- A table of definitions' edits: one definition, one written within, or
all. -/
inductive CellsEdit where
  | set (c : CellId) (definition : Option TreeValue)
  | within (c : CellId) (first : TreeStep) (rest : TreePath) (value : Option Value)
  | all (cells : Std.ExtTreeMap CellId TreeValue)

def CellsEdit.apply : CellsEdit → Std.ExtTreeMap CellId TreeValue → Std.ExtTreeMap CellId TreeValue
  | .set c t, cells => defined cells c t
  | .within c s rest w, cells => definedWithin cells c s rest w
  | .all new, _ => new

end Progred.Model

namespace Progred.Document

open Progred.Model

/-- **The document with a slot written**: a value there, or none. At the
root it's the root that's written; within the root or a cell's
definition, the value there is written within (`Value.written`), and a
write that doesn't land leaves the document as it was. -/
def written (d : Document) : Slot → Option Value → Document
  | .root, w => { d with root := w }
  | .within .root s rest, w => { d with root := d.root.map (·.written (s :: rest) w) }
  | .within (.cell c) s rest, w => { d with cells := definedWithin d.cells c s rest w }

/-- **The document with a cell's definition written**: stored data, or
none. -/
def defined (d : Document) (c : CellId) (t : Option TreeValue) : Document :=
  { d with cells := Model.defined d.cells c t }

/-- Whether a write to a slot lands: at the root it does; within, there's
a value the slot is under and the write lands in it. -/
def lands (d : Document) : Slot → Bool
  | .root => true
  | .within start s rest => (d.startValue? start).any (·.lands (s :: rest))

theorem startValue_cell (d : Document) (c : CellId) :
    d.startValue? (.cell c) = d.cells[c]?.map TreeValue.value := by
  simp [startValue?, definition?, Std.ExtTreeMap.get?_eq_getElem?]

/-- **A value set in a slot is the document written there, where the
write lands; and nothing, where it doesn't.** -/
theorem setAt_slot (d : Document) (s : Slot) (v : Value) :
    d.setAt (.slot s) v = if d.lands s then some (d.written s (some v)) else none := by
  obtain ⟨root, cells⟩ := d
  cases s with
  | root => rfl
  | within start s rest =>
    have landed : ∀ r : Value, (r.set (s :: rest) v).isSome = r.lands (s :: rest) :=
      fun r => Value.put_lands (s :: rest) (by simp) r (some v)
    cases start with
    | root =>
      cases root with
      | none => rfl
      | some r =>
        have same := landed r
        cases hs : r.set (s :: rest) v with
        | none =>
          rw [hs] at same
          simp [setAt, lands, startValue?, hs, ← same]
        | some inner =>
          rw [hs] at same
          simp [setAt, lands, written, startValue?, setStart, hs, ← same, Value.written, Value.put]
    | cell c =>
      cases hr : cells[c]? with
      | none => simp [setAt, lands, startValue_cell, hr]
      | some t =>
        have same := landed t.value
        cases hs : t.value.set (s :: rest) v with
        | none =>
          rw [hs] at same
          simp [setAt, lands, startValue_cell, hr, hs, ← same]
        | some inner =>
          rw [hs] at same
          have is : (t.written s rest (some v)).value = inner := by
            simp [TreeValue.written_value, Value.written, Value.put, hs]
          have tree : inner.tree? = some (t.written s rest (some v)) := by
            rw [← is]
            exact TreeValue.tree_value _
          simp [setAt, lands, written, startValue_cell, setStart, definedWithin, hr, hs, ← same, tree]

/-- **And the value in a slot taken away is the document written there
with none.** -/
theorem deleteAt_slot (d : Document) (s : Slot) :
    d.deleteAt (.slot s) = if d.lands s then some (d.written s none) else none := by
  obtain ⟨root, cells⟩ := d
  cases s with
  | root => rfl
  | within start s rest =>
    have landed : ∀ r : Value, (r.without (s :: rest)).isSome = r.lands (s :: rest) :=
      fun r => Value.put_lands (s :: rest) (by simp) r none
    cases start with
    | root =>
      cases root with
      | none => rfl
      | some r =>
        have same := landed r
        cases hs : r.without (s :: rest) with
        | none =>
          rw [hs] at same
          simp [deleteAt, lands, startValue?, hs, ← same]
        | some inner =>
          rw [hs] at same
          simp [deleteAt, lands, written, startValue?, setStart, hs, ← same, Value.written, Value.put]
    | cell c =>
      cases hr : cells[c]? with
      | none => simp [deleteAt, lands, startValue_cell, hr]
      | some t =>
        have same := landed t.value
        cases hs : t.value.without (s :: rest) with
        | none =>
          rw [hs] at same
          simp [deleteAt, lands, startValue_cell, hr, hs, ← same]
        | some inner =>
          rw [hs] at same
          have is : (t.written s rest none).value = inner := by
            simp [TreeValue.written_value, Value.written, Value.put, hs]
          have tree : inner.tree? = some (t.written s rest none) := by
            rw [← is]
            exact TreeValue.tree_value _
          simp [deleteAt, lands, written, startValue_cell, setStart, definedWithin, hr, hs, ← same, tree]

/-- **A write to a slot is taken back by a write**: a document written in
a slot, then written there with what was there, is the document. -/
theorem written_back (d : Document) (s : Slot) (w : Option Value) :
    (d.written s w).written s (d.held s) = d := by
  obtain ⟨root, cells⟩ := d
  cases s with
  | root => rfl
  | within start s rest =>
    cases start with
    | root =>
      cases root with
      | none => rfl
      | some r => simp [written, held, startValue?, Value.written_back]
    | cell c =>
      simp only [written, held, startValue_cell]
      congr 1
      refine Std.ExtTreeMap.ext_getElem? fun x => ?_
      by_cases e : x = c
      · subst e
        rw [definedWithin_self, definedWithin_self]
        cases cells[x]? with
        | none => rfl
        | some t =>
          simp only [Option.map_some, Option.bind_some, Option.some.injEq]
          apply TreeValue.value_inj
          rw [TreeValue.written_value, TreeValue.written_value]
          exact Value.written_back (s :: rest) t.value w
      · rw [definedWithin_other _ _ _ _ _ _ e, definedWithin_other _ _ _ _ _ _ e]

/-- **A write made twice in a slot is the second write.** -/
theorem written_written (d : Document) (s : Slot) (a b : Option Value) :
    (d.written s a).written s b = d.written s b := by
  obtain ⟨root, cells⟩ := d
  cases s with
  | root => rfl
  | within start s rest =>
    cases start with
    | root =>
      cases root with
      | none => rfl
      | some r => simp [written, Value.written_written (s :: rest) (by simp)]
    | cell c =>
      simp only [written]
      congr 1
      refine Std.ExtTreeMap.ext_getElem? fun x => ?_
      by_cases e : x = c
      · subst e
        rw [definedWithin_self, definedWithin_self, definedWithin_self]
        cases cells[x]? with
        | none => rfl
        | some t =>
          simp only [Option.map_some, Option.some.injEq]
          apply TreeValue.value_inj
          rw [TreeValue.written_value, TreeValue.written_value, TreeValue.written_value]
          exact Value.written_written (s :: rest) (by simp) t.value a b
      · rw [definedWithin_other _ _ _ _ _ _ e, definedWithin_other _ _ _ _ _ _ e, definedWithin_other _ _ _ _ _ _ e]

/-- **A definition written is taken back by writing what was there.** -/
theorem defined_back (d : Document) (c : CellId) (t : Option TreeValue) :
    (d.defined c t).defined c d.cells[c]? = d := by
  obtain ⟨root, cells⟩ := d
  simp only [defined]
  congr 1
  refine Std.ExtTreeMap.ext_getElem? fun x => ?_
  by_cases e : x = c
  · subst e
    rw [defined_self]
  · rw [defined_other _ _ _ _ e, defined_other _ _ _ _ e]

/-- **A definition written twice is the second.** -/
theorem defined_defined (d : Document) (c : CellId) (a b : Option TreeValue) :
    (d.defined c a).defined c b = d.defined c b := by
  obtain ⟨root, cells⟩ := d
  simp only [defined]
  congr 1
  refine Std.ExtTreeMap.ext_getElem? fun x => ?_
  by_cases e : x = c
  · subst e
    rw [defined_self, defined_self]
  · rw [defined_other _ _ _ _ e, defined_other _ _ _ _ e, defined_other _ _ _ _ e]

theorem at_none (d : Document) (path : Path) : at?.go d none path = none := by cases path <;> simp [at?.go]

/-- The value along two paths, one after the other, is the value along the
second from the value along the first. -/
theorem at_append (d : Document) (a b : Path) : ∀ v, at?.go d v (a ++ b) = at?.go d (at?.go d v a) b := by
  induction a with
  | nil => intro v; rfl
  | cons s rest ih =>
    intro v
    cases v with
    | none => simp [at_none]
    | some v => cases v <;> cases s <;> simp [at?.go, ih]

/-- Along steps within a value, a path leads where the steps do. -/
theorem at_inner (d : Document) (steps : TreePath) :
    ∀ v, at?.go d v (steps.map TreeStep.step) = v.bind (·.at? steps) := by
  induction steps with
  | nil => intro v; cases v <;> rfl
  | cons s rest ih =>
    intro v
    cases v with
    | none => simp [at_none]
    | some v =>
      cases v <;> cases s <;>
        simp [at?.go, ih, Value.at?, Value.pathStep?, Step.tree?]

/-- **The value at the place a path leads to is the value the path leads
to.** So a write made at that place is a write of what the path shows. -/
theorem place_value (d : Document) (path : Path) (p : Place) (h : d.place? path = some p) :
    d.valueAt p = d.at? path := by
  have whole := split_path path
  simp only [place?] at h
  rcases hs : split path with ⟨_ | toCell, steps⟩
  · rw [hs] at h whole
    simp only at whole
    cases steps with
    | nil =>
      simp only [Option.some.injEq] at h
      subst h
      rw [whole]
      rfl
    | cons s rest =>
      simp only [Option.some.injEq] at h
      subst h
      rw [whole]
      exact (at_inner d (s :: rest) d.root).symm
  · rw [hs] at h whole
    simp only at h whole
    cases hc : d.at? toCell with
    | none => rw [hc] at h; cases steps <;> cases h
    | some v =>
      rw [hc] at h
      have to : at?.go d d.root toCell = some v := hc
      cases v with
      | cell c =>
        cases steps with
        | nil =>
          simp only [Option.some.injEq] at h
          subst h
          rw [whole]
          show _ = at?.go d d.root (toCell ++ [.follow])
          rw [at_append, to]
          rfl
        | cons s rest =>
          simp only [Option.some.injEq] at h
          subst h
          rw [whole]
          show _ = at?.go d d.root (toCell ++ .follow :: (s :: rest).map TreeStep.step)
          rw [at_append, to]
          exact (at_inner d (s :: rest) (d.definition? c)).symm
      | _ => cases steps <;> cases h

end Progred.Document
