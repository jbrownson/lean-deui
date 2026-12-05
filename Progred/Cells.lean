import Progred.Writes

/-!
The table of definitions, and its edits: one definition written, written
within or taken away, or all of them at once. And a document written at a
location, the root or a cell's definition and steps within it: what every
change to a document but a whole new one is.
-/

namespace Progred.Model

/-- A table of definitions with one written, or taken away. -/
def defined (cells : Std.ExtTreeMap CellId Value) (c : CellId) : Option Value → Std.ExtTreeMap CellId Value
  | some v => cells.insert c v
  | none => cells.erase c

/-- Writing one cell's definition leaves every other cell's as it was. -/
theorem defined_other (cells : Std.ExtTreeMap CellId Value) (c : CellId) (v : Option Value) (x : CellId)
    (h : x ≠ c) : (defined cells c v)[x]? = cells[x]? := by
  have ne : compare c x ≠ .eq := fun e => h (Std.LawfulEqCmp.eq_of_compare e).symm
  cases v with
  | some v => simp only [defined, Std.ExtTreeMap.getElem?_insert, ne, ite_false]
  | none => simp only [defined, Std.ExtTreeMap.getElem?_erase, ne, ite_false]

/-- And the cell's own is what was written. -/
theorem defined_self (cells : Std.ExtTreeMap CellId Value) (c : CellId) (v : Option Value) :
    (defined cells c v)[c]? = v := by
  cases v <;> simp [defined]

/-- A table of definitions with one written at steps within it; as it was,
for a cell with no definition. -/
def definedWithin (cells : Std.ExtTreeMap CellId Value) (c : CellId) (steps : List Inner) (w : Option Value) :
    Std.ExtTreeMap CellId Value :=
  match cells[c]? with
  | some v => cells.insert c (v.written steps w)
  | none => cells

theorem definedWithin_other (cells : Std.ExtTreeMap CellId Value) (c : CellId) (steps : List Inner)
    (w : Option Value) (x : CellId) (h : x ≠ c) : (definedWithin cells c steps w)[x]? = cells[x]? := by
  have ne : compare c x ≠ .eq := fun e => h (Std.LawfulEqCmp.eq_of_compare e).symm
  simp only [definedWithin]
  split
  · simp only [Std.ExtTreeMap.getElem?_insert, ne, ite_false]
  · rfl

theorem definedWithin_self (cells : Std.ExtTreeMap CellId Value) (c : CellId) (steps : List Inner)
    (w : Option Value) : (definedWithin cells c steps w)[c]? = Option.map (fun v : Value => v.written steps w) cells[c]? := by
  simp only [definedWithin]
  split
  · next v h => simp [h]
  · next h => simp [h]

/-- A table of definitions' edits: one definition, one written within, or
all. -/
inductive CellsEdit where
  | set (c : CellId) (definition : Option Value)
  | within (c : CellId) (steps : List Inner) (value : Option Value)
  | all (cells : Std.ExtTreeMap CellId Value)

def CellsEdit.apply : CellsEdit → Std.ExtTreeMap CellId Value → Std.ExtTreeMap CellId Value
  | .set c v, cells => defined cells c v
  | .within c steps w, cells => definedWithin cells c steps w
  | .all new, _ => new

end Progred.Model

namespace Progred.Document

open Progred.Model

/-- **The document with a write made at a location**: a value there, or
none. At a location with no steps it's the root, or the cell's
definition, that's written; with steps, the value there is written within
(`Value.written`), and a write that doesn't land leaves the document as
it was. -/
def written (d : Document) (l : Location) (w : Option Value) : Document :=
  match l.start, l.steps with
  | .root, [] => { d with root := w }
  | .root, steps => { d with root := d.root.map (·.written steps w) }
  | .cell c, [] => { d with cells := defined d.cells c w }
  | .cell c, steps => { d with cells := definedWithin d.cells c steps w }

/-- The value at a location. -/
def valueAt (d : Document) (l : Location) : Option Value := (d.startValue? l.start).bind (·.at? l.steps)

/-- Whether a write at a location lands: with no steps it does; with
steps, there's a value at the start and the write lands in it. -/
def lands (d : Document) (l : Location) : Bool :=
  match l.steps with
  | [] => true
  | steps => (d.startValue? l.start).any (·.lands steps)

theorem startValue_cell (d : Document) (c : CellId) : d.startValue? (.cell c) = d.cells[c]? := by
  simp [startValue?, definition?, Std.ExtTreeMap.get?_eq_getElem?]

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
theorem at_inner (d : Document) (steps : List Inner) :
    ∀ v, at?.go d v (steps.map Inner.step) = v.bind (·.at? steps) := by
  induction steps with
  | nil => intro v; cases v <;> rfl
  | cons s rest ih =>
    intro v
    cases v with
    | none => simp [at_none]
    | some v =>
      cases v <;> cases s <;>
        simp [at?.go, ih, Value.at?, Value.pathStep?, Step.inner?, Inner.step]

/-- **The value at the place a path leads to is the value the path leads
to.** So a write made at that place is a write of what the path shows. -/
theorem location_value (d : Document) (path : Path) (l : Location) (h : d.location? path = some l) :
    d.valueAt l = d.at? path := by
  have whole := split_path path
  simp only [location?] at h
  rcases hs : split path with ⟨_ | toCell, steps⟩
  · rw [hs] at h whole
    simp only [Option.some.injEq] at h
    subst h
    simp only at whole
    rw [whole]
    exact (at_inner d steps d.root).symm
  · rw [hs] at h whole
    simp only at h whole
    cases hc : d.at? toCell with
    | none => rw [hc] at h; cases h
    | some v =>
      rw [hc] at h
      cases v with
      | cell c =>
        simp only [Option.some.injEq] at h
        subst h
        rw [whole]
        show _ = at?.go d d.root (toCell ++ .follow :: steps.map Inner.step)
        have to : at?.go d d.root toCell = some (.cell c) := hc
        rw [at_append, to]
        exact (at_inner d steps (d.definition? c)).symm
      | _ => cases h

/-- **A value set at a location is the document written there, where the
write lands; and nothing, where it doesn't.** -/
theorem setAt_eq (d : Document) (l : Location) (v : Value) :
    d.setAt l v = if d.lands l then some (d.written l (some v)) else none := by
  obtain ⟨start, steps⟩ := l
  obtain ⟨root, cells⟩ := d
  cases steps with
  | nil => cases start <;> rfl
  | cons s rest =>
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
      | some r =>
        have same := landed r
        cases hs : r.set (s :: rest) v with
        | none =>
          rw [hs] at same
          simp [setAt, lands, startValue_cell, hr, hs, ← same]
        | some inner =>
          rw [hs] at same
          simp [setAt, lands, written, startValue_cell, setStart, definedWithin, hr, hs, ← same, Value.written,
            Value.put]

/-- **And the value at a location taken away is the document written
there with none.** -/
theorem deleteAt_eq (d : Document) (l : Location) :
    d.deleteAt l = if d.lands l then some (d.written l none) else none := by
  obtain ⟨start, steps⟩ := l
  obtain ⟨root, cells⟩ := d
  cases steps with
  | nil => cases start <;> rfl
  | cons s rest =>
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
      | some r =>
        have same := landed r
        cases hs : r.without (s :: rest) with
        | none =>
          rw [hs] at same
          simp [deleteAt, lands, startValue_cell, hr, hs, ← same]
        | some inner =>
          rw [hs] at same
          simp [deleteAt, lands, written, startValue_cell, setStart, definedWithin, hr, hs, ← same, Value.written,
            Value.put]

/-- **A write is taken back by a write**: a document written at a
location, then written there with what was there, is the document. -/
theorem written_back (d : Document) (l : Location) (w : Option Value) :
    (d.written l w).written l (d.valueAt l) = d := by
  obtain ⟨start, steps⟩ := l
  obtain ⟨root, cells⟩ := d
  cases start with
  | root =>
    cases steps with
    | nil => cases root <;> simp [written, valueAt, startValue?, Value.at?]
    | cons s rest =>
      cases root with
      | none => rfl
      | some r => simp [written, valueAt, startValue?, Value.written_back]
  | cell c =>
    cases steps with
    | nil =>
      simp only [written, valueAt, startValue_cell, Value.at?]
      congr 1
      refine Std.ExtTreeMap.ext_getElem? fun x => ?_
      by_cases e : x = c
      · subst e
        cases cells[x]? <;> simp [defined_self]
      · cases h : cells[c]? <;> simp [defined_other _ _ _ _ e]
    | cons s rest =>
      simp only [written, valueAt, startValue_cell]
      congr 1
      refine Std.ExtTreeMap.ext_getElem? fun x => ?_
      by_cases e : x = c
      · subst e
        rw [definedWithin_self, definedWithin_self]
        cases cells[x]? with
        | none => rfl
        | some v => simp [Value.written_back]
      · rw [definedWithin_other _ _ _ _ _ e, definedWithin_other _ _ _ _ _ e]

/-- **A write made twice at a location is the second write.** -/
theorem written_written (d : Document) (l : Location) (a b : Option Value) :
    (d.written l a).written l b = d.written l b := by
  obtain ⟨start, steps⟩ := l
  obtain ⟨root, cells⟩ := d
  cases start with
  | root =>
    cases steps with
    | nil => rfl
    | cons s rest =>
      cases root with
      | none => rfl
      | some r => simp [written, Value.written_written (s :: rest) (by simp)]
  | cell c =>
    cases steps with
    | nil =>
      simp only [written]
      congr 1
      refine Std.ExtTreeMap.ext_getElem? fun x => ?_
      by_cases e : x = c
      · subst e
        simp [defined_self]
      · simp [defined_other _ _ _ _ e]
    | cons s rest =>
      simp only [written]
      congr 1
      refine Std.ExtTreeMap.ext_getElem? fun x => ?_
      by_cases e : x = c
      · subst e
        rw [definedWithin_self, definedWithin_self, definedWithin_self]
        cases cells[x]? with
        | none => rfl
        | some v => simp [Value.written_written (s :: rest) (by simp)]
      · rw [definedWithin_other _ _ _ _ _ e, definedWithin_other _ _ _ _ _ e, definedWithin_other _ _ _ _ _ e]

end Progred.Document
