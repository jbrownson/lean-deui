import Progred.Gid

/-!
What a write does to a value, a step at a time: the value a step in is the
one written, and every other step leads where it did. It's what lets a
write be followed down to the one place it lands.
-/

namespace Progred.Value

/-- A value with what's along steps written, or taken away with none to
write; none if the steps lead nowhere. -/
def put (v : Value) (rel : TreePath) : Option Value → Option Value
  | some new => v.set rel new
  | none => v.without rel

/-- The value after a write, or as it was if the steps led nowhere. -/
def written (v : Value) (rel : TreePath) (w : Option Value) : Value := (v.put rel w).getD v

end Progred.Value

namespace Progred

variable {κ : Type} [Ord κ] [Std.TransCmp (compare : κ → κ → Ordering)]
  [Std.LawfulEqCmp (compare : κ → κ → Ordering)] [BEq κ] [LawfulBEq κ] {α : Type}

theorem Sorted.find_set_same (entries : List (κ × α)) (key : κ) (x : α) :
    (Sorted.set entries key x).find? (·.1 == key) = some (key, x) := by
  induction entries with
  | nil => simp [Sorted.set]
  | cons e rest ih =>
    obtain ⟨k, w⟩ := e
    simp only [Sorted.set]
    cases h : compare key k with
    | lt => simp
    | eq => simp
    | gt =>
      have ne : k ≠ key := fun e => by
        have := (Std.LawfulEqCmp.compare_eq_iff_eq (cmp := (compare : κ → κ → Ordering))
          (a := key) (b := k)).mpr e.symm
        rw [this] at h
        cases h
      simp [ne, ih]

theorem Sorted.find_set_other (entries : List (κ × α)) (key : κ) (x : α) (k : κ)
    (hne : k ≠ key) : (Sorted.set entries key x).find? (·.1 == k) = entries.find? (·.1 == k) := by
  induction entries with
  | nil => simp [Sorted.set, Ne.symm hne]
  | cons e rest ih =>
    obtain ⟨k0, w⟩ := e
    simp only [Sorted.set]
    cases h : compare key k0 with
    | lt => simp [Ne.symm hne]
    | eq =>
      have e : key = k0 := Std.LawfulEqCmp.eq_of_compare h
      subst e
      simp [Ne.symm hne]
    | gt =>
      by_cases e : k0 = k
      · simp [e]
      · simp [e, ih]

/-- Where an entry set lands: the entries with it there, in place of the
one of its key if it takes one's place, which is then the first of that
key. -/
theorem Sorted.landing_ok (key : κ) (x : α) : ∀ entries : List (κ × α),
    (Sorted.landing key entries).1 ≤ entries.length ∧
      Sorted.set entries key x = entries.take (Sorted.landing key entries).1 ++ (key, x) ::
        entries.drop ((Sorted.landing key entries).1 + if (Sorted.landing key entries).2 then 1 else 0) ∧
      ((Sorted.landing key entries).2 = true → ∃ c, entries[(Sorted.landing key entries).1]? = some (key, c) ∧
        entries.find? (·.1 == key) = some (key, c))
  | [] => by simp [Sorted.landing, Sorted.set]
  | (k0, w) :: rest => by
    have ih := Sorted.landing_ok key x rest
    have hl : Sorted.landing key ((k0, w) :: rest) = (match compare key k0 with
      | .lt => (0, false)
      | .eq => (0, true)
      | .gt => ((Sorted.landing key rest).1 + 1, (Sorted.landing key rest).2)) := rfl
    have hs : Sorted.set ((k0, w) :: rest) key x = (match compare key k0 with
      | .lt => (key, x) :: (k0, w) :: rest
      | .eq => (key, x) :: rest
      | .gt => (k0, w) :: Sorted.set rest key x) := rfl
    cases h : compare key k0 with
    | lt =>
      rw [h] at hl hs
      simp [hl, hs]
    | eq =>
      rw [h] at hl hs
      have e : key = k0 := Std.LawfulEqCmp.eq_of_compare h
      subst e
      simp [hl, hs]
    | gt =>
      rw [h] at hl hs
      rw [hl, hs]
      have ne : k0 ≠ key := fun e => by
        have := (Std.LawfulEqCmp.compare_eq_iff_eq (cmp := (compare : κ → κ → Ordering))
          (a := key) (b := k0)).mpr e.symm
        rw [this] at h
        cases h
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨by simpa using h1, ?_, ?_⟩
      · simp only [List.take_succ_cons, List.cons_append, List.cons.injEq, true_and]
        rw [h2]
        simp
        rw [Nat.add_right_comm, List.drop_succ_cons]
      · intro hr
        obtain ⟨c, hc, hf⟩ := h3 hr
        exact ⟨c, by simpa using hc, by simp [ne, hf]⟩

/-- **An entry set is the entry read**: a record's field, or a list's
element. -/
theorem Ordered.get?_set_same {allows : κ → Prop} (es : Ordered κ α allows) (key : κ)
    (allowed : allows key) (x : α) : (es.set key allowed x).get? key = some x := by
  rw [Ordered.get?_eq, Ordered.toList_set, Sorted.find_set_same]
  rfl

/-- And every other entry reads as it did. -/
theorem Ordered.get?_set_other {allows : κ → Prop} (es : Ordered κ α allows) (key : κ)
    (allowed : allows key) (x : α) (k : κ) (hne : k ≠ key) :
    (es.set key allowed x).get? k = es.get? k := by
  rw [Ordered.get?_eq, Ordered.toList_set, Sorted.find_set_other _ _ _ _ hne, Ordered.get?_eq]

theorem find_filter_other {α β : Type} [BEq α] [LawfulBEq α] (xs : List (α × β)) (a b : α) (h : b ≠ a) :
    (xs.filter (·.1 != a)).find? (·.1 == b) = xs.find? (·.1 == b) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    by_cases hx : x.1 = a
    · have keep : (x.1 != a) = false := by simp [hx]
      have nb : (x.1 == b) = false := by
        rw [hx]
        exact beq_false_of_ne (Ne.symm h)
      rw [List.filter_cons, List.find?_cons]
      simp only [keep, nb]
      exact ih
    · have keep : (x.1 != a) = true := by simp [hx]
      rw [List.filter_cons, List.find?_cons]
      simp only [keep, ite_true]
      rw [List.find?_cons, ih]

omit [Std.LawfulEqCmp (compare : κ → κ → Ordering)] in
/-- With an entry erased, every other entry reads as it did. -/
theorem Ordered.get?_erase_other {allows : κ → Prop} (es : Ordered κ α allows)
    (onward : ∀ a b, allows a → After a b → allows b) (key k : κ) (hne : k ≠ key) :
    (es.erase onward key).get? k = es.get? k := by
  rw [Ordered.get?_eq, Ordered.toList_erase, find_filter_other _ _ _ hne, Ordered.get?_eq]

end Progred

namespace Progred.Value

/-- After a step is set, the value that step in is the one set. -/
theorem step_setStep_same (v : Value) (s : TreeStep) (x v' : Value) (h : v.setStep s x = some v') :
    v'.step? s = some x := by
  cases v <;> cases s <;> simp only [setStep, Option.some.injEq, reduceCtorEq] at h
  · subst h
    simp [step?, Ordered.get?_set_same]
  · subst h
    simp [step?, field?, Ordered.get?_set_same]

/-- And every other step leads where it did. -/
theorem step_setStep_other (v : Value) (s : TreeStep) (x v' : Value) (h : v.setStep s x = some v') (st : TreeStep)
    (hne : st ≠ s) : v'.step? st = v.step? st := by
  cases v <;> cases s <;> simp only [setStep, Option.some.injEq, reduceCtorEq] at h
  · subst h
    cases st with
    | key l => rfl
    | element q => simp [step?, Ordered.get?_set_other _ _ _ _ q (fun e => hne (by rw [e]))]
  · subst h
    cases st with
    | key l => simp [step?, field?, Ordered.get?_set_other _ _ _ _ l (fun e => hne (by rw [e]))]
    | element q => rfl

/-- A value a step can be set in isn't a cell, before or after. -/
theorem setStep_not_cell (v : Value) (s : TreeStep) (x v' : Value) (h : v.setStep s x = some v') :
    (∀ c, v ≠ .cell c) ∧ ∀ c, v' ≠ .cell c := by
  cases v <;> cases s <;> simp only [setStep, Option.some.injEq, reduceCtorEq] at h
  · subst h
    refine ⟨?_, ?_⟩ <;> intro c e <;> cases e
  · subst h
    refine ⟨?_, ?_⟩ <;> intro c e <;> cases e

/-- A write more than a step in is a write in the value a step in, set
back where it was. -/
theorem put_deep (v : Value) (s r : TreeStep) (rest : TreePath) (w : Option Value) (v' : Value)
    (h : v.put (s :: r :: rest) w = some v') :
    ∃ c c', v.step? s = some c ∧ c.put (r :: rest) w = some c' ∧ v.setStep s c' = some v' := by
  cases w with
  | some new =>
    simp only [put, set, bind, Option.bind] at h
    cases hc : v.step? s with
    | none => simp [hc] at h
    | some c =>
      rw [hc] at h
      simp only at h
      cases hi : c.set (r :: rest) new with
      | none => simp [hi] at h
      | some c' =>
        rw [hi] at h
        exact ⟨c, c', rfl, by simp [put, hi], h⟩
  | none =>
    simp only [put, without, bind, Option.bind] at h
    cases hc : v.step? s with
    | none => simp [hc] at h
    | some c =>
      rw [hc] at h
      simp only at h
      cases hi : c.without (r :: rest) with
      | none => simp [hi] at h
      | some c' =>
        rw [hi] at h
        exact ⟨c, c', rfl, by simp [put, hi], h⟩

/-- After a step is taken away, every other step leads where it did. -/
theorem step_withoutStep_other (v : Value) (s : TreeStep) (v' : Value) (h : v.withoutStep s = some v') (st : TreeStep)
    (hne : st ≠ s) : v'.step? st = v.step? st := by
  cases v <;> cases s <;> simp only [withoutStep, Option.some.injEq, reduceCtorEq] at h
  · subst h
    cases st with
    | key l => rfl
    | element q => simp [step?, Ordered.get?_erase_other _ _ _ q (fun e => hne (by rw [e]))]
  · subst h
    cases st with
    | key l => simp [step?, field?, Ordered.get?_erase_other _ _ _ l (fun e => hne (by rw [e]))]
    | element q => rfl

theorem withoutStep_not_cell (v : Value) (s : TreeStep) (v' : Value) (h : v.withoutStep s = some v') :
    (∀ c, v ≠ .cell c) ∧ ∀ c, v' ≠ .cell c := by
  cases v <;> cases s <;> simp only [withoutStep, Option.some.injEq, reduceCtorEq] at h
  · subst h
    refine ⟨?_, ?_⟩ <;> intro c e <;> cases e
  · subst h
    refine ⟨?_, ?_⟩ <;> intro c e <;> cases e

/-- A write at a step or under it leaves where every other step leads, and
is of a value that isn't a cell, before or after. -/
theorem put_other (v : Value) (s : TreeStep) (rest : TreePath) (w : Option Value) (v' : Value)
    (h : v.put (s :: rest) w = some v') :
    (∀ st, st ≠ s → v'.step? st = v.step? st) ∧ (∀ c, v ≠ .cell c) ∧ ∀ c, v' ≠ .cell c := by
  cases rest with
  | nil =>
    cases w with
    | some x =>
      have hs : v.setStep s x = some v' := h
      exact ⟨fun st hne => step_setStep_other v s x v' hs st hne, setStep_not_cell v s x v' hs⟩
    | none =>
      have hs : v.withoutStep s = some v' := h
      exact ⟨fun st hne => step_withoutStep_other v s v' hs st hne, withoutStep_not_cell v s v' hs⟩
  | cons r rest =>
    obtain ⟨c, c', _, _, hset⟩ := put_deep v s r rest w v' h
    exact ⟨fun st hne => step_setStep_other v s c' v' hset st hne, setStep_not_cell v s c' v' hset⟩

end Progred.Value

/-! ## Writes taken back -/

namespace Progred

variable {κ : Type} [Ord κ] [Std.TransCmp (compare : κ → κ → Ordering)]
  [Std.LawfulEqCmp (compare : κ → κ → Ordering)] [BEq κ] [LawfulBEq κ] {α : Type}

namespace Sorted

/-- Entries in key order, each key before every one after it. -/
abbrev Ascending (l : List (κ × α)) : Prop := l.Pairwise fun a b => compare a.1 b.1 = .lt

omit [Std.TransCmp (compare : κ → κ → Ordering)] [BEq κ] [LawfulBEq κ] in
theorem compare_self (k : κ) : compare k k = .eq :=
  Std.ReflCmp.compare_self (cmp := (compare : κ → κ → Ordering))

omit [Std.TransCmp (compare : κ → κ → Ordering)] [BEq κ] [LawfulBEq κ] in
theorem ne_of_lt {a b : κ} (h : compare a b = .lt) : a ≠ b := fun e => by
  rw [e, compare_self] at h; cases h

omit [Std.TransCmp (compare : κ → κ → Ordering)] [BEq κ] [LawfulBEq κ] in
/-- A key set twice has its second value. -/
theorem set_set (l : List (κ × α)) (k : κ) (x y : α) : set (set l k x) k y = set l k y := by
  induction l with
  | nil => simp [set]
  | cons e rest ih =>
    obtain ⟨k0, w⟩ := e
    simp only [set]
    cases h : compare k k0 with
    | lt => simp [set]
    | eq => simp [set]
    | gt => simp [set, h, ih]

omit [Std.TransCmp (compare : κ → κ → Ordering)] [Std.LawfulEqCmp (compare : κ → κ → Ordering)] [BEq κ] [LawfulBEq κ] in
/-- A key set before every entry there is goes first. -/
theorem set_before (l : List (κ × α)) (k : κ) (x : α) (h : ∀ e ∈ l, compare k e.1 = .lt) :
    set l k x = (k, x) :: l := by
  cases l with
  | nil => rfl
  | cons e rest =>
    obtain ⟨k0, w⟩ := e
    simp only [set, h (k0, w) (by simp)]

/-- A key set to the value it has leaves the entries as they were. -/
theorem set_same (l : List (κ × α)) (k : κ) (old : α) (asc : Ascending l)
    (h : l.find? (·.1 == k) = some (k, old)) : set l k old = l := by
  induction l with
  | nil => simp at h
  | cons e rest ih =>
    obtain ⟨k0, w⟩ := e
    obtain ⟨first, later⟩ := List.pairwise_cons.mp asc
    simp only [set]
    by_cases same : k0 = k
    · subst same
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and] at h
      simp [h]
    · have inRest : rest.find? (·.1 == k) = some (k, old) := by simpa [List.find?_cons, same] using h
      have before : compare k0 k = .lt := first (k, old) (List.mem_of_find?_eq_some inRest)
      have after : compare k k0 = .gt := Std.OrientedCmp.gt_of_lt before
      simp only [after, ih later inRest]

omit [Ord κ] [Std.TransCmp (compare : κ → κ → Ordering)] [Std.LawfulEqCmp (compare : κ → κ → Ordering)] in
/-- With no entry of a key, taking the key's away leaves them as they were. -/
theorem filter_absent (l : List (κ × α)) (k : κ) (h : l.find? (·.1 == k) = none) :
    l.filter (·.1 != k) = l := by
  refine List.filter_eq_self.mpr fun e here => ?_
  have := List.find?_eq_none.mp h e here
  simpa using this

/-- A key set where there was none, then taken away, leaves the entries as
they were. -/
theorem filter_set (l : List (κ × α)) (k : κ) (x : α) (h : l.find? (·.1 == k) = none) :
    (set l k x).filter (·.1 != k) = l := by
  induction l with
  | nil => simp [set]
  | cons e rest ih =>
    obtain ⟨k0, w⟩ := e
    have ne : k0 ≠ k := fun e => by simp [e] at h
    have inRest : rest.find? (·.1 == k) = none := by simpa [List.find?_cons, ne] using h
    simp only [set]
    cases c : compare k k0 with
    | lt =>
      rw [List.filter_cons_of_neg (by simp)]
      exact filter_absent _ k h
    | eq => exact absurd (Std.LawfulEqCmp.eq_of_compare c).symm ne
    | gt => simp [ne, ih inRest]

/-- A key's entry taken away, then set to the value it had, leaves the
entries as they were. -/
theorem set_filter (l : List (κ × α)) (k : κ) (old : α) (asc : Ascending l)
    (h : l.find? (·.1 == k) = some (k, old)) : set (l.filter (·.1 != k)) k old = l := by
  induction l with
  | nil => simp at h
  | cons e rest ih =>
    obtain ⟨k0, w⟩ := e
    obtain ⟨first, later⟩ := List.pairwise_cons.mp asc
    by_cases same : k0 = k
    · subst same
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and] at h
      subst h
      have none : rest.find? (·.1 == k0) = none :=
        List.find?_eq_none.mpr fun e here => by simpa using (ne_of_lt (first e here)).symm
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false, filter_absent rest k0 none]
      exact set_before rest k0 w first
    · have inRest : rest.find? (·.1 == k) = some (k, old) := by simpa [List.find?_cons, same] using h
      have before : compare k0 k = .lt := first (k, old) (List.mem_of_find?_eq_some inRest)
      have after : compare k k0 = .gt := Std.OrientedCmp.gt_of_lt before
      simp only [List.filter_cons, bne_iff_ne, ne_eq, same, not_false_eq_true, ite_true, set, after,
        ih later inRest]

omit [Std.TransCmp (compare : κ → κ → Ordering)] in
/-- A key set, then taken away, is the key taken away. -/
theorem filter_of_set (l : List (κ × α)) (k : κ) (x : α) :
    (set l k x).filter (·.1 != k) = l.filter (·.1 != k) := by
  induction l with
  | nil => simp [set]
  | cons e rest ih =>
    obtain ⟨k0, w⟩ := e
    simp only [set]
    cases c : compare k k0 with
    | lt => rw [List.filter_cons_of_neg (by simp)]
    | eq =>
      have e : k = k0 := Std.LawfulEqCmp.eq_of_compare c
      subst e
      simp
    | gt => simp only [List.filter_cons, ih]

/-- A key taken away, then set, is the key set. -/
theorem set_of_filter (l : List (κ × α)) (k : κ) (y : α) (asc : Ascending l) :
    set (l.filter (·.1 != k)) k y = set l k y := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨k0, w⟩ := e
    obtain ⟨first, later⟩ := List.pairwise_cons.mp asc
    by_cases same : k0 = k
    · subst same
      have none : rest.find? (·.1 == k0) = none :=
        List.find?_eq_none.mpr fun e here => by simpa using (ne_of_lt (first e here)).symm
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false, filter_absent rest k0 none]
      rw [set_before rest k0 y first]
      simp [set]
    · cases c : compare k k0 with
      | lt =>
        have none : rest.find? (·.1 == k) = none :=
          List.find?_eq_none.mpr fun e here => by
            simpa using (ne_of_lt (Std.TransCmp.lt_trans c (first e here))).symm
        simp only [List.filter_cons, bne_iff_ne, ne_eq, same, not_false_eq_true, ite_true, set, c,
          filter_absent rest k none]
      | eq => exact absurd (Std.LawfulEqCmp.eq_of_compare c).symm same
      | gt => simp only [List.filter_cons, bne_iff_ne, ne_eq, same, not_false_eq_true, ite_true, set, c, ih later]

/-- Where a key lands in place of none, there's no entry of the key. -/
theorem landing_absent (key : κ) : (l : List (κ × α)) → Ascending l → (landing key l).2 = false →
    l.find? (·.1 == key) = none
  | [], _, _ => rfl
  | (k0, w) :: rest, asc, h => by
    obtain ⟨first, later⟩ := List.pairwise_cons.mp asc
    have hl : landing key ((k0, w) :: rest) = (match compare key k0 with
      | .lt => (0, false)
      | .eq => (0, true)
      | .gt => ((landing key rest).1 + 1, (landing key rest).2)) := rfl
    rw [hl] at h
    cases c : compare key k0 with
    | lt =>
      refine List.find?_eq_none.mpr fun e here => ?_
      rcases List.mem_cons.mp here with rfl | inRest
      · simpa using (ne_of_lt c).symm
      · simpa using (ne_of_lt (Std.TransCmp.lt_trans c (first e inRest))).symm
    | eq => simp [c] at h
    | gt =>
      simp only [c] at h
      have ne : k0 ≠ key := fun e => by rw [e, compare_self] at c; cases c
      simp [ne, landing_absent key rest later h]

omit [Std.TransCmp (compare : κ → κ → Ordering)] in
/-- With the key's entry at `i`, the entries without the key's are the
entries without the one at `i`. -/
theorem filter_eraseIdx (key : κ) : (l : List (κ × α)) → Ascending l → (i : Nat) → (c : α) →
    l[i]? = some (key, c) → l.filter (·.1 != key) = l.eraseIdx i
  | [], _, _, _, h => by simp at h
  | (k0, w) :: rest, asc, 0, c, h => by
    obtain ⟨first, _⟩ := List.pairwise_cons.mp asc
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have none : rest.find? (·.1 == k0) = none :=
      List.find?_eq_none.mpr fun e here => by simpa using (ne_of_lt (first e here)).symm
    simp [filter_absent rest k0 none]
  | (k0, w) :: rest, asc, i + 1, c, h => by
    obtain ⟨first, later⟩ := List.pairwise_cons.mp asc
    simp only [List.getElem?_cons_succ] at h
    have ne : k0 ≠ key := ne_of_lt (first (key, c) (List.mem_of_getElem? h))
    simp [ne, filter_eraseIdx key rest later i c h]

end Sorted

namespace Ordered

omit [Std.TransCmp (compare : κ → κ → Ordering)] [Std.LawfulEqCmp (compare : κ → κ → Ordering)] in
/-- The entry a key reads is the one found in the list. -/
theorem find_of_get {allows : κ → Prop} (es : Ordered κ α allows) (k : κ) (old : α) (h : es.get? k = some old) :
    es.toList.find? (·.1 == k) = some (k, old) := by
  rw [get?_eq] at h
  cases f : es.toList.find? (·.1 == k) with
  | none => simp [f] at h
  | some e =>
    obtain ⟨a, b⟩ := e
    have key : a = k := by simpa using List.find?_some f
    simp only [f, Option.map_some, Option.some.injEq] at h
    rw [key, h]

omit [Std.TransCmp (compare : κ → κ → Ordering)] [Std.LawfulEqCmp (compare : κ → κ → Ordering)] in
theorem find_of_get_none {allows : κ → Prop} (es : Ordered κ α allows) (k : κ) (h : es.get? k = none) :
    es.toList.find? (·.1 == k) = none := by
  rw [get?_eq] at h
  simpa using h

omit [BEq κ] [LawfulBEq κ] in
/-- A key set twice has its second value. -/
theorem set_set {allows : κ → Prop} (es : Ordered κ α allows) (k : κ) (a1 a2 : allows k) (x y : α) :
    (es.set k a1 x).set k a2 y = es.set k a2 y :=
  toList_inj _ _ (by rw [toList_set, toList_set, toList_set, Sorted.set_set])

/-- A key set to the value it has leaves the entries as they were. -/
theorem set_get {allows : κ → Prop} (es : Ordered κ α allows) (k : κ) (a : allows k) (old : α)
    (h : es.get? k = some old) : es.set k a old = es :=
  toList_inj _ _ (by rw [toList_set, Sorted.set_same _ _ _ (ascending es) (find_of_get es k old h)])

/-- A key set where there was none, then taken away, leaves the entries as
they were. -/
theorem erase_set {allows : κ → Prop} (es : Ordered κ α allows) (k : κ) (a : allows k) (x : α)
    (onward : ∀ a b, allows a → After a b → allows b) (h : es.get? k = none) :
    (es.set k a x).erase onward k = es :=
  toList_inj _ _ (by rw [toList_erase, toList_set, Sorted.filter_set _ _ _ (find_of_get_none es k h)])

/-- A key's entry taken away, then set to the value it had, leaves the
entries as they were. -/
theorem set_erase {allows : κ → Prop} (es : Ordered κ α allows) (k : κ) (a : allows k) (old : α)
    (onward : ∀ a b, allows a → After a b → allows b) (h : es.get? k = some old) :
    (es.erase onward k).set k a old = es :=
  toList_inj _ _ (by
    rw [toList_set, toList_erase, Sorted.set_filter _ _ _ (ascending es) (find_of_get es k old h)])

omit [Std.LawfulEqCmp (compare : κ → κ → Ordering)] in
/-- With no entry of a key, taking the key's away leaves the entries as
they were. -/
theorem erase_absent {allows : κ → Prop} (es : Ordered κ α allows) (k : κ)
    (onward : ∀ a b, allows a → After a b → allows b) (h : es.get? k = none) : es.erase onward k = es :=
  toList_inj _ _ (by rw [toList_erase, Sorted.filter_absent _ _ (find_of_get_none es k h)])

omit [Std.LawfulEqCmp (compare : κ → κ → Ordering)] in
/-- Values changed to what they are leaves the entries as they were. -/
theorem mapValues_same {allows : κ → Prop} (f : κ → α → α) :
    (es : Ordered κ α allows) → (∀ k v, es.get? k = some v → f k v = v) → es.mapValues f = es
  | .nil, _ => rfl
  | .cons k _ v rest, h => by
    have first : f k v = v := h k v (by simp [get?])
    have others : ∀ k' v', rest.get? k' = some v' → f k' v' = v' := fun k' v' here => by
      refine h k' v' ?_
      have ne : (k == k') = false := by
        cases same : k == k' with
        | false => rfl
        | true => rw [← eq_of_beq same, get?_after] at here; cases here
      simp [get?, ne, here]
    simp only [mapValues, first, mapValues_same f rest others]

omit [Std.TransCmp (compare : κ → κ → Ordering)] [Std.LawfulEqCmp (compare : κ → κ → Ordering)] [BEq κ]
  [LawfulBEq κ] in
/-- Values changed, and changed again, are changed by both. -/
theorem mapValues_mapValues {allows : κ → Prop} (f g : κ → α → α) :
    (es : Ordered κ α allows) → (es.mapValues f).mapValues g = es.mapValues fun k v => g k (f k v)
  | .nil => rfl
  | .cons _ _ _ rest => by simp only [mapValues, mapValues_mapValues f g rest]

omit [Std.TransCmp (compare : κ → κ → Ordering)] [Std.LawfulEqCmp (compare : κ → κ → Ordering)] [BEq κ]
  [LawfulBEq κ] in
/-- The value at `i` changed, and changed again, is changed by both. -/
theorem modifyAt_modifyAt {allows : κ → Prop} (f g : α → α) :
    (es : Ordered κ α allows) → (i : Nat) → (es.modifyAt f i).modifyAt g i = es.modifyAt (fun v => g (f v)) i
  | .nil, _ => rfl
  | .cons _ _ _ _, 0 => rfl
  | .cons _ _ _ rest, i + 1 => by simp only [modifyAt, modifyAt_modifyAt f g rest i]

omit [Std.TransCmp (compare : κ → κ → Ordering)] [Std.LawfulEqCmp (compare : κ → κ → Ordering)] [BEq κ]
  [LawfulBEq κ] in
/-- The value at `i` changed to what it is leaves the entries as they
were. -/
theorem modifyAt_same {allows : κ → Prop} (f : α → α) :
    (es : Ordered κ α allows) → (i : Nat) → (x : κ × α) → es.nth? i = some x → f x.2 = x.2 → es.modifyAt f i = es
  | .nil, _, _, h, _ => by simp [nth?] at h
  | .cons _ _ _ _, 0, x, h, same => by
    simp only [nth?, Option.some.injEq] at h
    subst h
    simp only [modifyAt, same]
  | .cons _ _ _ rest, i + 1, x, h, same => by
    simp only [modifyAt, modifyAt_same f rest i x h same]

omit [Std.TransCmp (compare : κ → κ → Ordering)] [Std.LawfulEqCmp (compare : κ → κ → Ordering)] [BEq κ]
  [LawfulBEq κ] in
/-- With no entry at `i`, nothing is changed. -/
theorem modifyAt_none {allows : κ → Prop} (f : α → α) :
    (es : Ordered κ α allows) → (i : Nat) → es.nth? i = none → es.modifyAt f i = es
  | .nil, _, _ => rfl
  | .cons _ _ _ _, 0, h => by simp [nth?] at h
  | .cons _ _ _ rest, i + 1, h => by simp only [modifyAt, modifyAt_none f rest i h]

/-- A key set, then taken away, is the key taken away. -/
theorem erase_of_set {allows : κ → Prop} (es : Ordered κ α allows) (k : κ) (a : allows k) (x : α)
    (onward : ∀ a b, allows a → After a b → allows b) : (es.set k a x).erase onward k = es.erase onward k :=
  toList_inj _ _ (by rw [toList_erase, toList_set, toList_erase, Sorted.filter_of_set])

/-- A key taken away, then set, is the key set. -/
theorem set_of_erase {allows : κ → Prop} (es : Ordered κ α allows) (k : κ) (a : allows k) (y : α)
    (onward : ∀ a b, allows a → After a b → allows b) : (es.erase onward k).set k a y = es.set k a y :=
  toList_inj _ _ (by rw [toList_set, toList_erase, toList_set, Sorted.set_of_filter _ _ _ (ascending es)])

omit [Std.LawfulEqCmp (compare : κ → κ → Ordering)] in
/-- A key taken away twice is taken away. -/
theorem erase_erase {allows : κ → Prop} (es : Ordered κ α allows) (k : κ)
    (onward : ∀ a b, allows a → After a b → allows b) : (es.erase onward k).erase onward k = es.erase onward k :=
  toList_inj _ _ (by rw [toList_erase, toList_erase, List.filter_filter]; simp)

/-- Where a key lands in place of none, the entries have none of the key. -/
theorem get?_of_landing_false {allows : κ → Prop} (es : Ordered κ α allows) (k : κ)
    (h : (es.landing k).2 = false) : es.get? k = none := by
  rw [landing_eq] at h
  rw [get?_eq, Sorted.landing_absent k es.toList (ascending es) h]
  rfl

/-- Where a key lands in place of an entry, that's the entry of the key,
and it's there in the list. -/
theorem of_landing_true {allows : κ → Prop} (es : Ordered κ α allows) (k : κ)
    (h : (es.landing k).2 = true) :
    ∃ c, es.toList[(es.landing k).1]? = some (k, c) ∧ es.get? k = some c := by
  rw [landing_eq] at h ⊢
  cases hl : es.toList with
  | nil => rw [hl] at h; cases h
  | cons e rest =>
    obtain ⟨_, _, found⟩ := Sorted.landing_ok k e.2 es.toList
    obtain ⟨c, here, first⟩ := found h
    rw [hl] at here
    exact ⟨c, here, by rw [get?_eq, first]; rfl⟩

/-- With the key's entry at `i`, the entries without the key's are the
entries without the one at `i`. -/
theorem toList_erase_at {allows : κ → Prop} (es : Ordered κ α allows) (k : κ) (i : Nat) (c : α)
    (onward : ∀ a b, allows a → After a b → allows b) (h : es.toList[i]? = some (k, c)) :
    (es.erase onward k).toList = es.toList.eraseIdx i := by
  rw [toList_erase, Sorted.filter_eraseIdx k es.toList (ascending es) i c h]

end Ordered

end Progred

namespace Progred.Value

/-- A step set to the value it leads to leaves the value as it was. -/
theorem setStep_step (v : Value) (s : TreeStep) (c : Value) (h : v.step? s = some c) : v.setStep s c = some v := by
  cases v <;> cases s <;> simp only [step?, field?, reduceCtorEq] at h
  · rename_i items p
    simp only [setStep, Ordered.set_get items p trivial c h]
  · rename_i fields l
    simp only [setStep, Ordered.set_get fields l trivial c h]

/-- A step set twice is set to the second value. -/
theorem setStep_setStep (v : Value) (s : TreeStep) (x v' : Value) (h : v.setStep s x = some v') (y : Value) :
    v'.setStep s y = v.setStep s y := by
  cases v <;> cases s <;> simp only [setStep, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [setStep, Ordered.set_set]

/-- A step that can't be set can't be set to anything. -/
theorem setStep_none (v : Value) (s : TreeStep) (x : Value) (h : v.setStep s x = none) (y : Value) :
    v.setStep s y = none := by
  cases v <;> cases s <;> simp only [setStep, reduceCtorEq] at h ⊢

/-- A step set where it led nowhere, then taken away, leaves the value as
it was. -/
theorem withoutStep_setStep (v : Value) (s : TreeStep) (x v' : Value) (h : v.setStep s x = some v')
    (hc : v.step? s = none) : v'.withoutStep s = some v := by
  cases v <;> cases s <;> simp only [setStep, Option.some.injEq, reduceCtorEq] at h <;> subst h
  · rename_i items p
    simp only [withoutStep, Ordered.erase_set items p trivial x _ hc]
  · rename_i fields l
    simp only [withoutStep, Ordered.erase_set fields l trivial x _ hc]

/-- A step taken away, then set to what it led to, leaves the value as it
was. -/
theorem setStep_withoutStep (v : Value) (s : TreeStep) (v' c : Value) (h : v.withoutStep s = some v')
    (hc : v.step? s = some c) : v'.setStep s c = some v := by
  cases v <;> cases s <;> simp only [withoutStep, Option.some.injEq, reduceCtorEq] at h <;> subst h
  · rename_i items p
    simp only [setStep, Ordered.set_erase items p trivial c _ hc]
  · rename_i fields l
    simp only [setStep, Ordered.set_erase fields l trivial c _ hc]

/-- A step that leads nowhere, taken away, leaves the value as it was. -/
theorem withoutStep_absent (v : Value) (s : TreeStep) (v' : Value) (h : v.withoutStep s = some v')
    (hc : v.step? s = none) : v' = v := by
  cases v <;> cases s <;> simp only [withoutStep, Option.some.injEq, reduceCtorEq] at h <;> subst h
  · rename_i items p
    rw [Ordered.erase_absent items p _ hc]
  · rename_i fields l
    rw [Ordered.erase_absent fields l _ hc]

/-- A write more than a step in, as the write a step in, set back. -/
theorem put_deep_eq (v : Value) (s r : TreeStep) (rest : TreePath) (w : Option Value) :
    v.put (s :: r :: rest) w =
      (v.step? s).bind fun c => (c.put (r :: rest) w).bind fun c' => v.setStep s c' := by
  cases w <;> simp only [put, set, without, bind, Option.bind] <;>
    cases v.step? s <;> rfl

/-- **A write is taken back by a write**: what's along the steps written,
then written as it was, or taken away if nothing was there, is the value
as it was. It's so of every value and every write, one that declines
too. -/
theorem written_back : (rel : TreePath) → (v : Value) → (w : Option Value) →
    (v.written rel w).written rel (v.at? rel) = v
  | [], v, w => by cases w <;> rfl
  | [s], v, w => by
    have at1 : v.at? [s] = v.step? s := by simp [at?]
    have put1 : ∀ (u : Value) (o : Option Value),
        u.put [s] o = match o with | some x => u.setStep s x | none => u.withoutStep s := by
      intro u o; cases o <;> rfl
    rw [at1]
    cases hp : v.put [s] w with
    | none =>
      have hw : v.written [s] w = v := by simp [written, hp]
      rw [hw]
      cases hc : v.step? s with
      | some c => simp [written, put1, setStep_step v s c hc]
      | none =>
        cases hd : v.withoutStep s with
        | none => simp [written, put1, hd]
        | some v2 => simp [written, put1, hd, withoutStep_absent v s v2 hd hc]
    | some v' =>
      have hw : v.written [s] w = v' := by simp [written, hp]
      rw [hw]
      cases w with
      | some x =>
        have hs : v.setStep s x = some v' := hp
        cases hc : v.step? s with
        | some c => simp [written, put1, setStep_setStep v s x v' hs, setStep_step v s c hc]
        | none => simp [written, put1, withoutStep_setStep v s x v' hs hc]
      | none =>
        have hs : v.withoutStep s = some v' := hp
        cases hc : v.step? s with
        | some c => simp [written, put1, setStep_withoutStep v s v' c hs hc]
        | none =>
          have e := withoutStep_absent v s v' hs hc
          subst e
          simp [written, put1, hs]
  | s :: r :: rest, v, w => by
    have ih := written_back (r :: rest)
    have atd : v.at? (s :: r :: rest) = (v.step? s).bind (·.at? (r :: rest)) := rfl
    rw [atd]
    cases hc : v.step? s with
    | none =>
      have hp : ∀ o, v.put (s :: r :: rest) o = none := fun o => by rw [put_deep_eq, hc]; rfl
      simp [written, hp]
    | some c =>
      simp only [Option.bind_some]
      have ihc := ih c w
      have same : v.setStep s c = some v := setStep_step v s c hc
      cases hi : c.put (r :: rest) w with
      | none =>
        have hw : v.written (s :: r :: rest) w = v := by simp [written, put_deep_eq, hc, hi]
        have cw : c.written (r :: rest) w = c := by simp [written, hi]
        rw [hw]
        rw [cw] at ihc
        cases hj : c.put (r :: rest) (c.at? (r :: rest)) with
        | none => simp [written, put_deep_eq, hc, hj]
        | some c2 =>
          have e : c2 = c := by simpa [written, hj] using ihc
          subst e
          simp [written, put_deep_eq, hc, hj, same]
      | some c' =>
        have cw : c.written (r :: rest) w = c' := by simp [written, hi]
        rw [cw] at ihc
        cases hs : v.setStep s c' with
        | none =>
          have no := setStep_none v s c' hs c
          rw [same] at no
          cases no
        | some v' =>
          have hw : v.written (s :: r :: rest) w = v' := by simp [written, put_deep_eq, hc, hi, hs]
          rw [hw]
          have hc' : v'.step? s = some c' := step_setStep_same v s c' v' hs
          cases hj : c'.put (r :: rest) (c.at? (r :: rest)) with
          | none =>
            have e : c' = c := by simpa [written, hj] using ihc
            subst e
            have e2 : v' = v := by rw [same] at hs; exact (Option.some.inj hs).symm
            subst e2
            simp [written, put_deep_eq, hc', hj]
          | some c2 =>
            have e : c2 = c := by simpa [written, hj] using ihc
            subst e
            simp [written, put_deep_eq, hc', hj, setStep_setStep v s c' v' hs, same]

/-- A write a step or more in, made after another at the same steps that
landed, gives what it would have given without the other; and it lands. -/
theorem put_put : (rel : TreePath) → rel ≠ [] → (v : Value) → (a b : Option Value) → (v' : Value) →
    v.put rel a = some v' → v'.put rel b = v.put rel b ∧ (v.put rel b).isSome
  | [], ne, _, _, _, _, _ => absurd rfl ne
  | [s], _, v, a, b, v', h => by
    cases v <;> cases s <;> cases a <;> cases b <;>
      simp only [put, set, without, setStep, withoutStep, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      simp only [put, set, without, setStep, withoutStep, Ordered.set_set, Ordered.erase_of_set,
        Ordered.set_of_erase, Ordered.erase_erase, Option.isSome_some, and_self]
  | s :: r :: rest, _, v, a, b, v', h => by
    rw [put_deep_eq] at h
    cases hc : v.step? s with
    | none => simp [hc] at h
    | some c =>
      cases hi : c.put (r :: rest) a with
      | none => simp [hc, hi] at h
      | some c' =>
        have hs : v.setStep s c' = some v' := by simpa [hc, hi] using h
        obtain ⟨same, lands⟩ := put_put (r :: rest) (by simp) c a b c' hi
        have hc' : v'.step? s = some c' := step_setStep_same v s c' v' hs
        cases hb : c.put (r :: rest) b with
        | none => simp [hb] at lands
        | some c2 =>
          rw [put_deep_eq, put_deep_eq, hc', hc]
          simp only [Option.bind_some, same, hb]
          refine ⟨setStep_setStep v s c' v' hs c2, ?_⟩
          cases hn : v.setStep s c2 with
          | none =>
            have no := setStep_none v s c2 hn c'
            rw [hs] at no
            cases no
          | some _ => rfl

/-- **A write made twice is the second write**, a step or more in: what
was written first leaves nothing. (At the value itself it isn't so:
taking away declines there, and leaves what was written.) -/
theorem written_written (rel : TreePath) (ne : rel ≠ []) (v : Value) (a b : Option Value) :
    (v.written rel a).written rel b = v.written rel b := by
  cases h : v.put rel a with
  | none => simp [written, h]
  | some v' =>
    obtain ⟨same, lands⟩ := put_put rel ne v a b v' h
    simp only [written, h, Option.getD_some, same]
    cases hb : v.put rel b with
    | none => simp [hb] at lands
    | some _ => rfl

/-! ## Whether a write lands -/

/-- Whether a step is one a value has steps of: a record a field's, a list
an element's. -/
def fits : Value → TreeStep → Bool
  | .record _, .key _ => true
  | .list _, .element _ => true
  | _, _ => false

/-- Whether a write along steps lands: the steps but the last lead to a
value, and the last is one that value has steps of. It doesn't depend on
what's written, and it's a walk down the steps: nothing is made. -/
def lands (v : Value) : TreePath → Bool
  | [] => true
  | [s] => v.fits s
  | s :: rest => (v.step? s).any (·.lands rest)

theorem setStep_some (v : Value) (s : TreeStep) (c : Value) (h : v.step? s = some c) (x : Value) :
    (v.setStep s x).isSome := by
  cases hn : v.setStep s x with
  | some _ => rfl
  | none =>
    have no := setStep_none v s x hn c
    rw [setStep_step v s c h] at no
    cases no

/-- **A write a step or more in lands exactly where `lands` says.** -/
theorem put_lands : (rel : TreePath) → rel ≠ [] → (v : Value) → (w : Option Value) →
    (v.put rel w).isSome = v.lands rel
  | [], ne, _, _ => absurd rfl ne
  | [s], _, v, w => by
    cases v <;> cases s <;> cases w <;> simp [put, set, without, setStep, withoutStep, lands, fits]
  | s :: r :: rest, _, v, w => by
    have ih := put_lands (r :: rest) (by simp)
    rw [put_deep_eq]
    have unfolded : v.lands (s :: r :: rest) = (v.step? s).any (·.lands (r :: rest)) := rfl
    rw [unfolded]
    cases hc : v.step? s with
    | none => rfl
    | some c =>
      simp only [Option.bind_some, Option.any_some, ← ih c w]
      cases hi : c.put (r :: rest) w with
      | none => rfl
      | some c' => simpa using setStep_some v s c hc c'

/-- A write two steps or more in is the write beneath the first step, set
there. -/
theorem written_step (v : Value) (s r : TreeStep) (rest : TreePath) (w : Option Value) (c : Value)
    (h : v.step? s = some c) :
    v.written (s :: r :: rest) w = (v.setStep s (c.written (r :: rest) w)).getD v := by
  simp only [written, put_deep_eq, h, Option.bind_some]
  cases hi : c.put (r :: rest) w with
  | none => simp [setStep_step v s c h]
  | some c' => simp

/-- And where the first step leads nowhere, the value as it was. -/
theorem written_step_none (v : Value) (s r : TreeStep) (rest : TreePath) (w : Option Value)
    (h : v.step? s = none) : v.written (s :: r :: rest) w = v := by
  simp [written, put_deep_eq, h]

theorem stored_of_ne_cell (v : Value) (h : ∀ c, v ≠ .cell c) : v.stored = true := by
  cases v with
  | cell c => exact absurd rfl (h c)
  | _ => rfl

/-- **Stored data written within is stored data**: a write a step or more
in gives a record or a list, or leaves the value as it was. -/
theorem written_stored (v : Value) (s : TreeStep) (rest : TreePath) (w : Option Value)
    (h : v.stored = true) : (v.written (s :: rest) w).stored = true := by
  simp only [written]
  cases hp : v.put (s :: rest) w with
  | none => exact h
  | some v' => exact stored_of_ne_cell v' (put_other v s rest w v' hp).2.2

end Progred.Value

namespace Progred.TreeValue

/-- Stored data with a write made along steps within it. It's stored
data still: a write within doesn't replace the whole. -/
def written (t : TreeValue) (s : TreeStep) (rest : TreePath) (w : Option Value) : TreeValue :=
  ⟨t.value.written (s :: rest) w, Value.written_stored t.value s rest w t.value_stored⟩

theorem written_value (t : TreeValue) (s : TreeStep) (rest : TreePath) (w : Option Value) :
    (t.written s rest w).value = t.value.written (s :: rest) w := rfl

end Progred.TreeValue
