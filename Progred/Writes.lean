import Progred.Gid

/-!
What a write does to a value, a step at a time: the value a step in is the
one written, and every other step leads where it did. It's what lets a
write be followed down to the one place it lands.
-/

namespace Progred.Value

/-- A value with what's along steps written, or taken away with none to
write; none if the steps lead nowhere. -/
def put (v : Value) (rel : List Step) : Option Value → Option Value
  | some new => v.set rel new
  | none => v.without rel

/-- The value after a write, or as it was if the steps led nowhere. -/
def written (v : Value) (rel : List Step) (w : Option Value) : Value := (v.put rel w).getD v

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
theorem step_setStep_same (v : Value) (s : Step) (x v' : Value) (h : v.setStep s x = some v') :
    v'.step? s = some x := by
  cases v <;> cases s <;> simp only [setStep, Option.some.injEq, reduceCtorEq] at h
  · subst h
    simp [step?, Ordered.get?_set_same]
  · subst h
    simp [step?, field?, Ordered.get?_set_same]

/-- And every other step leads where it did. -/
theorem step_setStep_other (v : Value) (s : Step) (x v' : Value) (h : v.setStep s x = some v') (st : Step)
    (hne : st ≠ s) : v'.step? st = v.step? st := by
  cases v <;> cases s <;> simp only [setStep, Option.some.injEq, reduceCtorEq] at h
  · subst h
    cases st with
    | key l => rfl
    | element q => simp [step?, Ordered.get?_set_other _ _ _ _ q (fun e => hne (by rw [e]))]
    | follow => rfl
  · subst h
    cases st with
    | key l => simp [step?, field?, Ordered.get?_set_other _ _ _ _ l (fun e => hne (by rw [e]))]
    | element q => rfl
    | follow => rfl

/-- A value a step can be set in isn't a cell, before or after. -/
theorem setStep_not_cell (v : Value) (s : Step) (x v' : Value) (h : v.setStep s x = some v') :
    (∀ c, v ≠ .cell c) ∧ ∀ c, v' ≠ .cell c := by
  cases v <;> cases s <;> simp only [setStep, Option.some.injEq, reduceCtorEq] at h
  · subst h
    refine ⟨?_, ?_⟩ <;> intro c e <;> cases e
  · subst h
    refine ⟨?_, ?_⟩ <;> intro c e <;> cases e

/-- A write more than a step in is a write in the value a step in, set
back where it was. -/
theorem put_deep (v : Value) (s r : Step) (rest : List Step) (w : Option Value) (v' : Value)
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
theorem step_withoutStep_other (v : Value) (s : Step) (v' : Value) (h : v.withoutStep s = some v') (st : Step)
    (hne : st ≠ s) : v'.step? st = v.step? st := by
  cases v <;> cases s <;> simp only [withoutStep, Option.some.injEq, reduceCtorEq] at h
  · subst h
    cases st with
    | key l => rfl
    | element q => simp [step?, Ordered.get?_erase_other _ _ _ q (fun e => hne (by rw [e]))]
    | follow => rfl
  · subst h
    cases st with
    | key l => simp [step?, field?, Ordered.get?_erase_other _ _ _ l (fun e => hne (by rw [e]))]
    | element q => rfl
    | follow => rfl

theorem withoutStep_not_cell (v : Value) (s : Step) (v' : Value) (h : v.withoutStep s = some v') :
    (∀ c, v ≠ .cell c) ∧ ∀ c, v' ≠ .cell c := by
  cases v <;> cases s <;> simp only [withoutStep, Option.some.injEq, reduceCtorEq] at h
  · subst h
    refine ⟨?_, ?_⟩ <;> intro c e <;> cases e
  · subst h
    refine ⟨?_, ?_⟩ <;> intro c e <;> cases e

/-- A write at a step or under it leaves where every other step leads, and
is of a value that isn't a cell, before or after. -/
theorem put_other (v : Value) (s : Step) (rest : List Step) (w : Option Value) (v' : Value)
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
