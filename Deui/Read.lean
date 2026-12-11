import Deui.Nested

/-!
What's read of a tree's boxes, found value by value.

A value that chose keeps its own marks and slots in order, how many marks
are in its boxes, and what's noted of them (`Choice.items`, `marks`,
`note`). So the first mark after a position that's one looked for, or the
last before one, is found by going only into the values it may be in: a
value all before the position is passed by its count, and one whose note
says it has none, by its note (`Chose.first`, `Chose.last`). They find
what looking through every mark of the whole finds (`Chose.first_marks`,
`Chose.last_marks`).

A mark found is known by its position among the whole's marks, which is
its position among what's placed (`Box.place_marks`): its room is
`Placed.roomAt` of that.
-/

namespace Deui.Boxes

variable {L M N : Type} [Notes M N]

/-! ## Looking through every mark -/

/-- The first of some marks, counted from `at_`, that's at `from_` or
after and that `pred` accepts, with its position. -/
def firstFrom (pred : M → Bool) : List M → Nat → Nat → Option (Nat × M)
  | [], _, _ => none
  | m :: rest, at_, from_ => if from_ ≤ at_ && pred m then some (at_, m) else firstFrom pred rest (at_ + 1) from_

/-- The last of some marks, counted from `at_`, that's before `before`
and that `pred` accepts, with its position. -/
def lastBefore (pred : M → Bool) : List M → Nat → Nat → Option (Nat × M)
  | [], _, _ => none
  | m :: rest, at_, before =>
    match lastBefore pred rest (at_ + 1) before with
    | some x => some x
    | none => if at_ < before && pred m then some (at_, m) else none

omit [Notes M N] in
theorem firstFrom_append (pred : M → Bool) : ∀ (a b : List M) (at_ from_ : Nat),
    firstFrom pred (a ++ b) at_ from_ =
      match firstFrom pred a at_ from_ with
      | some x => some x
      | none => firstFrom pred b (at_ + a.length) from_
  | [], _, _, _ => rfl
  | m :: a, b, at_, from_ => by
    simp only [List.cons_append, firstFrom, List.length_cons]
    split
    · rfl
    · rw [firstFrom_append pred a b (at_ + 1) from_, show at_ + 1 + a.length = at_ + (a.length + 1) by omega]

omit [Notes M N] in
theorem firstFrom_shift (pred : M → Bool) : ∀ (a : List M) (at_ c from_ : Nat),
    firstFrom pred a (at_ + c) from_ = (firstFrom pred a c (from_ - at_)).map fun x => (at_ + x.1, x.2)
  | [], _, _, _ => rfl
  | m :: a, at_, c, from_ => by
    simp only [firstFrom]
    have same : decide (from_ ≤ at_ + c) = decide (from_ - at_ ≤ c) := by simp only [decide_eq_decide]; omega
    rw [same]
    split
    · rfl
    · exact firstFrom_shift pred a at_ (c + 1) from_

omit [Notes M N] in
theorem firstFrom_none (pred : M → Bool) : ∀ (a : List M) (at_ from_ : Nat),
    (∀ m ∈ a, pred m = false) → firstFrom pred a at_ from_ = none
  | [], _, _, _ => rfl
  | m :: a, at_, from_, h => by
    simp only [firstFrom, h m (by simp), Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact firstFrom_none pred a _ _ fun x hx => h x (by simp [hx])

omit [Notes M N] in
theorem firstFrom_before (pred : M → Bool) : ∀ (a : List M) (at_ from_ : Nat),
    at_ + a.length ≤ from_ → firstFrom pred a at_ from_ = none
  | [], _, _, _ => rfl
  | m :: a, at_, from_, h => by
    simp only [List.length_cons] at h
    have : ¬ from_ ≤ at_ := by omega
    simp only [firstFrom, this, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact firstFrom_before pred a _ _ (by omega)

omit [Notes M N] in
theorem lastBefore_append (pred : M → Bool) : ∀ (a b : List M) (at_ before : Nat),
    lastBefore pred (a ++ b) at_ before =
      match lastBefore pred b (at_ + a.length) before with
      | some x => some x
      | none => lastBefore pred a at_ before
  | [], b, at_, before => by
    simp only [List.nil_append, List.length_nil, Nat.add_zero, lastBefore]
    split <;> simp_all
  | m :: a, b, at_, before => by
    simp only [List.cons_append, lastBefore, List.length_cons]
    rw [lastBefore_append pred a b (at_ + 1) before, show at_ + 1 + a.length = at_ + (a.length + 1) by omega]
    cases lastBefore pred b (at_ + (a.length + 1)) before <;> rfl

omit [Notes M N] in
theorem lastBefore_shift (pred : M → Bool) : ∀ (a : List M) (at_ c before : Nat),
    lastBefore pred a (at_ + c) before = (lastBefore pred a c (before - at_)).map fun x => (at_ + x.1, x.2)
  | [], _, _, _ => rfl
  | m :: a, at_, c, before => by
    simp only [lastBefore]
    have same : decide (at_ + c < before) = decide (c < before - at_) := by simp only [decide_eq_decide]; omega
    rw [show at_ + c + 1 = at_ + (c + 1) by omega, lastBefore_shift pred a at_ (c + 1) before, same]
    cases lastBefore pred a (c + 1) (before - at_) with
    | some x => rfl
    | none =>
      simp only [Option.map_none]
      split <;> rfl

omit [Notes M N] in
theorem lastBefore_none (pred : M → Bool) : ∀ (a : List M) (at_ before : Nat),
    (∀ m ∈ a, pred m = false) → lastBefore pred a at_ before = none
  | [], _, _, _ => rfl
  | m :: a, at_, before, h => by
    simp only [lastBefore, h m (by simp), Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      lastBefore_none pred a _ _ fun x hx => h x (by simp [hx])]

omit [Notes M N] in
theorem lastBefore_after (pred : M → Bool) : ∀ (a : List M) (at_ before : Nat),
    before ≤ at_ → lastBefore pred a at_ before = none
  | [], _, _, _ => rfl
  | m :: a, at_, before, h => by
    have : ¬ at_ < before := by omega
    simp only [lastBefore, this, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      lastBefore_after pred a (at_ + 1) before (by omega)]

omit [Notes M N] in
/-- Looking from the first on, the position found is the first the
marks have one that `pred` accepts at. -/
theorem firstFrom_findIdx (pred : M → Bool) : ∀ (ms : List M) (at_ : Nat),
    (firstFrom pred ms at_ 0).map (·.1) = (ms.findIdx? pred).map (· + at_)
  | [], _ => rfl
  | m :: ms, at_ => by
    simp only [firstFrom, Nat.zero_le, decide_true, Bool.true_and, List.findIdx?_cons]
    cases pred m with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, firstFrom_findIdx pred ms (at_ + 1), Option.map_map]
      congr 1
      funext i
      simp only [Function.comp]
      omega

omit [Notes M N] in
/-- What's at the first position marks have one that `pred` accepts at,
among things each with its mark, is the first of them whose mark `pred`
accepts. -/
theorem findIdx_with {R : Type} (pred : M → Bool) : ∀ rs : List (M × R),
    ((rs.map (·.1)).findIdx? pred).bind (fun i => (rs[i]?).map (·.2)) =
      rs.findSome? fun r => if pred r.1 then some r.2 else none
  | [] => rfl
  | r :: rs => by
    simp only [List.map_cons, List.findIdx?_cons, List.findSome?_cons]
    cases h : pred r.1 with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ← findIdx_with pred rs]
      cases (rs.map (·.1)).findIdx? pred <;> simp

/-! ## Looking through a value's own -/

/-- What's asked of a kid: how many marks it has, whether any may be one
looked for, and the one found in it, by a position among its own. -/
abbrev Ask (M : Type) : Type := Nat × Bool × (Nat → Option (Nat × M))

/-- The first mark at `from_` or after that `pred` accepts, among a
value's items counted from `at_`: a kid all before `from_`, or with none
that may be one, isn't asked. -/
def firstAmong (pred : M → Bool) (kids : Array (Ask M)) : List (M ⊕ Nat) → Nat → Nat → Option (Nat × M)
  | [], _, _ => none
  | .inl m :: rest, at_, from_ =>
    if from_ ≤ at_ && pred m then some (at_, m) else firstAmong pred kids rest (at_ + 1) from_
  | .inr k :: rest, at_, from_ =>
    match kids[k]? with
    | none => firstAmong pred kids rest at_ from_
    | some (count, may, ask) =>
      if may && from_ < at_ + count then
        match ask (from_ - at_) with
        | some x => some (at_ + x.1, x.2)
        | none => firstAmong pred kids rest (at_ + count) from_
      else firstAmong pred kids rest (at_ + count) from_

/-- The last mark before `before` that `pred` accepts, among a value's
items counted from `at_`: what's at `before` or after isn't looked at,
and a kid with none that may be one isn't asked. -/
def lastAmong (pred : M → Bool) (kids : Array (Ask M)) : List (M ⊕ Nat) → Nat → Nat → Option (Nat × M)
  | [], _, _ => none
  | .inl m :: rest, at_, before =>
    if before ≤ at_ then none
    else
      match lastAmong pred kids rest (at_ + 1) before with
      | some x => some x
      | none => if pred m then some (at_, m) else none
  | .inr k :: rest, at_, before =>
    if before ≤ at_ then none
    else
      match kids[k]? with
      | none => lastAmong pred kids rest at_ before
      | some (count, may, ask) =>
        match lastAmong pred kids rest (at_ + count) before with
        | some x => some x
        | none => if may then (ask (before - at_)).map fun x => (at_ + x.1, x.2) else none

omit [Notes M N] in
theorem firstAmong_eq (pred : M → Bool) (kids : Array (Ask M)) (kidMarks : Nat → List M)
    (hnone : ∀ k, kids[k]? = none → kidMarks k = [])
    (hsome : ∀ k e, kids[k]? = some e → e.1 = (kidMarks k).length ∧
      (e.2.1 = false → ∀ m ∈ kidMarks k, pred m = false) ∧ ∀ from_, e.2.2 from_ = firstFrom pred (kidMarks k) 0 from_) :
    ∀ (items : List (M ⊕ Nat)) (at_ from_ : Nat),
      firstAmong pred kids items at_ from_ = firstFrom pred (expand kidMarks items) at_ from_
  | [], _, _ => rfl
  | .inl m :: rest, at_, from_ => by
    simp only [firstAmong, expand, firstFrom, firstAmong_eq pred kids kidMarks hnone hsome rest]
  | .inr k :: rest, at_, from_ => by
    simp only [firstAmong, expand, firstFrom_append]
    cases hk : kids[k]? with
    | none =>
      simp only [hnone k hk, firstFrom, List.length_nil, Nat.add_zero]
      exact firstAmong_eq pred kids kidMarks hnone hsome rest at_ from_
    | some e =>
      obtain ⟨count, may, ask⟩ := e
      obtain ⟨hcount, hmay, hask⟩ := hsome k _ hk
      simp only at hcount hmay hask
      have rest_eq := firstAmong_eq pred kids kidMarks hnone hsome rest (at_ + count) from_
      rw [hcount] at rest_eq
      have shifted := firstFrom_shift pred (kidMarks k) at_ 0 from_
      rw [Nat.add_zero] at shifted
      simp only []
      split
      · rw [shifted, hask, ← hcount]
        cases firstFrom pred (kidMarks k) 0 (from_ - at_) with
        | some x => rfl
        | none => simpa [hcount] using rest_eq
      · next skip =>
        have none : firstFrom pred (kidMarks k) at_ from_ = none := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Nat.not_lt] at skip
          cases hm : may with
          | false => exact firstFrom_none pred _ _ _ (hmay hm)
          | true => exact firstFrom_before pred _ _ _ (by rw [← hcount]; exact skip hm)
        rw [none]
        simpa [hcount] using rest_eq

omit [Notes M N] in
theorem lastAmong_eq (pred : M → Bool) (kids : Array (Ask M)) (kidMarks : Nat → List M)
    (hnone : ∀ k, kids[k]? = none → kidMarks k = [])
    (hsome : ∀ k e, kids[k]? = some e → e.1 = (kidMarks k).length ∧
      (e.2.1 = false → ∀ m ∈ kidMarks k, pred m = false) ∧
      ∀ before, e.2.2 before = lastBefore pred (kidMarks k) 0 before) :
    ∀ (items : List (M ⊕ Nat)) (at_ before : Nat),
      lastAmong pred kids items at_ before = lastBefore pred (expand kidMarks items) at_ before
  | [], _, _ => rfl
  | .inl m :: rest, at_, before => by
    simp only [lastAmong, expand, lastBefore]
    split
    · next after =>
      have : ¬ at_ < before := by omega
      simp only [lastBefore_after pred _ (at_ + 1) before (by omega), this, decide_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
    · next within =>
      have : at_ < before := by omega
      simp only [lastAmong_eq pred kids kidMarks hnone hsome rest, this, decide_true, Bool.true_and]
  | .inr k :: rest, at_, before => by
    simp only [lastAmong, expand, lastBefore_append]
    split
    · next after =>
      simp only [lastBefore_after pred _ (at_ + (kidMarks k).length) before (by omega),
        lastBefore_after pred _ at_ before after]
    · cases hk : kids[k]? with
      | none =>
        simp only [hnone k hk, lastBefore, List.length_nil, Nat.add_zero]
        rw [lastAmong_eq pred kids kidMarks hnone hsome rest at_ before]
        cases lastBefore pred (expand kidMarks rest) at_ before <;> rfl
      | some e =>
        obtain ⟨count, may, ask⟩ := e
        obtain ⟨hcount, hmay, hask⟩ := hsome k _ hk
        simp only at hcount hmay hask
        have shifted := lastBefore_shift pred (kidMarks k) at_ 0 before
        rw [Nat.add_zero] at shifted
        simp only []
        rw [lastAmong_eq pred kids kidMarks hnone hsome rest (at_ + count) before, hcount]
        cases lastBefore pred (expand kidMarks rest) (at_ + (kidMarks k).length) before with
        | some x => rfl
        | none =>
          simp only []
          cases hm : may with
          | false => simp [lastBefore_none pred _ at_ before (hmay hm)]
          | true => simp [shifted, hask]

/-! ## What a value keeps of its marks is true -/

/-- A kid's marks, by where among the kids asked it is. -/
def Chose.kidMarks (kids : List (Chose M N)) (k : Nat) : List M :=
  ((kids[k]?).map fun c => (Tree.top c).full.marks).getD []

/-- What a value that chose keeps of its marks is true, of it and of
every value under it: its boxes' marks, whole, are its items with each
kid's marks at its slot, and its count and its note are its items'. -/
inductive Chose.Reads : Chose M N → Prop
  | node (c : Choice M N) (kids : List (Chose M N))
      (marks : c.full.marks = expand (Chose.kidMarks kids) c.items)
      (count : c.marks = countItems (fun k => ((kids[k]?).map fun c => (Tree.top c).marks).getD 0) c.items)
      (note : c.note =
        Notes.ofItems (fun k => ((kids[k]?).map fun c => (Tree.top c).note).getD (Notes.none M)) c.items)
      (each : ∀ k ∈ kids, Chose.Reads k) : Chose.Reads (.node c kids)

theorem Chose.blank_reads : (Chose.blank : Chose M N).Reads :=
  .node _ _ rfl rfl rfl (fun _ h => by cases h)

/-- What's built of a value's own boxes keeps its marks truly, where
each kid it asks does. -/
theorem Fit.build_reads (box : Box M) (kid : Nat → Pixels → Pixels → Fit M N) (room ribbon : Pixels)
    (h : ∀ i room ribbon, (kid i room ribbon).1.Reads) : (Fit.build box kid room ribbon).1.Reads := by
  have each := Box.chooseBy_kids Fit.extent kid (fun x : Nat × Fit M N => x.2.1.Reads) (fun i room ribbon => h i room ribbon)
    box room ribbon .none (by simp [Asked.none])
  simp only [Fit.build]
  refine .node _ _ ?_ ?_ ?_ ?_
  · simp only [Box.marks_fill]
    congr 1
    funext k
    simp only [Chose.kidMarks, List.getElem?_toArray, List.getElem?_map, Option.map_map]
    rfl
  · simp only []
    congr 1
    funext k
    simp only [List.getElem?_toArray, List.getElem?_map, Option.map_map]
    rfl
  · simp only []
    congr 1
    funext k
    simp only [List.getElem?_toArray, List.getElem?_map, Option.map_map]
    rfl
  · intro k hk
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
    exact each x (by simpa using hx)

/-- What a value chooses keeps its marks truly. -/
theorem Fit.of_reads : ∀ (t : Tree (Sized M)) (room ribbon : Pixels), (Fit.of t room ribbon : Fit M N).1.Reads := by
  refine Tree.induct fun s kids ih => ?_
  intro room ribbon
  rw [Fit.of_node]
  refine Fit.build_reads _ _ _ _ fun i room ribbon => ?_
  simp only [Fit.hook, List.getElem?_toArray, List.getElem?_map]
  cases hk : kids[i]? with
  | none => exact Chose.blank_reads
  | some k => exact ih k (List.mem_of_getElem? hk) room ribbon

/-- A value's count is how many marks its boxes have, whole. -/
theorem Chose.Reads.count : ∀ c : Chose M N, c.Reads → (Tree.top c).marks = (Tree.top c).full.marks.length := by
  refine Tree.induct fun c kids ih => ?_
  intro reads
  cases reads with
  | node _ _ marks count note each =>
    simp only [Tree.top_node]
    rw [count, marks, ← countItems_expand]
    congr 1
    funext k
    simp only [Chose.kidMarks]
    cases hk : kids[k]? with
    | none => rfl
    | some kc => exact ih kc (List.mem_of_getElem? hk) (each kc (List.mem_of_getElem? hk))

/-! ## Finding a mark, value by value -/

/-- That `may` says truly of a note whether any of the marks it's of may
be one `pred` accepts: where it says a mark's note has none, `pred`
doesn't accept the mark; and where it says two lots' note has none, it
says so of each lot's. -/
structure Skips (pred : M → Bool) (may : N → Bool) : Prop where
  note : ∀ m : M, may (Notes.note m) = false → pred m = false
  join : ∀ a b : N, may (Notes.join M a b) = false → may a = false ∧ may b = false

theorem Skips.items {pred : M → Bool} {may : N → Bool} (sk : Skips pred may) (kidNote : Nat → N)
    (kidMarks : Nat → List M) (h : ∀ k, may (kidNote k) = false → ∀ m ∈ kidMarks k, pred m = false) :
    ∀ items : List (M ⊕ Nat), may (Notes.ofItems kidNote items) = false →
      ∀ m ∈ expand kidMarks items, pred m = false
  | [], _, _, hm => by cases hm
  | .inl x :: rest, hn, m, hm => by
    obtain ⟨hx, hrest⟩ := sk.join _ _ hn
    rcases List.mem_cons.mp hm with rfl | hm
    · exact sk.note _ hx
    · exact Skips.items sk kidNote kidMarks h rest hrest m hm
  | .inr k :: rest, hn, m, hm => by
    obtain ⟨hk, hrest⟩ := sk.join _ _ hn
    rcases List.mem_append.mp hm with hm | hm
    · exact h k hk m hm
    · exact Skips.items sk kidNote kidMarks h rest hrest m hm

/-- Where a value's note says it has none, none of its marks is one
`pred` accepts. -/
theorem Chose.skipped {pred : M → Bool} {may : N → Bool} (sk : Skips pred may) : ∀ c : Chose M N, c.Reads →
    may (Tree.top c).note = false → ∀ m ∈ (Tree.top c).full.marks, pred m = false := by
  refine Tree.induct fun c kids ih => ?_
  intro reads none
  cases reads with
  | node _ _ marks count note each =>
    simp only [Tree.top_node] at none ⊢
    rw [marks]
    rw [note] at none
    refine sk.items _ _ (fun k hk m hm => ?_) c.items none
    simp only [Chose.kidMarks] at hm
    cases hkc : kids[k]? with
    | none => simp [hkc] at hm
    | some kc =>
      rw [hkc] at hk hm
      exact ih kc (List.mem_of_getElem? hkc) (each kc (List.mem_of_getElem? hkc)) hk m hm

mutual
/-- The first mark of a value's boxes, at a position or after, that
`pred` accepts, with its position among them: found by going only into
the values it may be in. -/
def Chose.first (pred : M → Bool) (may : N → Bool) : Chose M N → Nat → Option (Nat × M)
  | .node c kids, from_ => firstAmong pred (Chose.firsts pred may kids).toArray c.items 0 from_

def Chose.firsts (pred : M → Bool) (may : N → Bool) : List (Chose M N) → List (Ask M)
  | [] => []
  | k :: ks =>
    ((Tree.top k).marks, may (Tree.top k).note, fun from_ => Chose.first pred may k from_) ::
      Chose.firsts pred may ks
end

mutual
/-- The last mark of a value's boxes, before a position, that `pred`
accepts, with its position among them. -/
def Chose.last (pred : M → Bool) (may : N → Bool) : Chose M N → Nat → Option (Nat × M)
  | .node c kids, before => lastAmong pred (Chose.lasts pred may kids).toArray c.items 0 before

def Chose.lasts (pred : M → Bool) (may : N → Bool) : List (Chose M N) → List (Ask M)
  | [] => []
  | k :: ks =>
    ((Tree.top k).marks, may (Tree.top k).note, fun before => Chose.last pred may k before) ::
      Chose.lasts pred may ks
end

omit [Notes M N] in
theorem Chose.firsts_eq (pred : M → Bool) (may : N → Bool) : ∀ kids : List (Chose M N),
    Chose.firsts pred may kids = kids.map fun k =>
      ((Tree.top k).marks, may (Tree.top k).note, fun from_ => Chose.first pred may k from_)
  | [] => rfl
  | k :: ks => by simp [Chose.firsts, Chose.firsts_eq pred may ks]

omit [Notes M N] in
theorem Chose.lasts_eq (pred : M → Bool) (may : N → Bool) : ∀ kids : List (Chose M N),
    Chose.lasts pred may kids = kids.map fun k =>
      ((Tree.top k).marks, may (Tree.top k).note, fun before => Chose.last pred may k before)
  | [] => rfl
  | k :: ks => by simp [Chose.lasts, Chose.lasts_eq pred may ks]

/-- What's found value by value is what looking through every mark of
the whole finds. -/
theorem Chose.first_marks {pred : M → Bool} {may : N → Bool} (sk : Skips pred may) : ∀ c : Chose M N, c.Reads →
    ∀ from_, c.first pred may from_ = firstFrom pred (Tree.top c).full.marks 0 from_ := by
  refine Tree.induct fun c kids ih => ?_
  intro reads from_
  have all := reads
  cases reads with
  | node _ _ marks count note each =>
    rw [Chose.first, Chose.firsts_eq, Tree.top_node, marks]
    refine firstAmong_eq pred _ (Chose.kidMarks kids) (fun k hk => ?_) (fun k e hk => ?_) c.items 0 from_
    · simp only [List.getElem?_toArray, List.getElem?_map, Option.map_eq_none_iff] at hk
      simp [Chose.kidMarks, hk]
    · simp only [List.getElem?_toArray, List.getElem?_map] at hk
      cases hkc : kids[k]? with
      | none => simp [hkc] at hk
      | some kc =>
        rw [hkc] at hk
        cases hk
        have mem := List.mem_of_getElem? hkc
        simp only [Chose.kidMarks, hkc, Option.map_some, Option.getD_some]
        exact ⟨Chose.Reads.count kc (each kc mem), Chose.skipped sk kc (each kc mem), ih kc mem (each kc mem)⟩

theorem Chose.last_marks {pred : M → Bool} {may : N → Bool} (sk : Skips pred may) : ∀ c : Chose M N, c.Reads →
    ∀ before, c.last pred may before = lastBefore pred (Tree.top c).full.marks 0 before := by
  refine Tree.induct fun c kids ih => ?_
  intro reads before
  cases reads with
  | node _ _ marks count note each =>
    rw [Chose.last, Chose.lasts_eq, Tree.top_node, marks]
    refine lastAmong_eq pred _ (Chose.kidMarks kids) (fun k hk => ?_) (fun k e hk => ?_) c.items 0 before
    · simp only [List.getElem?_toArray, List.getElem?_map, Option.map_eq_none_iff] at hk
      simp [Chose.kidMarks, hk]
    · simp only [List.getElem?_toArray, List.getElem?_map] at hk
      cases hkc : kids[k]? with
      | none => simp [hkc] at hk
      | some kc =>
        rw [hkc] at hk
        cases hk
        have mem := List.mem_of_getElem? hkc
        simp only [Chose.kidMarks, hkc, Option.map_some, Option.getD_some]
        exact ⟨Chose.Reads.count kc (each kc mem), Chose.skipped sk kc (each kc mem), ih kc mem (each kc mem)⟩

/-! ## What's fitted -/

/-- What's fitted keeps its marks truly; what its top chose is its boxes
chosen, whole; and what's placed has those marks, in their order, and
every measure true. -/
theorem Laid.of_reads {own : L → List (Box M) → Box M} (plain : Plain own) (give : Pixels → Extent → Extent)
    (t : Tree L) (room ribbon : Pixels) :
    (Laid.of give own t room ribbon : Laid M N).chose.Reads ∧
      (Tree.top (Laid.of give own t room ribbon : Laid M N).chose).full = (Laid.of give own t room ribbon : Laid M N).chosen ∧
      (Laid.of give own t room ribbon : Laid M N).placed.sound = true ∧
      (Laid.of give own t room ribbon : Laid M N).placed.rooms.map (·.1) =
        (Laid.of give own t room ribbon : Laid M N).chosen.marks := by
  obtain ⟨r, rb, chose, choice⟩ := Fit.top_whole (N := N) plain t room ribbon
  refine ⟨?_, ?_, Box.place_sound _ _, Box.place_marks _ _⟩
  · show (Fit.top (none : Option (Hint L M N)) (sizes own t) room ribbon).1.Reads
    rw [chose]
    exact Fit.of_reads _ _ _
  · show (Tree.top (Fit.top (none : Option (Hint L M N)) (sizes own t) room ribbon).1).full = _
    rw [chose, Chose.of_full plain, choice]
    rfl

end Deui.Boxes
