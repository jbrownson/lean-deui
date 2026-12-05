import Progred.Model
import Deui.Scroll

/-!
The document's parts, as a list that the model's edits edit: an entry
written is its part replaced, an entry added or taken away is a part
inserted or deleted, where it is among the entries, and a new root is the
parts taken out and the new ones put in. Nothing is compared: an edit says
which part it's of.
-/

namespace Progred.Entries

open Progred Deui Display

/-- The parts' edit structure: a part is replaced, or written within. -/
abbrev Parts : EditStructure := runs Entry.edits

def part (x : Position × Value) : Entry := .entry x.1 x.2

theorem entries_some (root : Option Value) (items : Elements)
    (h : notebookEntries? root = some items) : entries root = items.toList.map part ++ [.end_] := by
  have e : (fun x : Position × Value => match x with | (p, w) => Entry.entry p w) = part := by
    funext x; cases x; rfl
  simp only [entries, h]
  rw [e]

theorem entries_none (root : Option Value) (h : notebookEntries? root = none) : entries root = [.whole root] := by
  simp only [entries, h]

theorem entries_ne_isa : (Kinds.entries == Kinds.isa) = false := by decide

/-- A value is a notebook with entries: its kind is notebook, and its
entries field is that list. -/
theorem notebook_iff (v : Value) (items : Elements) :
    notebookEntries? (some v) = some items ↔
      v.kind? = some Kinds.notebook ∧ v.field? Kinds.entries = some (.list items) := by
  simp only [notebookEntries?]
  constructor
  · intro h
    by_cases hk : (v.kind? == some Kinds.notebook) = true
    · simp only [hk, ite_true] at h
      cases hf : v.field? Kinds.entries with
      | none => simp [hf] at h
      | some w =>
        cases w with
        | list its =>
          simp only [hf, Option.some.injEq] at h
          exact ⟨by simpa using hk, by rw [h]⟩
        | cell _ => simp [hf] at h
        | blob _ => simp [hf] at h
        | record _ => simp [hf] at h
    · simp [hk] at h
  · intro ⟨hk, hf⟩
    simp [hk, hf]

/-- A root notebook with its entries replaced is a notebook with those
entries. -/
theorem notebookEntries_withEntries (root : Option Value) (old items : Elements)
    (h : notebookEntries? root = some old) : notebookEntries? (Model.withEntries root items) = some items := by
  cases root with
  | none => simp [notebookEntries?] at h
  | some v =>
    obtain ⟨hk0, hf0⟩ := (notebook_iff v old).mp h
    cases v with
    | record fields =>
      let g : CellId → Value → Value := fun l v => if l == Kinds.entries then Value.list items else v
      -- The kind is read as it was, and the entries are the new ones.
      have hk : (fields.mapValues g).get? Kinds.isa = fields.get? Kinds.isa := by
        rw [Ordered.get?_mapValues]
        cases fields.get? Kinds.isa with
        | none => rfl
        | some x =>
          simp only [Option.map, g, show (Kinds.isa == Kinds.entries) = false by decide]
          rfl
      have he : (fields.mapValues g).get? Kinds.entries = some (Value.list items) := by
        have was : fields.get? Kinds.entries = some (.list old) := hf0
        rw [Ordered.get?_mapValues, was]
        simp [g]
      have hkind : (Value.record (fields.mapValues g)).kind? = some Kinds.notebook := by
        rw [← hk0]
        simp only [Value.kind?, Value.field?, hk]
      show notebookEntries? (some (Value.record (fields.mapValues g))) = some items
      exact (notebook_iff _ items).mpr ⟨hkind, by simp only [Value.field?, he]⟩
    | cell _ => simp [Value.field?] at hf0
    | blob _ => simp [Value.field?] at hf0
    | list _ => simp [Value.field?] at hf0

theorem entries_changed (root : Option Value) (items : Elements)
    (f : Elements → Elements) (h : notebookEntries? root = some items) :
    entries (Model.entriesChanged root f) = (f items).toList.map part ++ [.end_] := by
  simp only [Model.entriesChanged, h]
  exact entries_some _ _ (notebookEntries_withEntries root items (f items) h)

theorem entries_unchanged (root : Option Value) (f : Elements → Elements)
    (h : notebookEntries? root = none) : Model.entriesChanged root f = root := by
  simp only [Model.entriesChanged, h]

/-- The value at `i` changed is that part replaced. -/
theorem modifyAt_map {allows : Position → Prop} (f : Value → Value) :
    (items : Items allows) → (i : Nat) → (x : Position × Value) → items.toList[i]? = some x → (tail : List Entry) →
      (items.modifyAt f i).toList.map part ++ tail =
        Lists.update Parts (items.toList.map part ++ tail) i [.replace (.entry x.1 (f x.2))]
  | .nil, _, _, h, _ => by simp at h
  | .cons _ _ _ _, 0, x, h, _ => by
    simp only [Ordered.toList, List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rfl
  | .cons _ _ _ rest, i + 1, x, h, tail => by
    simp only [Ordered.toList, List.getElem?_cons_succ] at h
    simp only [Ordered.modifyAt, Ordered.toList, List.map, List.cons_append, Lists.update]
    exact congrArg (_ :: ·) (modifyAt_map f rest i x h tail)

/-- And the entry at `i` written within is that part written within. -/
theorem writtenAt_map {allows : Position → Prop} (rel : List Step) (w : Option Value) :
    (items : Items allows) → (i : Nat) → (x : Position × Value) → items.toList[i]? = some x → (tail : List Entry) →
      (items.modifyAt (·.written rel w) i).toList.map part ++ tail =
        Lists.update Parts (items.toList.map part ++ tail) i [.write rel w]
  | .nil, _, _, h, _ => by simp at h
  | .cons _ _ _ _, 0, _, _, _ => rfl
  | .cons _ _ _ rest, i + 1, x, h, tail => by
    simp only [Ordered.toList, List.getElem?_cons_succ] at h
    simp only [Ordered.modifyAt, Ordered.toList, List.map, List.cons_append, Lists.update]
    exact congrArg (_ :: ·) (writtenAt_map rel w rest i x h tail)

/-- With no entry at `i`, nothing is changed. -/
theorem modifyAt_none {allows : Position → Prop} (f : Value → Value) :
    (items : Items allows) → (i : Nat) → items.toList[i]? = none → items.modifyAt f i = items
  | .nil, _, _ => rfl
  | .cons _ _ _ _, 0, h => by simp [Ordered.toList] at h
  | .cons _ _ _ rest, i + 1, h => by
    simp only [Ordered.toList, List.getElem?_cons_succ] at h
    simp only [Ordered.modifyAt, modifyAt_none f rest i h]

/-- A part put in where an entry lands. -/
theorem insert_take (xs : List (Position × Value)) (i : Nat) (y : Position × Value) (h : i ≤ xs.length)
    (tail : List Entry) :
    Lists.insert (xs.map part ++ tail) i (part y) = (xs.take i ++ y :: xs.drop i).map part ++ tail := by
  induction xs generalizing i with
  | nil =>
    have : i = 0 := by simpa using h
    subst this
    cases tail <;> rfl
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.map, List.cons_append, Lists.insert, List.take_succ_cons, List.drop_succ_cons]
      exact congrArg (_ :: ·) (ih i (by simpa using h))

/-- A part replaced where an entry takes another's place. -/
theorem replace_take (xs : List (Position × Value)) (i : Nat) (x y : Position × Value) (h : xs[i]? = some x)
    (tail : List Entry) :
    Lists.update Parts (xs.map part ++ tail) i [.replace (part y)] =
      (xs.take i ++ y :: xs.drop (i + 1)).map part ++ tail := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x0 rest ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      simp only [List.map, List.cons_append, Lists.update, List.take_succ_cons, List.drop_succ_cons]
      exact congrArg (_ :: ·) (ih i h)

theorem remove_eraseIdx {A : Type} (xs : List A) (i : Nat) : Lists.remove xs i = xs.eraseIdx i := by
  induction xs generalizing i with
  | nil => rfl
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ i => simp [Lists.remove, ih]

/-- The edits one edit of the model makes to the parts, from the model
before it. -/
def edits (m : Model) : Model.Edit → List (Lists.Edit.of Parts)
  | .change (.entry i v) =>
    match notebookEntries? m.doc.root with
    | some items =>
      match items.nth? i with
      | some x => [.update i [.replace (.entry x.1 v)]]
      | none => []
    | none => []
  | .change (.entryAt i rel w) =>
    match notebookEntries? m.doc.root with
    | some items =>
      match items.nth? i with
      | some _ => [.update i [.write rel w]]
      | none => []
    | none => []
  | .change (.rootAt rel w) =>
    -- A root that isn't a notebook, before or after, is the one part written.
    match notebookEntries? m.doc.root, notebookEntries? (m.doc.root.map fun v => v.written rel w) with
    | none, none => [.update 0 [.write rel w]]
    | _, _ => Lists.diff Parts (entries m.doc.root) (entries (m.doc.root.map fun v => v.written rel w))
  | .change (.entryIn p v) =>
    -- Where the entry lands among the entries, in place of one or not.
    match notebookEntries? m.doc.root with
    | some items =>
      let land := items.landing p
      if land.2 then [.update land.1 [.replace (.entry p v)]] else [.insert land.1 (.entry p v)]
    | none => []
  | .change (.entryOut i) =>
    match notebookEntries? m.doc.root with
    | some items => if i < items.size then [.delete i] else []
    | none => []
  | .change (.root r) => Lists.diff Parts (entries m.doc.root) (entries r)
  | .change (.document d) => Lists.diff Parts (entries m.doc.root) (entries d.root)
  | _ => []

/-- They take the parts to the parts of the edited model. -/
theorem edits_ok (m : Model) (e : Model.Edit) :
    Lists.patch Parts (edits m e) (entries m.doc.root) = entries (e.apply m).doc.root := by
  cases e with
  | rest new => rfl
  | change c =>
    cases c with
    | entry i v =>
      show Lists.patch Parts (edits m (.change (.entry i v))) (entries m.doc.root) =
        entries (Model.entriesChanged m.doc.root fun items => Model.replaceAt items i v)
      cases hn : notebookEntries? m.doc.root with
      | none => simp only [edits, hn, entries_unchanged _ _ hn]; rfl
      | some items =>
        rw [entries_changed _ items _ hn, entries_some _ _ hn]
        cases hi : items.toList[i]? with
        | none => simp only [edits, hn, Ordered.nth?_eq, hi, Model.replaceAt, modifyAt_none _ items i hi]; rfl
        | some x =>
          simp only [edits, hn, Ordered.nth?_eq, hi]
          exact (modifyAt_map (fun _ => v) items i x hi [.end_]).symm
    | entryAt i rel w =>
      show Lists.patch Parts (edits m (.change (.entryAt i rel w))) (entries m.doc.root) =
        entries (Model.entriesChanged m.doc.root fun items => Model.writtenAt items i rel w)
      cases hn : notebookEntries? m.doc.root with
      | none => simp only [edits, hn, entries_unchanged _ _ hn]; rfl
      | some items =>
        rw [entries_changed _ items _ hn, entries_some _ _ hn]
        cases hi : items.toList[i]? with
        | none => simp only [edits, hn, Ordered.nth?_eq, hi, Model.writtenAt, modifyAt_none _ items i hi]; rfl
        | some x =>
          simp only [edits, hn, Ordered.nth?_eq, hi]
          exact (writtenAt_map rel w items i x hi [.end_]).symm
    | rootAt rel w =>
      show Lists.patch Parts (edits m (.change (.rootAt rel w))) (entries m.doc.root) =
        entries (m.doc.root.map fun v => v.written rel w)
      cases hn : notebookEntries? m.doc.root with
      | some items => simp only [edits, hn]; exact Lists.diff_ok Parts _ _
      | none =>
        cases hn' : notebookEntries? (m.doc.root.map fun v => v.written rel w) with
        | some items => simp only [edits, hn, hn']; exact Lists.diff_ok Parts _ _
        | none =>
          simp only [edits, hn, hn', entries_none _ hn, entries_none _ hn']
          rfl
    | entryIn p v =>
      show Lists.patch Parts (edits m (.change (.entryIn p v))) (entries m.doc.root) =
        entries (Model.entriesChanged m.doc.root fun items => items.set p trivial v)
      cases hn : notebookEntries? m.doc.root with
      | none => simp only [edits, hn, entries_unchanged _ _ hn]; rfl
      | some items =>
        rw [entries_changed _ items _ hn, entries_some _ _ hn, Ordered.toList_set]
        obtain ⟨h1, h2, h3⟩ := Sorted.landing_ok p v items.toList
        simp only [edits, hn, Ordered.landing_eq]
        generalize Sorted.landing p items.toList = land at h1 h2 h3
        obtain ⟨i, taken⟩ := land
        cases taken with
        | false =>
          simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at h2 ⊢
          rw [h2]
          exact insert_take items.toList i (p, v) h1 [.end_]
        | true =>
          obtain ⟨c, hc, _⟩ := h3 rfl
          simp only [ite_true] at h2 ⊢
          rw [h2]
          exact replace_take items.toList i (p, c) (p, v) hc [.end_]
    | entryOut i =>
      show Lists.patch Parts (edits m (.change (.entryOut i))) (entries m.doc.root) =
        entries (Model.entriesChanged m.doc.root fun items => items.eraseAt (fun _ _ _ _ => trivial) i)
      cases hn : notebookEntries? m.doc.root with
      | none => simp only [edits, hn, entries_unchanged _ _ hn]; rfl
      | some items =>
        rw [entries_changed _ items _ hn, entries_some _ _ hn, Ordered.toList_eraseAt, ← remove_eraseIdx]
        by_cases hi : i < items.toList.length
        · simp only [edits, hn, Ordered.size_eq, hi, ite_true]
          show Lists.remove (items.toList.map part ++ [.end_]) i = _
          rw [Lists.Scrolled.remove_append_of_lt _ _ _ (by simpa using hi), Lists.map_remove]
        · simp only [edits, hn, Ordered.size_eq, hi, ite_false]
          rw [Lists.Scrolled.remove_past items.toList i (by omega)]
          rfl
    | root r => exact Lists.diff_ok Parts _ _
    | document d => exact Lists.diff_ok Parts _ _
    | cell _ _ => rfl
    | select _ => rfl
    | folds _ => rfl
    | results _ => rfl
    | layouts _ => rfl
    | scroll _ => rfl
    | size _ _ => rfl

end Progred.Entries
