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

/-- A root notebook is a record with its entries a field, and with other
entries there it's a notebook with those. -/
theorem notebook_record (root : Option Value) (items : Elements) (h : notebookEntries? root = some items) :
    ∃ fields : Record, root = some (.record fields) ∧ fields.get? Kinds.entries = some (.list items) ∧
      ∀ others : Elements,
        notebookEntries? (some (.record (fields.set Kinds.entries trivial (.list others)))) = some others := by
  cases root with
  | none => simp [notebookEntries?] at h
  | some v =>
    obtain ⟨kind, field⟩ := (notebook_iff v items).mp h
    cases v with
    | record fields =>
      refine ⟨fields, rfl, field, fun others => (notebook_iff _ others).mpr ⟨?_, ?_⟩⟩
      · rw [← kind]
        have isa : Kinds.isa ≠ Kinds.entries := by decide
        simp only [Value.kind?, Value.field?, Ordered.get?_set_other _ _ _ _ _ isa]
      · simp only [Value.field?, Ordered.get?_set_same]
    | cell _ => simp [Value.field?] at field
    | blob _ => simp [Value.field?] at field
    | list _ => simp [Value.field?] at field

/-- A notebook's entries with a write at one's position, or beneath it:
the entry set, taken away, or written within. -/
def itemsWritten (items : Elements) (p : Position) (rel : TreePath) (w : Option Value) : Elements :=
  match rel, w with
  | [], some v => items.set p trivial v
  | [], none => items.erase (fun _ _ _ _ => trivial) p
  | r :: rest, _ =>
    match items.get? p with
    | some e => items.set p trivial (e.written (r :: rest) w)
    | none => items

/-- A list written at an element's position, or beneath it. -/
theorem list_written (items : Elements) (p : Position) (rel : TreePath) (w : Option Value) :
    (Value.list items).written (.element p :: rel) w = .list (itemsWritten items p rel w) := by
  cases rel with
  | nil => cases w <;> rfl
  | cons r rest =>
    simp only [itemsWritten]
    cases got : items.get? p with
    | none => exact Value.written_step_none _ _ _ _ _ got
    | some e =>
      have step : (Value.list items).step? (.element p) = some e := got
      rw [Value.written_step _ _ _ _ _ e step]
      rfl

/-- **A root notebook written at an entry's position, or beneath it, is a
notebook with its entries so written.** -/
theorem notebook_written (root : Option Value) (items : Elements) (h : notebookEntries? root = some items)
    (p : Position) (rel : TreePath) (w : Option Value) :
    notebookEntries? (root.map fun v => v.written (.key Kinds.entries :: .element p :: rel) w) =
      some (itemsWritten items p rel w) := by
  obtain ⟨fields, rfl, field, others⟩ := notebook_record root items h
  have step : (Value.record fields).step? (.key Kinds.entries) = some (.list items) := field
  simp only [Option.map_some]
  rw [Value.written_step _ _ _ _ _ _ step, list_written]
  exact others _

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

/-- A part written within where its entry is. -/
theorem write_take (xs : List (Position × Value)) (i : Nat) (x : Position × Value) (h : xs[i]? = some x)
    (rel : TreePath) (w : Option Value) (tail : List Entry) :
    Lists.update Parts (xs.map part ++ tail) i [.write rel w] =
      (xs.take i ++ (x.1, x.2.written rel w) :: xs.drop (i + 1)).map part ++ tail := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x0 rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      rfl
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      simp only [List.map, List.cons_append, Lists.update, List.take_succ_cons, List.drop_succ_cons]
      exact congrArg (_ :: ·) (ih i h)

/-- The parts taken out, and a root's put in: for a write that isn't
within one entry. -/
def whole (old new : Option Value) : List (Lists.Edit.of Parts) := Lists.diff Parts (entries old) (entries new)

/-- The edits one edit of the model makes to the parts, from the model
before it. A write under the root says which part it's of by where it is:
at an entry's position, that entry put in, replaced or taken away; beneath
one, that entry written within. -/
def edits (m : Model) : Model.Edit → List (Lists.Edit.of Parts)
  | .change (.write ⟨.root, steps⟩ w) =>
    let after (_ : Unit) : Option Value := (m.doc.written ⟨.root, steps⟩ w).root
    match notebookEntries? m.doc.root, steps with
    | some items, .key k :: .element p :: rel =>
      if k == Kinds.entries then
        -- Where the entry is among the entries, or lands among them.
        let land := items.landing p
        match rel, w with
        | [], some v => if land.2 then [.update land.1 [.replace (.entry p v)]] else [.insert land.1 (.entry p v)]
        | [], none => if land.2 then [.delete land.1] else []
        | r :: rest, _ => if land.2 then [.update land.1 [.write (r :: rest) w]] else []
      else whole m.doc.root (after ())
    | none, _ :: _ =>
      -- A root that isn't a notebook, before or after, is the one part written.
      match notebookEntries? (after ()) with
      | none => [.update 0 [.write steps w]]
      | some _ => whole m.doc.root (after ())
    | _, _ => whole m.doc.root (after ())
  | .change (.document d _) => Lists.diff Parts (entries m.doc.root) (entries d.root)
  | _ => []

/-- A write at an entry's position, or beneath it, is its part's edit. -/
theorem entry_edits (items : Elements) (p : Position) (rel : TreePath) (w : Option Value) :
    Lists.patch Parts
        (let land := items.landing p
         match rel, w with
         | [], some v => if land.2 then [.update land.1 [.replace (.entry p v)]] else [.insert land.1 (.entry p v)]
         | [], none => if land.2 then [.delete land.1] else []
         | r :: rest, _ => if land.2 then [.update land.1 [.write (r :: rest) w]] else [])
        (items.toList.map part ++ [.end_]) =
      (itemsWritten items p rel w).toList.map part ++ [.end_] := by
  cases taken : (items.landing p).2 with
  | false =>
    have absent := Ordered.get?_of_landing_false items p taken
    cases rel with
    | nil =>
      cases w with
      | none =>
        simp only [taken, itemsWritten, Ordered.erase_absent items p _ absent]
        rfl
      | some v =>
        simp only [taken, itemsWritten, Ordered.toList_set]
        obtain ⟨h1, h2, _⟩ := Sorted.landing_ok p v items.toList
        rw [← Ordered.landing_eq, taken] at h2
        rw [← Ordered.landing_eq] at h1
        simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at h2 ⊢
        rw [h2]
        exact insert_take items.toList _ (p, v) h1 [.end_]
    | cons r rest =>
      simp only [taken, itemsWritten, absent]
      rfl
  | true =>
    obtain ⟨c, here, got⟩ := Ordered.of_landing_true items p taken
    have placed : ∀ x : Value, (items.set p trivial x).toList =
        items.toList.take (items.landing p).1 ++ (p, x) :: items.toList.drop ((items.landing p).1 + 1) := by
      intro x
      obtain ⟨_, h2, _⟩ := Sorted.landing_ok p x items.toList
      rw [← Ordered.landing_eq, taken] at h2
      simpa [Ordered.toList_set] using h2
    cases rel with
    | nil =>
      cases w with
      | none =>
        simp only [taken, itemsWritten, ite_true, Ordered.toList_erase_at items p _ c _ here, ← remove_eraseIdx]
        have within : (items.landing p).1 < items.toList.length := by
          rcases Nat.lt_or_ge (items.landing p).1 items.toList.length with lt | ge
          · exact lt
          · rw [List.getElem?_eq_none ge] at here; cases here
        show Lists.remove (items.toList.map part ++ [.end_]) (items.landing p).1 = _
        rw [Lists.Scrolled.remove_append_of_lt _ _ _ (by simpa using within), Lists.map_remove]
      | some v =>
        simp only [taken, itemsWritten, ite_true, placed]
        exact replace_take items.toList _ (p, c) (p, v) here [.end_]
    | cons r rest =>
      simp only [taken, itemsWritten, got, ite_true, placed]
      exact write_take items.toList _ (p, c) here (r :: rest) w [.end_]

/-- They take the parts to the parts of the edited model. -/
theorem edits_ok (m : Model) (e : Model.Edit) :
    Lists.patch Parts (edits m e) (entries m.doc.root) = entries (e.apply m).doc.root := by
  cases e with
  | rest new => rfl
  | change c =>
    cases c with
    | write l w =>
      obtain ⟨start, steps⟩ := l
      cases start with
      | cell c =>
        show entries m.doc.root = entries (m.doc.written ⟨.cell c, steps⟩ w).root
        cases steps <;> rfl
      | root =>
        show Lists.patch Parts (edits m (.change (.write ⟨.root, steps⟩ w))) (entries m.doc.root) =
          entries (m.doc.written ⟨.root, steps⟩ w).root
        cases hn : notebookEntries? m.doc.root with
        | none =>
          cases steps with
          | nil => simp only [edits, hn]; exact Lists.diff_ok Parts _ _
          | cons s rest =>
            cases hn' : notebookEntries? (m.doc.written ⟨.root, s :: rest⟩ w).root with
            | some items => simp only [edits, hn, hn']; exact Lists.diff_ok Parts _ _
            | none =>
              simp only [edits, hn, hn', entries_none _ hn, entries_none _ hn']
              rfl
        | some items =>
          have other : ∀ steps : TreePath,
              Lists.patch Parts (whole m.doc.root (m.doc.written ⟨.root, steps⟩ w).root) (entries m.doc.root) =
                entries (m.doc.written ⟨.root, steps⟩ w).root := fun _ => Lists.diff_ok Parts _ _
          match steps with
          | [] => simp only [edits, hn]; exact other _
          | [_] => simp only [edits, hn]; exact other _
          | .key k :: .element p :: rel =>
            by_cases entriesKey : (k == Kinds.entries) = true
            · have same : k = Kinds.entries := eq_of_beq entriesKey
              subst same
              simp only [edits, hn, entriesKey, ite_true]
              have after : (m.doc.written ⟨.root, .key Kinds.entries :: .element p :: rel⟩ w).root =
                  m.doc.root.map fun v => v.written (.key Kinds.entries :: .element p :: rel) w := rfl
              rw [after, entries_some _ _ hn, entries_some _ _ (notebook_written _ items hn p rel w)]
              exact entry_edits items p rel w
            · simp only [edits, hn, entriesKey]; exact other _
          | .key _ :: .key _ :: _ => simp only [edits, hn]; exact other _
          | .element _ :: _ :: _ => simp only [edits, hn]; exact other _
    | document d _ => exact Lists.diff_ok Parts _ _
    | select _ => rfl
    | folds _ => rfl
    | results _ => rfl
    | layouts _ => rfl
    | preset _ | focus _ => rfl
    | projectionErrors _ => rfl


/-- A focused pane has one part. Writes can reach it through another
reference, so resolve it again on writes. Selection and fold changes
still go through the ordinary incremental part layout. -/
def viewEdits (m : Model) (e : Model.Edit) : List (Lists.Edit.of Parts) :=
  if m.focus = none ∧ (e.apply m).focus = none then edits m e
  else match e with
    | .change (.write ..) | .change (.document ..) | .change (.focus _) =>
      Lists.diff Parts m.viewEntries (e.apply m).viewEntries
    | _ => []

theorem viewEdits_ok (m : Model) (e : Model.Edit) :
    Lists.patch Parts (viewEdits m e) m.viewEntries = (e.apply m).viewEntries := by
  unfold viewEdits
  split
  · next h =>
    simp only [Model.viewEntries, h.1, h.2, viewEntries]
    exact edits_ok m e
  · cases e with
    | rest _ => rfl
    | change c =>
      cases c with
      | write _ _ | document _ _ | focus _ => exact Lists.diff_ok Parts _ _
      | _ => rfl

end Progred.Entries
