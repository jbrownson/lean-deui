import Progred.GidText.Syntax
import Progred.Kinds

/-!
GID text, third step: what's written and what it stands for. A document's
values become the tree a file is written from, its cells written by names,
and a file's tree becomes a document, its names turned back into cells.

`File.document_of` is the law: a document, as a file's tree, is read back
as the document. It holds of every document there is.

Twice here the writer checks rather than trusts. A record is written as a
quoted text only if it is, exactly, the record that text is read as; and
the names chosen for cells are used only if they pass a check. That keeps
the law short: it rests on the checks, and nothing has to be proved about
how texts are encoded or how names are chosen.
-/

namespace Progred.GidText

open Progred

/-! ## Reading: from what's written to values -/

/-- A record with one more field. A label that's there already is an
error. -/
def addField (fields : Record) (label : CellId) (v : Value) : Except String Record :=
  if (fields.get? label).isSome then .error s!"a record has the label {label.hex} twice"
  else .ok (fields.set label trivial v)

/-- A list with one more element before the ones it has. A position that
isn't before the next one's is an error: a file says a list's order
twice, by the order its elements are written in and by their positions,
and one that says two different things isn't read as either. -/
def addItem (items : Elements) (p : Position) (v : Value) : Except String Elements :=
  match items with
  | .nil => .ok (.cons p trivial v .nil)
  | .cons next _ w rest =>
    if before : compare p next = .lt then .ok (.cons p trivial v (.cons next before w rest))
    else
      .error s!"a list's positions must increase, without repeats: {String.ofList (Hex.bytesChars p.val)} is followed by {String.ofList (Hex.bytesChars next.val)}"

mutual
/-- The value a written one stands for, given the cell each reference
stands for. -/
def Syn.value (cell : Ref → Except String CellId) : Syn → Except String Value
  | .ref r => (cell r).map .cell
  | .blob bytes => .ok (.blob bytes)
  | .text s => .ok (Value.text s)
  | .list items => (Syn.itemsValue cell items).map .list
  | .record fields => (Syn.fieldsValue cell fields).map .record

/-- A list's elements, which are to be written in position order: one
that isn't before the next is refused (`addItem`), so a list read has its
elements in the order written (`Syn.itemsValue_order`). -/
def Syn.itemsValue (cell : Ref → Except String CellId) : List (Position × Syn) → Except String Elements
  | [] => .ok .nil
  | (p, s) :: rest => do
    let v ← s.value cell
    let vs ← Syn.itemsValue cell rest
    addItem vs p v

/-- A record's fields, whatever order they're written in: a record keeps
them in label order. -/
def Syn.fieldsValue (cell : Ref → Except String CellId) : List (Ref × Syn) → Except String Record
  | [] => .ok .nil
  | (l, s) :: rest => do
    let label ← cell l
    let v ← s.value cell
    let fs ← Syn.fieldsValue cell rest
    addField fs label v
end

/-- The cells' definitions as a table. A cell defined twice is an error. -/
def definitions (cell : Ref → Except String CellId) : List (Ref × Syn) → Except String (Std.ExtTreeMap CellId Value)
  | [] => .ok {}
  | (r, s) :: rest => do
    let c ← cell r
    let v ← s.value cell
    let table ← definitions cell rest
    if table.contains c then .error s!"the cell {c.hex} is defined twice" else .ok (table.insert c v)

/-- The cell a reference stands for: an id is itself; a name is the id the
binders give it, the first if they bind it twice; and a name they don't
bind is looked up in `others`. -/
def cellOf (binders others : List (String × CellId)) : Ref → Except String CellId
  | .id c => .ok c
  | .name n =>
    match (binders.lookup n).or (others.lookup n) with
    | some c => .ok c
    | none => .error s!"the name {n} has no cell"

/-- The document a file stands for, `others` giving cells to the names its
binders leave out. -/
def File.document (f : File) (others : List (String × CellId)) : Except String Document := do
  if ¬ (f.binders.map Prod.fst).Nodup then throw "a binder name occurs twice"
  let cell := cellOf f.binders others
  let cells ← definitions cell f.cells
  match f.root with
  | none => return { cells }
  | some r => return { root := some (← r.value cell), cells }

def Ref.names : Ref → List String
  | .id _ => []
  | .name n => [n]

mutual
/-- The names a written value uses. -/
def Syn.names : Syn → List String
  | .ref r => r.names
  | .blob _ => []
  | .text _ => []
  | .list items => Syn.itemsNames items
  | .record fields => Syn.fieldsNames fields

def Syn.itemsNames : List (Position × Syn) → List String
  | [] => []
  | (_, s) :: rest => s.names ++ Syn.itemsNames rest

def Syn.fieldsNames : List (Ref × Syn) → List String
  | [] => []
  | (l, s) :: rest => l.names ++ s.names ++ Syn.fieldsNames rest
end

/-- The names a file uses and its binders leave out, each once: the ones
that need a cell from elsewhere. -/
def File.unbound (f : File) : List String :=
  let used := Syn.fieldsNames f.cells ++ (f.root.map Syn.names).getD []
  (used.filter fun n => (f.binders.lookup n).isNone).eraseDups

/-! ## Writing: from values to what's written -/

end Progred.GidText

namespace Progred

open GidText

/-- The text a record is written as, in quotes: its text, if the record is
exactly the one that text is read as. -/
def GidText.quoted? (v : Value) : Option String :=
  v.text?.filter fun s => Value.text s == v

mutual
/-- A value as it's written, given how each cell is written. -/
def Value.syn (ref : CellId → Ref) : Value → Syn
  | .cell c => .ref (ref c)
  | .blob bytes => .blob bytes
  | .list items => .list (Value.itemsSyn ref items)
  | .record fields =>
    match quoted? (.record fields) with
    | some s => .text s
    | none => .record (Value.fieldsSyn ref fields)

def Value.itemsSyn (ref : CellId → Ref) {allows : Position → Prop} : Items allows → List (Position × Syn)
  | .nil => []
  | .cons p _ v rest => (p, v.syn ref) :: Value.itemsSyn ref rest

def Value.fieldsSyn (ref : CellId → Ref) {allows : CellId → Prop} : Fields allows → List (Ref × Syn)
  | .nil => []
  | .cons l _ v rest => (ref l, v.syn ref) :: Value.fieldsSyn ref rest
end

/-- Cells' definitions as they're written, in the order given. -/
def Value.defsSyn (ref : CellId → Ref) : List (CellId × Value) → List (Ref × Syn)
  | [] => []
  | (c, v) :: rest => (ref c, v.syn ref) :: Value.defsSyn ref rest

end Progred

namespace Progred.GidText

/-! ## Writing: a document as a file -/

mutual
/-- Every cell a value mentions. -/
def mentions : Value → List CellId
  | .cell c => [c]
  | .blob _ => []
  | .list items => itemsMentions items
  | .record fields => fieldsMentions fields

def itemsMentions {allows : Position → Prop} : Items allows → List CellId
  | .nil => []
  | .cons _ _ v rest => mentions v ++ itemsMentions rest

def fieldsMentions {allows : CellId → Prop} : Fields allows → List CellId
  | .nil => []
  | .cons l _ v rest => l :: mentions v ++ fieldsMentions rest
end

/-- A name as a binder can be written: its letters, digits and underscores,
others as underscores, not starting with a digit. -/
def sanitized (name : String) : String :=
  let s := name.map fun c => if c.isAlphanum || c == '_' then c else '_'
  if s.isEmpty || (s.front.isDigit) then "_" ++ s else s

/-- A binder for each cell: its sanitized name, else `_` and its last 5 hex
digits, with `_2`, `_3` on a clash, and never 32 hex digits. -/
def bindersFor (d : Document) (lib : Library) (ids : List CellId) : List (CellId × String) :=
  ids.foldl (fun acc id =>
    let base := match d.name? lib id with
      | some n => sanitized n
      | none => "_" ++ (id.hex.drop 27).toString
    let base := if (CellId.ofHex? base).isSome then "_" ++ base else base
    let taken (s : String) := acc.any (·.2 == s)
    let rec pick (n : Nat) (fuel : Nat) : String :=
      let candidate := if n == 1 then base else s!"{base}_{n}"
      match fuel with
      | 0 => candidate
      | fuel + 1 => if taken candidate then pick (n + 1) fuel else candidate
    acc ++ [(id, pick 1 acc.length)]) []

/-- Whether names can go in a file as binders: each is one a file can hold,
and no two are the same. -/
def usable (table : List (CellId × String)) : Bool :=
  table.all (fun x => nameOk x.2) && decide (table.map (·.2)).Nodup

/-- The names a document's cells are written by. `bindersFor` chooses them,
and nothing here is proved about how. What it chose is checked instead:
names that aren't usable are dropped, all of them, and every cell is then
written by its id. So the laws rest on the check, not on the choosing. -/
def namesFor (d : Document) (lib : Library) : List (CellId × String) :=
  let ids := ((d.root.map mentions).getD [] ++ d.cells.toList.flatMap fun (c, v) => c :: mentions v).eraseDups
  let table := bindersFor d lib ids
  if usable table then table else []

/-- How a cell is written: by its name if it has one, else by its id. -/
def refFor (table : List (CellId × String)) (c : CellId) : Ref :=
  match table.lookup c with
  | some n => .name n
  | none => .id c

/-- The binders a file declares for names: each name with its cell, in
name order. -/
def bindersOf (table : List (CellId × String)) : List (String × CellId) :=
  (table.map fun x => (x.2, x.1)).mergeSort fun a b => a.1 ≤ b.1

/-- The order a document's cells are written in: the named ones first, by
name, then the rest, by id. -/
def cellOrder (d : Document) (lib : Library) : List (CellId × Value) :=
  let named (x : CellId × Value) : Bool := (d.name? lib x.1).isSome
  let key (x : CellId × Value) : String := d.shown lib x.1 ++ " " ++ x.1.hex
  (d.cells.toList.filter named).mergeSort (fun a b => key a ≤ key b) ++ d.cells.toList.filter fun x => !named x

/-- A file's values depend only on the chosen references/order.
    Both human-friendly and machine transport writers use this tree. -/
def File.withNames (d : Document) (defs : List (CellId × Value))
    (table : List (CellId × String)) : File :=
  { binders := bindersOf table
    cells := Value.defsSyn (refFor table) defs
    root := d.root.map (·.syn (refFor table)) }

/-- A document as the file it's written as. -/
def File.of (d : Document) (lib : Library) : File :=
  File.withNames d (cellOrder d lib) (namesFor d lib)

/-- The same ordinary file grammar, using full cell IDs instead of
    discovering a human-readable binder for every cell. Useful when
    moving large exact graphs across a local process boundary. -/
def File.ofIds (d : Document) : File :=
  File.withNames d d.cells.toList []

/-! ## A value, written, is read back

First the fact the record case needs, then the law for values, proved for
a value, a list's elements and a record's fields together, as the readers
and writers are defined together. -/

/-- A record written as a quoted text is the record that text is read as:
the writer checked. -/
theorem quoted?_text {v : Value} {s : String} (h : quoted? v = some s) : Value.text s = v := by
  have ⟨_, same⟩ := Option.filter_eq_some_iff.1 h
  exact eq_of_beq same

mutual
/-- **A value, written, is read back as the value**, when each cell's
reference is read back as the cell. -/
theorem Value.syn_value (ref : CellId → Ref) (cell : Ref → Except String CellId) (back : ∀ c, cell (ref c) = .ok c) :
    (v : Value) → (v.syn ref).value cell = .ok v
  | .cell c => by simp [Value.syn, Syn.value, back, Except.map]
  | .blob bytes => by simp [Value.syn, Syn.value]
  | .list items => by
    have inside := Value.itemsSyn_value ref cell back items
    simp [Value.syn, Syn.value, inside, Except.map]
  | .record fields => by
    rw [Value.syn]
    split
    · next s isText => simp [Syn.value, quoted?_text isText]
    · have read := Value.fieldsSyn_value ref cell back fields
      simp [Syn.value, read, Except.map]

/-- A list's elements, written, are read back as they were, as a record's
fields are. -/
theorem Value.itemsSyn_value (ref : CellId → Ref) (cell : Ref → Except String CellId) (back : ∀ c, cell (ref c) = .ok c)
    {allows : Position → Prop} :
    (items : Items allows) → Syn.itemsValue cell (Value.itemsSyn ref items) = .ok (items.relax fun _ _ => trivial)
  | .nil => rfl
  | .cons p _ v rest => by
    have first := Value.syn_value ref cell back v
    have others := Value.itemsSyn_value ref cell back rest
    simp only [Value.itemsSyn, Syn.itemsValue, first, others]
    show addItem _ p v = _
    cases rest with
    | nil => rfl
    | cons next after w more =>
      have before : compare p next = .lt := after
      simp only [Ordered.relax, addItem, before, dite_true]

/-- **A list read has its elements in the order they're written in**, at
the positions written: reading puts none in another place. -/
theorem Syn.itemsValue_order (cell : Ref → Except String CellId) :
    (items : List (Position × Syn)) → (read : Elements) → Syn.itemsValue cell items = .ok read →
      read.toList.map (·.1) = items.map (·.1)
  | [], read, h => by
    simp only [Syn.itemsValue, Except.ok.injEq] at h
    subst h
    rfl
  | (p, s) :: rest, read, h => by
    simp only [Syn.itemsValue, bind, Except.bind] at h
    split at h
    · cases h
    · next v _ =>
      split at h
      · cases h
      · next others readRest =>
        have ih := Syn.itemsValue_order cell rest others readRest
        cases others with
        | nil =>
          simp only [addItem, Except.ok.injEq] at h
          subst h
          simpa [Ordered.toList] using ih
        | cons next _ w more =>
          simp only [addItem] at h
          split at h
          · simp only [Except.ok.injEq] at h
            subst h
            simpa [Ordered.toList] using ih
          · cases h

/-- A record's fields, written, are read back as they were. They're
written in label order, so reading from the last, each goes in front of
the ones after it (`Ordered.set_first`), and none has a label that's there
already (`Ordered.get?_after`). -/
theorem Value.fieldsSyn_value (ref : CellId → Ref) (cell : Ref → Except String CellId) (back : ∀ c, cell (ref c) = .ok c)
    {allows : CellId → Prop} :
    (fields : Fields allows) → Syn.fieldsValue cell (Value.fieldsSyn ref fields) = .ok (fields.relax fun _ _ => trivial)
  | .nil => rfl
  | .cons l _ v rest => by
    have first := Value.syn_value ref cell back v
    have others := Value.fieldsSyn_value ref cell back rest
    simp only [Value.fieldsSyn, Syn.fieldsValue, back, first, others]
    show addField _ l v = _
    rw [addField, Ordered.get?_relax, Ordered.get?_after, Ordered.set_first]
    rfl
end

/-! ## Names stand for their cells -/

/-- What a table gives for a key is in the table. -/
theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {k : α} {v : β}
    (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    obtain ⟨k', v'⟩ := x
    rw [List.lookup_cons] at h
    split at h
    · next same => simp_all
    · exact List.mem_cons_of_mem _ (ih h)

/-- In a table whose keys are all different, an entry is what the table
gives for its key. -/
theorem lookup_of_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} (distinct : (l.map (·.1)).Nodup)
    {k : α} {v : β} (h : (k, v) ∈ l) : l.lookup k = some v := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    obtain ⟨k', v'⟩ := x
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at distinct
    rw [List.lookup_cons]
    rcases List.mem_cons.1 h with here | later
    · simp_all
    · have differ : (k == k') = false := by
        apply beq_false_of_ne
        intro same
        exact distinct.1 (k, v) later (by simp [same])
      simp [differ, ih distinct.2 later]

/-- The binders are the table's entries, turned round. -/
theorem mem_bindersOf {table : List (CellId × String)} {c : CellId} {n : String} :
    (n, c) ∈ bindersOf table ↔ (c, n) ∈ table := by
  unfold bindersOf
  rw [(List.mergeSort_perm _ _).mem_iff, List.mem_map]
  constructor
  · rintro ⟨x, here, same⟩; cases same; exact here
  · intro here; exact ⟨(c, n), here, rfl⟩

/-- The binders of usable names bind each name once. -/
theorem bindersOf_distinct {table : List (CellId × String)} (ok : usable table = true) :
    ((bindersOf table).map (·.1)).Nodup := by
  have names : (table.map (·.2)).Nodup := by
    simp only [usable, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.2
  unfold bindersOf
  rw [((List.mergeSort_perm _ _).map _).nodup_iff, List.map_map]
  exact names

/-- **A cell's reference is read back as the cell**: its id is itself, and
its name is bound to it, once. -/
theorem cellOf_refFor (table : List (CellId × String)) (ok : usable table = true) (others : List (String × CellId))
    (c : CellId) : cellOf (bindersOf table) others (refFor table c) = .ok c := by
  unfold refFor
  cases found : table.lookup c with
  | none => rfl
  | some n =>
    have bound : (bindersOf table).lookup n = some c :=
      lookup_of_mem (bindersOf_distinct ok) (mem_bindersOf.2 (mem_of_lookup found))
    simp [cellOf, bound]

/-- The names a document is written by are usable: they're the ones that
passed the check, or there are none. -/
theorem namesFor_usable (d : Document) (lib : Library) : usable (namesFor d lib) = true := by
  unfold namesFor
  simp only
  split
  · assumption
  · rfl

/-! ## The cells, written, are read back -/

/-- The cells are written in some order, each once. -/
theorem cellOrder_perm (d : Document) (lib : Library) : (cellOrder d lib).Perm d.cells.toList := by
  unfold cellOrder
  exact ((List.mergeSort_perm _ _).append_right _).trans (List.filter_append_perm _ _)

/-- **Definitions, written, are read back as a table of them**: the table
holds, for each cell, just what was written for it. It asks that no cell
was written twice. -/
theorem definitions_written (ref : CellId → Ref) (cell : Ref → Except String CellId) (back : ∀ c, cell (ref c) = .ok c)
    (defs : List (CellId × Value)) (distinct : defs.Pairwise fun a b => a.1 ≠ b.1) :
    ∃ table, definitions cell (Value.defsSyn ref defs) = .ok table ∧ ∀ c v, table[c]? = some v ↔ (c, v) ∈ defs := by
  induction defs with
  | nil => exact ⟨{}, rfl, by simp⟩
  | cons x rest ih =>
    obtain ⟨c, v⟩ := x
    obtain ⟨fresh, others⟩ := List.pairwise_cons.1 distinct
    obtain ⟨table, read, holds⟩ := ih others
    have value := Value.syn_value ref cell back v
    -- The cell isn't among the rest, so the table of the rest doesn't have it.
    have absent : table[c]? = none := by
      cases at_c : table[c]? with
      | none => rfl
      | some w => exact absurd rfl (fresh (c, w) ((holds c w).1 at_c))
    have missing : table.contains c = false := by rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, absent]; rfl
    refine ⟨table.insert c v, ?_, ?_⟩
    · simp only [Value.defsSyn, definitions, back, value, read]
      show (if table.contains c = true then _ else _) = _
      simp [missing]
    · intro c' v'
      simp only [Std.ExtTreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq, List.mem_cons]
      by_cases same : c = c'
      · subst same
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
        constructor
        · intro h; exact .inl h.symm
        · rintro (h | h)
          · exact h.symm
          · exact absurd rfl (fresh (c, v') h)
      · simp only [same, ↓reduceIte, holds, Prod.mk.injEq]
        constructor
        · exact .inr
        · rintro (h | h)
          · exact absurd h.1.symm same
          · exact h

/-- **A document, as a file's tree, is read back as the document.** -/
theorem File.document_withNames (d : Document) (defs : List (CellId × Value))
    (names : List (CellId × String)) (perm : defs.Perm d.cells.toList)
    (ok : usable names = true) (others : List (String × CellId)) :
    (File.withNames d defs names).document others = .ok d := by
  have unique := bindersOf_distinct ok
  -- Each cell's reference is read back as the cell.
  have back := cellOf_refFor names ok others
  -- No cell is written twice: a table holds each cell once.
  have distinct : defs.Pairwise fun a b => a.1 ≠ b.1 := by
    rw [perm.pairwise_iff (fun h => Ne.symm h)]
    have keys := Std.ExtTreeMap.distinct_keys_toList (t := d.cells)
    simpa [Std.LawfulEqCmp.compare_eq_iff_eq] using keys
  obtain ⟨table, read, holds⟩ := definitions_written (refFor names) _ back defs distinct
  -- The table read holds what the document's does, so it is the document's.
  have same : table = d.cells := Std.ExtTreeMap.ext_getElem? fun c => by
    apply Option.ext
    intro v
    rw [holds, perm.mem_iff, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
  rw [same] at read
  cases root : d.root with
  | none =>
    have whole : d = { cells := d.cells } := by cases d; cases root; rfl
    simp only [File.document, File.withNames, unique, not_true_eq_false, ↓reduceIte, read, root, Option.map_none]
    rw [whole]
    rfl
  | some r =>
    have value := Value.syn_value (refFor names) _ back r
    have whole : d = { root := some r, cells := d.cells } := by cases d; cases root; rfl
    simp only [File.document, File.withNames, unique, not_true_eq_false, ↓reduceIte, read, root, Option.map_some, value]
    rw [whole]
    rfl

/-- The human-readable writer and the binderless transport use the same
    lossless proof, independent of selection of usable names. -/
theorem File.document_of (d : Document) (lib : Library) (others : List (String × CellId)) :
    (File.of d lib).document others = .ok d :=
  File.document_withNames d _ _ (cellOrder_perm d lib) (namesFor_usable d lib) others

theorem File.document_ofIds (d : Document) (others : List (String × CellId)) :
    (File.ofIds d).document others = .ok d :=
  File.document_withNames d _ [] (List.Perm.refl _) rfl others

/-! ## The names written are ones a file can hold

The first step's law asks this of what's written: that each name in it is
one the reader takes for a name. The only names a document's file has are
its cells' names, and those passed the check. -/

/-- A cell written by a name is written by a usable one. -/
theorem refFor_name {table : List (CellId × String)} (ok : usable table = true) {c : CellId} {n : String}
    (h : refFor table c = .name n) : nameOk n = true := by
  unfold refFor at h
  split at h
  · next m found =>
    cases h
    simp only [usable, Bool.and_eq_true, List.all_eq_true] at ok
    exact ok.1 _ (mem_of_lookup found)
  · cases h

/-- A cell's token is a name only if the cell is written by that name. -/
theorem Ref.tok_name {r : Ref} {n : String} (h : Piece.tok (.name n) = .tok r.tok) : r = .name n := by
  cases r <;> simp_all [Ref.tok]

/-- What closes a list or a record isn't a name. -/
theorem closing_names {empty : Bool} {indent : Nat} {close : Tok} {n : String}
    (h : Piece.tok (.name n) ∈ closing empty indent close) : close = .name n := by
  cases empty <;> simp_all [closing]

mutual
/-- Every name in a value as it's written is some cell's. -/
theorem Value.syn_names (ref : CellId → Ref) (good : ∀ c n, ref c = .name n → nameOk n = true) (v : Value)
    (indent : Nat) (n : String) (here : Piece.tok (.name n) ∈ (v.syn ref).pieces indent) : nameOk n = true := by
  cases v with
  | cell c =>
    simp only [Value.syn, Syn.pieces, List.mem_singleton] at here
    exact good c n (Ref.tok_name here)
  | blob bytes => simp [Value.syn, Syn.pieces] at here
  | list items =>
    simp only [Value.syn, Syn.pieces, List.mem_cons, List.mem_append] at here
    rcases here with (open_ | inside) | close
    · cases open_
    · exact Value.itemsSyn_names ref good items (indent + 2) n inside
    · cases closing_names close
  | record fields =>
    rw [Value.syn] at here
    split at here
    · simp [Syn.pieces] at here
    · simp only [Syn.pieces, List.mem_cons, List.mem_append] at here
      rcases here with (open_ | inside) | close
      · cases open_
      · exact Value.fieldsSyn_names ref good fields (indent + 2) n inside
      · cases closing_names close

theorem Value.itemsSyn_names (ref : CellId → Ref) (good : ∀ c n, ref c = .name n → nameOk n = true)
    {allows : Position → Prop} (items : Items allows) (indent : Nat) (n : String)
    (here : Piece.tok (.name n) ∈ Syn.itemsPieces indent (Value.itemsSyn ref items)) : nameOk n = true := by
  cases items with
  | nil => simp [Value.itemsSyn, Syn.itemsPieces] at here
  | cons p _ v rest =>
    simp only [Value.itemsSyn, Syn.itemsPieces, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
      reduceCtorEq, false_or] at here
    rcases here with (((position | colon) | inside) | comma) | later
    · cases position
    · cases colon
    · exact Value.syn_names ref good v indent n inside
    · cases comma
    · exact Value.itemsSyn_names ref good rest indent n later

theorem Value.fieldsSyn_names (ref : CellId → Ref) (good : ∀ c n, ref c = .name n → nameOk n = true)
    {allows : CellId → Prop} (fields : Fields allows) (indent : Nat) (n : String)
    (here : Piece.tok (.name n) ∈ Syn.fieldsPieces indent (Value.fieldsSyn ref fields)) : nameOk n = true := by
  cases fields with
  | nil => simp [Value.fieldsSyn, Syn.fieldsPieces] at here
  | cons l _ v rest =>
    simp only [Value.fieldsSyn, Syn.fieldsPieces, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
      reduceCtorEq, false_or] at here
    rcases here with (((label | colon) | inside) | comma) | later
    · exact good l n (Ref.tok_name label)
    · cases colon
    · exact Value.syn_names ref good v indent n inside
    · cases comma
    · exact Value.fieldsSyn_names ref good rest indent n later
end

/-- Every name in cells' definitions as they're written is some cell's. -/
theorem Value.defsSyn_names (ref : CellId → Ref) (good : ∀ c n, ref c = .name n → nameOk n = true)
    (defs : List (CellId × Value)) (indent : Nat) (n : String)
    (here : Piece.tok (.name n) ∈ Syn.fieldsPieces indent (Value.defsSyn ref defs)) : nameOk n = true := by
  induction defs with
  | nil => simp [Value.defsSyn, Syn.fieldsPieces] at here
  | cons x rest ih =>
    obtain ⟨c, v⟩ := x
    simp only [Value.defsSyn, Syn.fieldsPieces, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
      reduceCtorEq, false_or] at here
    rcases here with (((label | colon) | inside) | comma) | later
    · exact good c n (Ref.tok_name label)
    · cases colon
    · exact Value.syn_names ref good v indent n inside
    · cases comma
    · exact ih later

/-- The binders are written with their names in quotes: none as a bare
name. -/
theorem bindersPieces_names (bs : List (String × CellId)) (n : String) : Piece.tok (.name n) ∉ bindersPieces bs := by
  induction bs with
  | nil => simp [bindersPieces]
  | cons b bs ih => obtain ⟨m, c⟩ := b; simp [bindersPieces, ih]

/-- **Every name in a document's file is one a file can hold.** -/
theorem File.withNames_names (d : Document) (defs : List (CellId × Value))
    (names : List (CellId × String)) (ok : usable names = true)
    (n : String) (here : Piece.tok (.name n) ∈ (File.withNames d defs names).pieces) :
    nameOk n = true := by
  have good : ∀ c m, refFor names c = .name m → nameOk m = true :=
    fun c m h => refFor_name ok h
  simp only [File.pieces, File.withNames, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, reduceCtorEq,
    Piece.tok.injEq, false_or, bindersPieces_names] at here
  rcases here with cells | root
  · exact Value.defsSyn_names _ good _ 4 n cells
  · cases at_root : d.root with
    | none => simp [at_root] at root
    | some r =>
      simp only [at_root, Option.map, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, reduceCtorEq,
        Piece.tok.injEq, false_or] at root
      exact Value.syn_names _ good r 2 n root

theorem File.of_names (d : Document) (lib : Library) (n : String)
    (here : Piece.tok (.name n) ∈ (File.of d lib).pieces) : nameOk n = true :=
  File.withNames_names d _ _ (namesFor_usable d lib) n here

theorem File.ofIds_names (d : Document) (n : String)
    (here : Piece.tok (.name n) ∈ (File.ofIds d).pieces) : nameOk n = true :=
  File.withNames_names d _ [] rfl n here

end Progred.GidText
