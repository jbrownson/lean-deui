import Progred.GidText.Syntax
import Progred.Kinds

/-!
GID text, third step: what's written and what it stands for. A document's
values become the tree a file is written from, its cells written by names,
and a file's tree becomes a document, its names turned back into cells.

`File.document_of` is the law: a document, as a file's tree, is read back
as the document. It asks one thing of the document, `Document.storable`:
that it's one a file can hold.

Twice here the writer checks rather than trusts. A record is written as a
quoted text only if it is, exactly, the record that text is read as; and
the names chosen for cells are used only if they pass a check. That keeps
the law short: it rests on the checks, and nothing has to be proved about
how texts are encoded or how names are chosen.
-/

namespace Progred.GidText

open Progred

/-! ## Reading: from what's written to values -/

/-- A record of one field, a literal kind holding a blob, is the older way
of writing a literal. -/
def legacy : Value → Value
  | .record [(k, .blob b)] =>
    if k == Kinds.f64 || k == Kinds.u64 || k == Kinds.text || k == Kinds.bool then Value.literal k b
    else .record [(k, .blob b)]
  | v => v

/-- A record's fields with one more, kept in label order. A label that's
there already is an error. -/
def addField (fields : List (CellId × Value)) (label : CellId) (v : Value) : Except String (List (CellId × Value)) :=
  match fields with
  | [] => .ok [(label, v)]
  | (l, w) :: rest =>
    match compare label l with
    | .lt => .ok ((label, v) :: (l, w) :: rest)
    | .eq => .error s!"a record has the label {label.hex} twice"
    | .gt => (addField rest label v).map ((l, w) :: ·)

mutual
/-- The value a written one stands for, given the cell each reference
stands for. -/
def Syn.value (cell : Ref → Except String CellId) : Syn → Except String Value
  | .ref r => (cell r).map .cell
  | .blob bytes => .ok (.blob bytes)
  | .text s => .ok (Value.text s)
  | .list items => (Syn.itemsValue cell items).map .list
  | .record fields => (Syn.fieldsValue cell fields).map fun fs => legacy (.record fs)

def Syn.itemsValue (cell : Ref → Except String CellId) : List (Position × Syn) → Except String (List (Position × Value))
  | [] => .ok []
  | (p, s) :: rest => do
    let v ← s.value cell
    let vs ← Syn.itemsValue cell rest
    return (p, v) :: vs

/-- A record's fields, put in label order whatever order they're written
in. -/
def Syn.fieldsValue (cell : Ref → Except String CellId) : List (Ref × Syn) → Except String (List (CellId × Value))
  | [] => .ok []
  | (l, s) :: rest => do
    let label ← cell l
    let v ← s.value cell
    let fs ← Syn.fieldsValue cell rest
    addField fs label v
end

/-- The cells' definitions as a table. A cell defined twice is an error. -/
def definitions (cell : Ref → Except String CellId) : List (Ref × Syn) → Except String (Std.TreeMap CellId Value)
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

def Value.itemsSyn (ref : CellId → Ref) : List (Position × Value) → List (Position × Syn)
  | [] => []
  | (p, v) :: rest => (p, v.syn ref) :: Value.itemsSyn ref rest

def Value.fieldsSyn (ref : CellId → Ref) : List (CellId × Value) → List (Ref × Syn)
  | [] => []
  | (l, v) :: rest => (ref l, v.syn ref) :: Value.fieldsSyn ref rest
end

/-! ## What a file can hold

Two things a value in memory can be that no file says. A record's fields
are kept in label order, and read into that order, so a record with its
fields in another order would come back rearranged. And a record of one
field, a literal kind holding a blob, would come back as a literal
(`legacy`). The editor makes neither; `storable` says so of a value. -/

/-- Labels each less than the next: the order a record keeps its fields
in. -/
def GidText.ascending : List (CellId × Value) → Bool
  | (a, _) :: (b, w) :: rest => compare a b == .lt && ascending ((b, w) :: rest)
  | _ => true

mutual
/-- Whether a value is one a file can hold: every record in it has its
fields in label order and isn't the older way of writing a literal. -/
def Value.storable : Value → Bool
  | .cell _ => true
  | .blob _ => true
  | .list items => Value.itemsStorable items
  | .record fields => ascending fields && legacy (.record fields) == .record fields && Value.fieldsStorable fields

def Value.itemsStorable : List (Position × Value) → Bool
  | [] => true
  | (_, v) :: rest => v.storable && Value.itemsStorable rest

def Value.fieldsStorable : List (CellId × Value) → Bool
  | [] => true
  | (_, v) :: rest => v.storable && Value.fieldsStorable rest
end

/-- Whether a document is one a file can hold: its root and each cell's
definition are. -/
def Document.storable (d : Document) : Bool :=
  d.root.all Value.storable && d.cells.toList.all fun x => x.2.storable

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

def itemsMentions : List (Position × Value) → List CellId
  | [] => []
  | (_, v) :: rest => mentions v ++ itemsMentions rest

def fieldsMentions : List (CellId × Value) → List CellId
  | [] => []
  | (l, v) :: rest => l :: mentions v ++ fieldsMentions rest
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

/-- A document as the file it's written as. -/
def File.of (d : Document) (lib : Library) : File :=
  let table := namesFor d lib
  { binders := bindersOf table
    cells := Value.fieldsSyn (refFor table) (cellOrder d lib)
    root := d.root.map (·.syn (refFor table)) }

/-! ## A value, written, is read back

First the two small facts the record case needs, then the law for values,
proved for a value, a list's elements and a record's fields together, as
the readers and writers are defined together. -/

/-- A record written as a quoted text is the record that text is read as:
the writer checked. -/
theorem quoted?_text {v : Value} {s : String} (h : quoted? v = some s) : Value.text s = v := by
  have ⟨_, same⟩ := Option.filter_eq_some_iff.1 h
  exact eq_of_beq same

theorem ascending_rest {x : CellId × Value} {rest : List (CellId × Value)} (h : ascending (x :: rest) = true) :
    ascending rest = true := by
  cases rest with
  | nil => rfl
  | cons y rest => obtain ⟨a, _⟩ := x; obtain ⟨b, w⟩ := y; simp only [ascending, Bool.and_eq_true] at h; exact h.2

/-- A field whose label is less than the first of the rest goes in
front. -/
theorem addField_first {l : CellId} {v : Value} {rest : List (CellId × Value)} (h : ascending ((l, v) :: rest) = true) :
    addField rest l v = .ok ((l, v) :: rest) := by
  cases rest with
  | nil => rfl
  | cons y rest =>
    obtain ⟨b, w⟩ := y
    simp only [ascending, Bool.and_eq_true, beq_iff_eq] at h
    simp [addField, h.1]

mutual
/-- **A value a file can hold, written, is read back as the value**, when
each cell's reference is read back as the cell. -/
theorem Value.syn_value (ref : CellId → Ref) (cell : Ref → Except String CellId) (back : ∀ c, cell (ref c) = .ok c)
    (v : Value) (ok : v.storable = true) : (v.syn ref).value cell = .ok v := by
  cases v with
  | cell c => simp [Value.syn, Syn.value, back, Except.map]
  | blob bytes => simp [Value.syn, Syn.value]
  | list items =>
    have inside := Value.itemsSyn_value ref cell back items (by simpa [Value.storable] using ok)
    simp [Value.syn, Syn.value, inside, Except.map]
  | record fields =>
    simp only [Value.storable, Bool.and_eq_true] at ok
    obtain ⟨⟨order, notLegacy⟩, inside⟩ := ok
    rw [Value.syn]
    split
    · next s isText => simp [Syn.value, quoted?_text isText]
    · have read := Value.fieldsSyn_value ref cell back fields order inside
      simp [Syn.value, read, Except.map, eq_of_beq notLegacy]

theorem Value.itemsSyn_value (ref : CellId → Ref) (cell : Ref → Except String CellId) (back : ∀ c, cell (ref c) = .ok c)
    (items : List (Position × Value)) (ok : Value.itemsStorable items = true) :
    Syn.itemsValue cell (Value.itemsSyn ref items) = .ok items := by
  cases items with
  | nil => rfl
  | cons x rest =>
    obtain ⟨p, v⟩ := x
    simp only [Value.itemsStorable, Bool.and_eq_true] at ok
    have first := Value.syn_value ref cell back v ok.1
    have others := Value.itemsSyn_value ref cell back rest ok.2
    simp only [Value.itemsSyn, Syn.itemsValue, first, others]
    rfl

/-- A record's fields, written in label order, are read back as they
were: each goes in front of the ones after it. -/
theorem Value.fieldsSyn_value (ref : CellId → Ref) (cell : Ref → Except String CellId) (back : ∀ c, cell (ref c) = .ok c)
    (fields : List (CellId × Value)) (order : ascending fields = true) (ok : Value.fieldsStorable fields = true) :
    Syn.fieldsValue cell (Value.fieldsSyn ref fields) = .ok fields := by
  cases fields with
  | nil => rfl
  | cons x rest =>
    obtain ⟨l, v⟩ := x
    simp only [Value.fieldsStorable, Bool.and_eq_true] at ok
    have first := Value.syn_value ref cell back v ok.1
    have others := Value.fieldsSyn_value ref cell back rest (ascending_rest order) ok.2
    simp only [Value.fieldsSyn, Syn.fieldsValue, back, first, others]
    exact addField_first order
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
    (defs : List (CellId × Value)) (ok : ∀ x ∈ defs, x.2.storable = true)
    (distinct : defs.Pairwise fun a b => a.1 ≠ b.1) :
    ∃ table, definitions cell (Value.fieldsSyn ref defs) = .ok table ∧ ∀ c v, table[c]? = some v ↔ (c, v) ∈ defs := by
  induction defs with
  | nil => exact ⟨{}, rfl, by simp⟩
  | cons x rest ih =>
    obtain ⟨c, v⟩ := x
    obtain ⟨fresh, others⟩ := List.pairwise_cons.1 distinct
    obtain ⟨table, read, holds⟩ := ih (fun x h => ok x (List.mem_cons_of_mem _ h)) others
    have value := Value.syn_value ref cell back v (ok (c, v) (List.mem_cons_self ..))
    -- The cell isn't among the rest, so the table of the rest doesn't have it.
    have absent : table[c]? = none := by
      cases at_c : table[c]? with
      | none => rfl
      | some w => exact absurd rfl (fresh (c, w) ((holds c w).1 at_c))
    have missing : table.contains c = false := by rw [Std.TreeMap.contains_eq_isSome_getElem?, absent]; rfl
    refine ⟨table.insert c v, ?_, ?_⟩
    · simp only [Value.fieldsSyn, definitions, back, value, read]
      show (if table.contains c = true then _ else _) = _
      simp [missing]
    · intro c' v'
      simp only [Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq, List.mem_cons]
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

/-- **A document a file can hold, as a file's tree, is read back as the
document**: the same root, and each cell defined the same. -/
theorem File.document_of (d : Document) (lib : Library) (ok : d.storable = true) (others : List (String × CellId)) :
    ∃ back, (File.of d lib).document others = .ok back ∧ back.root = d.root ∧ ∀ c : CellId, back.cells[c]? = d.cells[c]? := by
  simp only [Document.storable, Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨rootOk, cellsOk⟩ := ok
  have perm := cellOrder_perm d lib
  -- Each cell's reference is read back as the cell.
  have back := cellOf_refFor (namesFor d lib) (namesFor_usable d lib) others
  -- No cell is written twice: a table holds each cell once.
  have distinct : (cellOrder d lib).Pairwise fun a b => a.1 ≠ b.1 := by
    rw [perm.pairwise_iff (fun h => Ne.symm h)]
    have keys := Std.TreeMap.distinct_keys_toList (t := d.cells)
    simpa [Std.LawfulEqCmp.compare_eq_iff_eq] using keys
  obtain ⟨table, read, holds⟩ := definitions_written (refFor (namesFor d lib)) _ back (cellOrder d lib)
    (fun x h => cellsOk x (perm.mem_iff.1 h)) distinct
  -- The table read holds what the document's does.
  have same : ∀ c : CellId, table[c]? = d.cells[c]? := by
    intro c
    apply Option.ext
    intro v
    rw [holds, perm.mem_iff, Std.TreeMap.mem_toList_iff_getElem?_eq_some]
  cases root : d.root with
  | none => exact ⟨{ cells := table }, by simp [File.document, File.of, read, root]; rfl, rfl, same⟩
  | some r =>
    have value := Value.syn_value (refFor (namesFor d lib)) _ back r (by simpa [root] using rootOk)
    exact ⟨{ root := some r, cells := table }, by simp [File.document, File.of, read, root, value]; rfl, rfl, same⟩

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
    (items : List (Position × Value)) (indent : Nat) (n : String)
    (here : Piece.tok (.name n) ∈ Syn.itemsPieces indent (Value.itemsSyn ref items)) : nameOk n = true := by
  cases items with
  | nil => simp [Value.itemsSyn, Syn.itemsPieces] at here
  | cons x rest =>
    obtain ⟨p, v⟩ := x
    simp only [Value.itemsSyn, Syn.itemsPieces, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
      reduceCtorEq, false_or] at here
    rcases here with (((position | colon) | inside) | comma) | later
    · cases position
    · cases colon
    · exact Value.syn_names ref good v indent n inside
    · cases comma
    · exact Value.itemsSyn_names ref good rest indent n later

theorem Value.fieldsSyn_names (ref : CellId → Ref) (good : ∀ c n, ref c = .name n → nameOk n = true)
    (fields : List (CellId × Value)) (indent : Nat) (n : String)
    (here : Piece.tok (.name n) ∈ Syn.fieldsPieces indent (Value.fieldsSyn ref fields)) : nameOk n = true := by
  cases fields with
  | nil => simp [Value.fieldsSyn, Syn.fieldsPieces] at here
  | cons x rest =>
    obtain ⟨l, v⟩ := x
    simp only [Value.fieldsSyn, Syn.fieldsPieces, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
      reduceCtorEq, false_or] at here
    rcases here with (((label | colon) | inside) | comma) | later
    · exact good l n (Ref.tok_name label)
    · cases colon
    · exact Value.syn_names ref good v indent n inside
    · cases comma
    · exact Value.fieldsSyn_names ref good rest indent n later
end

/-- The binders are written with their names in quotes: none as a bare
name. -/
theorem bindersPieces_names (bs : List (String × CellId)) (n : String) : Piece.tok (.name n) ∉ bindersPieces bs := by
  induction bs with
  | nil => simp [bindersPieces]
  | cons b bs ih => obtain ⟨m, c⟩ := b; simp [bindersPieces, ih]

/-- **Every name in a document's file is one a file can hold.** -/
theorem File.of_names (d : Document) (lib : Library) (n : String) (here : Piece.tok (.name n) ∈ (File.of d lib).pieces) :
    nameOk n = true := by
  have good : ∀ c m, refFor (namesFor d lib) c = .name m → nameOk m = true :=
    fun c m h => refFor_name (namesFor_usable d lib) h
  simp only [File.pieces, File.of, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, reduceCtorEq,
    Piece.tok.injEq, false_or, bindersPieces_names] at here
  rcases here with cells | root
  · exact Value.fieldsSyn_names _ good _ 4 n cells
  · cases at_root : d.root with
    | none => simp [at_root] at root
    | some r =>
      simp only [at_root, Option.map, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, reduceCtorEq,
        Piece.tok.injEq, false_or] at root
      exact Value.syn_names _ good r 2 n root

end Progred.GidText
