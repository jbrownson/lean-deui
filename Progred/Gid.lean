import Std.Data.ExtTreeMap

/-!
GID: the data Progred edits. A document is one optional root value and a
table from cells to their definitions. A value is a reference to a cell,
a blob of bytes, a list, or a record whose labels are cells. A record's
fields and a list's elements are one type, `Ordered`: values by key, in
key order by construction. There are no
string or number atoms: text and numbers are records of a kind, with their
bytes (`Progred/Kinds.lean`).
-/

namespace Progred

/-- A cell's id: 128 random bits, written as 32 lowercase hex digits. Minted
only from the system's random numbers (`CellId.new`), never from a name. -/
structure CellId where
  hi : UInt64
  lo : UInt64
  deriving Hashable, DecidableEq, Inhabited

/-- Cells in order: by the first half of the id, then the second. -/
instance : Ord CellId := ⟨fun a b => (compare a.hi b.hi).then (compare a.lo b.lo)⟩

/-- The order is a proper one, which is what lets a table of cells say that
writing one cell's definition leaves every other's as it was. -/
instance : Std.TransCmp (compare : CellId → CellId → Ordering) where
  eq_swap {a b} := by
    show (compare a.hi b.hi).then (compare a.lo b.lo) = ((compare b.hi a.hi).then (compare b.lo a.lo)).swap
    rw [Ordering.swap_then, ← Std.OrientedCmp.eq_swap, ← Std.OrientedCmp.eq_swap]
  isLE_trans {a b c} h1 h2 := by
    have h1 : ((compare a.hi b.hi).then (compare a.lo b.lo)).isLE := h1
    have h2 : ((compare b.hi c.hi).then (compare b.lo c.lo)).isLE := h2
    show ((compare a.hi c.hi).then (compare a.lo c.lo)).isLE
    rw [Ordering.isLE_then_iff_or] at h1 h2 ⊢
    rcases h1 with h1 | ⟨h1, l1⟩ <;> rcases h2 with h2 | ⟨h2, l2⟩
    · exact .inl (Std.TransCmp.lt_trans h1 h2)
    · exact .inl (Std.TransCmp.lt_of_lt_of_eq h1 h2)
    · exact .inl (Std.TransCmp.lt_of_eq_of_lt h1 h2)
    · exact .inr ⟨Std.TransCmp.eq_trans h1 h2, Std.TransCmp.isLE_trans l1 l2⟩

instance : Std.LawfulEqCmp (compare : CellId → CellId → Ordering) where
  compare_self {a} := by
    show (compare a.hi a.hi).then (compare a.lo a.lo) = .eq
    simp [Std.ReflCmp.compare_self]
  eq_of_compare {a b} h := by
    have h : (compare a.hi b.hi).then (compare a.lo b.lo) = .eq := h
    rw [Ordering.then_eq_eq] at h
    cases a; cases b
    simp only [CellId.mk.injEq]
    exact ⟨Std.LawfulEqCmp.eq_of_compare h.1, Std.LawfulEqCmp.eq_of_compare h.2⟩

namespace CellId

def hexDigit (n : UInt64) : Char :=
  if n < 10 then Char.ofNat (48 + n.toNat) else Char.ofNat (87 + n.toNat)

def hex64 (v : UInt64) : String :=
  String.ofList ((List.range 16).map fun i => hexDigit ((v >>> (60 - 4 * i).toUInt64) &&& 15))

/-- The id as 32 lowercase hex digits. -/
def hex (c : CellId) : String := hex64 c.hi ++ hex64 c.lo

def digit? (c : Char) : Option UInt64 :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48).toUInt64
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87).toUInt64
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55).toUInt64
  else none

def word? (cs : List Char) : Option UInt64 :=
  cs.foldlM (fun acc c => (digit? c).map (acc * 16 + ·)) 0

/-- The id written as exactly 32 hex digits, in either case. -/
def ofHex? (s : String) : Option CellId :=
  let cs := s.toList
  if cs.length = 32 then do
    return ⟨← word? (cs.take 16), ← word? (cs.drop 16)⟩
  else none

/-- How an unnamed cell shows: `…` and its last 5 hex digits. -/
def short (c : CellId) : String := "…" ++ (c.hex.drop 27).toString

/-- A new id, from the system's random numbers. -/
def new : IO CellId := do
  let bytes ← IO.getRandomBytes 16
  let word (from_ : Nat) : UInt64 :=
    (List.range 8).foldl (fun acc i => acc <<< 8 ||| (bytes.get! (from_ + i)).toUInt64) 0
  return ⟨word 0, word 8⟩

instance : ToString CellId := ⟨hex⟩

end CellId

/-- Where an element is in a list: a non-empty byte string whose last byte
isn't zero, read as a binary fraction, so there is always one between any
two. Ordered byte by byte. -/
abbrev Position := List UInt8

namespace Position

/-- Whether one position is before another. -/
def lt (a b : Position) : Bool := compare a b == .lt

/-- A position after `low`, with no upper bound: `low`'s bytes while they
are 255, then one halfway from the next byte to the top. -/
def above : Position → Position
  | [] => [128]
  | a :: as => if a = 255 then 255 :: above as else [((a.toNat + 256) / 2).toUInt8]

/-- A position strictly between `low` and `high`, taken as the least and
the greatest when absent. -/
def between : Option Position → Option Position → Position
  | low, none => above (low.getD [])
  | low, some high => go (low.getD []) high
where
  go : Position → Position → Position
    | _, [] => [128]  -- no room: `high` should be greater than `low`
    | [], b :: bs =>
      if b ≥ 2 then [b / 2]
      else if b = 1 then 0 :: above []
      else 0 :: go [] bs
    | a :: as, b :: bs =>
      if b.toNat ≥ a.toNat + 2 then [((a.toNat + b.toNat) / 2).toUInt8]
      else if b.toNat = a.toNat + 1 then a :: above as
      else a :: go as bs

/-- `n` positions, evenly spread, in order. -/
def spread (n : Nat) : List Position :=
  (List.range n).map fun i =>
    let v := 65536 * (i + 1) / (n + 1)
    let hi := (v / 256).toUInt8
    let lo := (v % 256).toUInt8
    if lo = 0 then [hi] else [hi, lo]

end Position

/-- The rule a first key must pass: any key does. -/
abbrev Any {κ : Type} : κ → Prop := fun _ => True

/-- The rule a key must pass to come after `key`: it's later in the keys'
order. -/
abbrev After {κ : Type} [Ord κ] (key : κ) : κ → Prop := fun next => compare key next = .lt

/-- Values by key, from some entry on: what a record's fields are, by
label, and what a list's elements are, by position. `allows` is the rule
the first key must pass; the entries after an entry must have keys `After`
its own. So entries are in key order with no key twice, and there is no
way to build them otherwise: an entry can't be put first without the proof
its key is allowed there (`Ordered.ascending`).

The proof is checked when the program is built and isn't there when it
runs: an entry is its key, its value and the entries after it. -/
inductive Ordered (κ : Type) [Ord κ] (α : Type) : (κ → Prop) → Type where
  | nil {allows : κ → Prop} : Ordered κ α allows
  | cons {allows : κ → Prop} (key : κ) (allowed : allows key) (value : α)
      (rest : Ordered κ α (After key)) : Ordered κ α allows

inductive Value where
  | cell (id : CellId)
  | blob (bytes : List UInt8)
  | list (items : Ordered Position Value Any)
  | record (fields : Ordered CellId Value Any)

/-- A record's fields, from some field on: values by label, in label
order. -/
abbrev Fields (allows : CellId → Prop) := Ordered CellId Value allows

/-- A whole record's fields: the first label can be any. -/
abbrev Record := Fields Any

/-- A list's elements, from some element on: values by position, in
position order. -/
abbrev Items (allows : Position → Prop) := Ordered Position Value allows

/-- A whole list's elements: the first position can be any. -/
abbrev Elements := Items Any

instance : Inhabited Value := ⟨.cell default⟩
instance {κ : Type} [Ord κ] {α : Type} {allows : κ → Prop} : Inhabited (Ordered κ α allows) := ⟨.nil⟩

mutual
/-- Whether two values are equal, decided through their structure. A value
held in two places is one object, and `withPtrEqDecEq` answers for it
without looking inside: comparing a document with itself after an edit
looks only at what the edit touched. -/
def Value.decEq : (a b : Value) → Decidable (a = b)
  | .cell a, .cell b => if h : a = b then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .blob a, .blob b => if h : a = b then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .list a, .list b =>
    match Value.decItems a b with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by intro e; cases e; exact h rfl)
  | .record a, .record b =>
    match Value.decFields a b with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by intro e; cases e; exact h rfl)
  | .cell _, .blob _ | .cell _, .list _ | .cell _, .record _ => isFalse nofun
  | .blob _, .cell _ | .blob _, .list _ | .blob _, .record _ => isFalse nofun
  | .list _, .cell _ | .list _, .blob _ | .list _, .record _ => isFalse nofun
  | .record _, .cell _ | .record _, .blob _ | .record _, .list _ => isFalse nofun

def Value.decItems {allows : Position → Prop} : (a b : Items allows) → Decidable (a = b)
  | .nil, .nil => isTrue rfl
  | .nil, .cons .. => isFalse nofun
  | .cons .., .nil => isFalse nofun
  | .cons p _ v xs, .cons q _ w ys =>
    if hp : p = q then
      match q, hp, ys with
      | _, rfl, ys =>
        match withPtrEqDecEq v w (fun _ => Value.decEq v w) with
        | isTrue hv =>
          match Value.decItems xs ys with
          | isTrue ht => isTrue (by rw [hv, ht])
          | isFalse ht => isFalse (by intro e; injection e with _ _ _ e4; exact ht e4)
        | isFalse hv => isFalse (by intro e; injection e with _ _ e3 _; exact hv e3)
    else isFalse (by intro e; injection e with _ e2 _ _; exact hp e2)

def Value.decFields {allows : CellId → Prop} : (a b : Fields allows) → Decidable (a = b)
  | .nil, .nil => isTrue rfl
  | .nil, .cons .. => isFalse nofun
  | .cons .., .nil => isFalse nofun
  | .cons p _ v xs, .cons q _ w ys =>
    if hp : p = q then
      match q, hp, ys with
      | _, rfl, ys =>
        match withPtrEqDecEq v w (fun _ => Value.decEq v w) with
        | isTrue hv =>
          match Value.decFields xs ys with
          | isTrue ht => isTrue (by rw [hv, ht])
          | isFalse ht => isFalse (by intro e; injection e with _ _ _ e4; exact ht e4)
        | isFalse hv => isFalse (by intro e; injection e with _ _ e3 _; exact hv e3)
    else isFalse (by intro e; injection e with _ e2 _ _; exact hp e2)
end

instance : DecidableEq Value := fun a b => withPtrEqDecEq a b (fun _ => Value.decEq a b)

/-- Whether a value is stored data, a record, a list or a blob, and not a
reference to a cell. -/
def Value.stored : Value → Bool
  | .cell _ => false
  | _ => true

/-- Stored data: a value that isn't a reference to a cell. It's what a
cell's definition is, so following a cell always comes to data, never
to another reference alone. It's the value itself, with the proof; the
proof is checked when the program is built and isn't there when it
runs. -/
def TreeValue := { v : Value // v.stored = true }

namespace TreeValue

/-- Stored data, as the value it is. -/
def value (t : TreeValue) : Value := t.val

instance : Coe TreeValue Value := ⟨value⟩

instance : DecidableEq TreeValue := inferInstanceAs (DecidableEq { v : Value // v.stored = true })

@[match_pattern] abbrev blob (bytes : List UInt8) : TreeValue := ⟨.blob bytes, rfl⟩

@[match_pattern] abbrev list (items : Ordered Position Value Any) : TreeValue := ⟨.list items, rfl⟩

@[match_pattern] abbrev record (fields : Ordered CellId Value Any) : TreeValue := ⟨.record fields, rfl⟩

instance : Inhabited TreeValue := ⟨.record .nil⟩

theorem value_stored (t : TreeValue) : t.value.stored = true := t.property

/-- Stored data isn't a reference. -/
theorem value_ne_cell (t : TreeValue) (c : CellId) : t.value ≠ .cell c := by
  intro h
  have is := t.value_stored
  rw [h] at is
  cases is

/-- Stored data that's the same value is the same stored data. -/
theorem value_inj {a b : TreeValue} (h : a.value = b.value) : a = b := Subtype.ext h

end TreeValue

/-- A value as stored data; none for a reference. -/
def Value.tree? (v : Value) : Option TreeValue := if h : v.stored = true then some ⟨v, h⟩ else none

theorem Value.tree_of_stored (v : Value) (h : v.stored = true) : v.tree? = some ⟨v, h⟩ := by
  simp only [Value.tree?, h, dite_true]

theorem Value.tree_cell (c : CellId) : (Value.cell c).tree? = none := rfl

theorem TreeValue.tree_value (t : TreeValue) : t.value.tree? = some t := Value.tree_of_stored t.val t.property

theorem Value.tree_some (v : Value) (t : TreeValue) (h : v.tree? = some t) : t.value = v := by
  simp only [Value.tree?] at h
  split at h
  · cases h; rfl
  · cases h

/-- Whether two values are equal: at once if they're the one object. -/
def equal {α : Type} [DecidableEq α] (a b : α) : Bool :=
  withPtrEq a b (fun _ => decide (a = b)) (by intro h; simp [h])

theorem equal_refl {α : Type} [DecidableEq α] (a : α) : equal a a = true := decide_eq_true rfl

theorem equal_sound {α : Type} [DecidableEq α] (a b : α) (h : equal a b = true) : a = b := of_decide_eq_true h

/-- A value that's compared as one object first: two that are the same
object are equal without being looked into. For what's held and passed
along unchanged. -/
structure Shared (α : Type) where
  val : α
  deriving Inhabited

instance {α : Type} [DecidableEq α] : DecidableEq (Shared α) := fun a b =>
  withPtrEqDecEq a b fun _ =>
    if h : a.val = b.val then isTrue (by cases a; cases b; simp at h; rw [h])
    else isFalse (by intro e; exact h (by rw [e]))

/-- A step of a path: into a record's field, into a list's element, or
from a cell to its definition, which is somewhere else in the document. -/
inductive Step where
  | key (label : CellId)
  | element (position : Position)
  | follow
  deriving DecidableEq, Inhabited

/-- Whether a step stays within the value it's taken in: a `follow`
doesn't. -/
def Step.inTree : Step → Bool
  | .follow => false
  | _ => true

/-- A step that stays within one stored value: a path's step that isn't a
`follow`. It's the step itself, with the proof; the proof is checked when
the program is built and isn't there when it runs. -/
def TreeStep := { s : Step // s.inTree = true }

instance : DecidableEq TreeStep := inferInstanceAs (DecidableEq { s : Step // s.inTree = true })

/-- Into a record's field. -/
@[match_pattern] abbrev TreeStep.key (label : CellId) : TreeStep := ⟨.key label, rfl⟩

/-- Into a list's element. -/
@[match_pattern] abbrev TreeStep.element (position : Position) : TreeStep := ⟨.element position, rfl⟩

instance : Inhabited TreeStep := ⟨.key default⟩

/-- A tree step, as the path's step it is. -/
def TreeStep.step (s : TreeStep) : Step := s.val

instance : Coe TreeStep Step := ⟨TreeStep.step⟩

@[simp] theorem TreeStep.step_key (label : CellId) : (TreeStep.key label).step = .key label := rfl

@[simp] theorem TreeStep.step_element (position : Position) :
    (TreeStep.element position).step = .element position := rfl

/-- A tree step isn't a `follow`. -/
theorem TreeStep.step_ne_follow (s : TreeStep) : s.step ≠ .follow := by
  intro h
  have stays := s.property
  rw [show s.val = Step.follow from h] at stays
  cases stays

/-- A tree step is a field's or an element's: what a proof by cases on one
goes by. -/
@[elab_as_elim, cases_eliminator]
def TreeStep.cases {motive : TreeStep → Sort u} (key : ∀ label, motive (.key label))
    (element : ∀ position, motive (.element position)) : ∀ s, motive s
  | ⟨.key label, _⟩ => key label
  | ⟨.element position, _⟩ => element position

/-- A path's step as a tree step; none for a `follow`. -/
def Step.tree? : Step → Option TreeStep
  | .key label => some (.key label)
  | .element position => some (.element position)
  | .follow => none

/-- Steps within one stored value. -/
abbrev TreePath := List TreeStep

/-- A route from a document's root, through fields, elements and cells'
definitions. -/
abbrev Path := List Step

/-! Plain lists of entries, each a key and its value, kept in key order:
what the ordered type's operations are said in terms of. -/
namespace Sorted

variable {κ : Type} [Ord κ] {α : Type}

/-- Entries with a key's value set: replaced where the key is, else put
in at its place in the order. What `Ordered.set` does, said of the list of
entries (`Ordered.toList_set`). -/
def set (entries : List (κ × α)) (key : κ) (v : α) : List (κ × α) :=
  match entries with
  | [] => [(key, v)]
  | (k, w) :: rest =>
    match compare key k with
    | .lt => (key, v) :: (k, w) :: rest
    | .eq => (key, v) :: rest
    | .gt => (k, w) :: set rest key v

/-- Where a key's entry lands when it's set: how many entries are before
it, and whether there's one with the key there already, which it takes
the place of. -/
def landing (key : κ) : List (κ × α) → Nat × Bool
  | [] => (0, false)
  | (k, _) :: rest =>
    match compare key k with
    | .lt => (0, false)
    | .eq => (0, true)
    | .gt =>
      let r := landing key rest
      (r.1 + 1, r.2)

end Sorted

namespace Ordered

variable {κ : Type} [Ord κ] {α : Type}

/-- The entries as a list, each a key and its value, in key order. -/
def toList {allows : κ → Prop} : Ordered κ α allows → List (κ × α)
  | .nil => []
  | .cons key _ value rest => (key, value) :: rest.toList

/-- A key's value, if there's an entry with the key. -/
def get? [BEq κ] {allows : κ → Prop} : Ordered κ α allows → κ → Option α
  | .nil, _ => none
  | .cons k _ value rest, key => if k == key then some value else rest.get? key

/-- The same entries under a rule their first key also passes. -/
def relax {allows wider : κ → Prop} (passes : ∀ k, allows k → wider k) : Ordered κ α allows → Ordered κ α wider
  | .nil => .nil
  | .cons key allowed value rest => .cons key (passes key allowed) value rest

/-- The entries with each value changed, the keys as they were. -/
def mapValues {allows : κ → Prop} (f : κ → α → α) : Ordered κ α allows → Ordered κ α allows
  | .nil => .nil
  | .cons key allowed value rest => .cons key allowed (f key value) (rest.mapValues f)

/-- The entries with the value of the one at `i`, counting from the
first, changed. -/
def modifyAt {allows : κ → Prop} (f : α → α) : Ordered κ α allows → Nat → Ordered κ α allows
  | .nil, _ => .nil
  | .cons key allowed value rest, 0 => .cons key allowed (f value) rest
  | .cons key allowed value rest, i + 1 => .cons key allowed value (rest.modifyAt f i)

/-- The entries folded into one value, from the first, without a list
of them being made. -/
def foldl {β : Type} {allows : κ → Prop} (f : β → κ → α → β) (init : β) : Ordered κ α allows → β
  | .nil => init
  | .cons key _ value rest => rest.foldl f (f init key value)

/-- How many entries there are. -/
def size {allows : κ → Prop} : Ordered κ α allows → Nat
  | .nil => 0
  | .cons _ _ _ rest => rest.size + 1

/-- The entry at `i`, counting from the first. -/
def nth? {allows : κ → Prop} : Ordered κ α allows → Nat → Option (κ × α)
  | .nil, _ => none
  | .cons key _ value _, 0 => some (key, value)
  | .cons _ _ _ rest, i + 1 => rest.nth? i

/-- Where a key's entry is, counting from the first. -/
def indexOf? [BEq κ] {allows : κ → Prop} : Ordered κ α allows → κ → Option Nat
  | .nil, _ => none
  | .cons k _ _ rest, key => if k == key then some 0 else (rest.indexOf? key).map (· + 1)

/-- Where a key's entry lands when it's set: how many entries are before
it, and whether there's one with the key there already. -/
def landing {allows : κ → Prop} (key : κ) : Ordered κ α allows → Nat × Bool
  | .nil => (0, false)
  | .cons k _ _ rest =>
    match compare key k with
    | .lt => (0, false)
    | .eq => (0, true)
    | .gt =>
      let r := rest.landing key
      (r.1 + 1, r.2)

section order

variable [Std.TransCmp (compare : κ → κ → Ordering)]

/-- The entries with a key's value set: replaced where the key is, else
put in at its place in the order. -/
def set {allows : κ → Prop} : Ordered κ α allows → (key : κ) → allows key → α → Ordered κ α allows
  | .nil, key, allowed, v => .cons key allowed v .nil
  | .cons k kAllowed w rest, key, allowed, v =>
    match order : compare key k with
    | .lt => .cons key allowed v (.cons k order w rest)
    | .eq => .cons k kAllowed v rest
    | .gt => .cons k kAllowed w (rest.set key (Std.OrientedCmp.lt_of_gt order) v)

/-- The entries without a key's. `onward`: a key after an allowed one is
allowed, which is so of both rules there are. -/
def erase [BEq κ] {allows : κ → Prop} (onward : ∀ a b, allows a → After a b → allows b) :
    Ordered κ α allows → κ → Ordered κ α allows
  | .nil, _ => .nil
  | .cons k kAllowed w rest, key =>
    if k == key then rest.relax (onward k · kAllowed)
    else .cons k kAllowed w (rest.erase (fun _ _ before after => Std.TransCmp.lt_trans before after) key)

/-- The entries without the one at `i`, counting from the first. -/
def eraseAt {allows : κ → Prop} (onward : ∀ a b, allows a → After a b → allows b) :
    Ordered κ α allows → Nat → Ordered κ α allows
  | .nil, _ => .nil
  | .cons k kAllowed _ rest, 0 => rest.relax (onward k · kAllowed)
  | .cons k kAllowed w rest, i + 1 =>
    .cons k kAllowed w (rest.eraseAt (fun _ _ before after => Std.TransCmp.lt_trans before after) i)

/-- Entries of the keys and values given, in whatever order they're
given: a key given twice keeps its first value. Given in key order, each
is put first without looking further. -/
def ofList (entries : List (κ × α)) : Ordered κ α Any :=
  entries.foldr (fun (key, v) made => made.set key trivial v) .nil

/-- Entries after `low` have keys after `low`. -/
theorem above {low : κ} : (es : Ordered κ α (After low)) → ∀ x ∈ es.toList, compare low x.1 = .lt
  | .nil => by simp [toList]
  | .cons key allowed _ rest => by
    have later := above rest
    simp only [toList, List.mem_cons, forall_eq_or_imp]
    exact ⟨allowed, fun x here => Std.TransCmp.lt_trans allowed (later x here)⟩

/-- **Entries are in key order**, each key before every one after it, so
no key is there twice. It is so of every record's fields and every list's
elements there are. -/
theorem ascending {allows : κ → Prop} :
    (es : Ordered κ α allows) → es.toList.Pairwise fun a b => compare a.1 b.1 = .lt
  | .nil => by simp [toList]
  | .cons _ _ _ rest => by
    simp only [toList, List.pairwise_cons]
    exact ⟨above rest, ascending rest⟩

end order

/-- **Entries are what their list is**: two with the same list are the
same, so two records with the same fields are the same record, and two
lists with the same elements the same list. -/
theorem toList_inj {allows : κ → Prop} : (a b : Ordered κ α allows) → a.toList = b.toList → a = b
  | .nil, .nil, _ => rfl
  | .nil, .cons .., same => by simp [toList] at same
  | .cons .., .nil, same => by simp [toList] at same
  | .cons k _ v rest, .cons k' _ v' rest', same => by
    simp only [toList, List.cons.injEq, Prod.mk.injEq] at same
    obtain ⟨⟨rfl, rfl⟩, later⟩ := same
    rw [toList_inj rest rest' later]

@[simp] theorem toList_nil {allows : κ → Prop} : (nil : Ordered κ α allows).toList = [] := rfl

@[simp] theorem toList_cons {allows : κ → Prop} (k : κ) (allowed : allows k) (v : α)
    (rest : Ordered κ α (After k)) : (cons k allowed v rest).toList = (k, v) :: rest.toList := rfl

@[simp] theorem toList_relax {allows wider : κ → Prop} (passes : ∀ k, allows k → wider k) :
    (es : Ordered κ α allows) → (es.relax passes).toList = es.toList
  | .nil => rfl
  | .cons .. => rfl

/-- A key's value is the value beside the key in the list. -/
theorem get?_eq [BEq κ] {allows : κ → Prop} (key : κ) :
    (es : Ordered κ α allows) → es.get? key = (es.toList.find? (·.1 == key)).map (·.2)
  | .nil => rfl
  | .cons k _ v rest => by
    simp only [get?, toList, List.find?_cons]
    cases k == key
    · simpa using get?_eq key rest
    · simp

@[simp] theorem get?_relax [BEq κ] {allows wider : κ → Prop} (passes : ∀ k, allows k → wider k) (key : κ) :
    (es : Ordered κ α allows) → (es.relax passes).get? key = es.get? key
  | .nil => rfl
  | .cons .. => rfl

/-- Entries under the rule they already pass are the same entries. -/
@[simp] theorem relax_self {allows : κ → Prop} (passes : ∀ k, allows k → allows k) (es : Ordered κ α allows) :
    es.relax passes = es := toList_inj _ _ (toList_relax passes es)

/-- Changing each value changes each in the list. -/
theorem toList_mapValues {allows : κ → Prop} (f : κ → α → α) :
    (es : Ordered κ α allows) → (es.mapValues f).toList = es.toList.map fun x => (x.1, f x.1 x.2)
  | .nil => rfl
  | .cons _ _ _ rest => by simp [mapValues, toList, toList_mapValues f rest]

/-- A key's value among changed values is its value, changed. -/
theorem get?_mapValues [BEq κ] [LawfulBEq κ] {allows : κ → Prop} (f : κ → α → α) (key : κ) :
    (es : Ordered κ α allows) → (es.mapValues f).get? key = (es.get? key).map (f key)
  | .nil => rfl
  | .cons k _ v rest => by
    simp only [mapValues, get?]
    by_cases same : k == key
    · simp [eq_of_beq same]
    · simp [same, get?_mapValues f key rest]

theorem foldl_eq {β : Type} {allows : κ → Prop} (f : β → κ → α → β) :
    (es : Ordered κ α allows) → (init : β) → es.foldl f init = es.toList.foldl (fun b x => f b x.1 x.2) init
  | .nil, _ => rfl
  | .cons _ _ _ rest, init => by simp [foldl, toList, foldl_eq f rest]

theorem size_eq {allows : κ → Prop} : (es : Ordered κ α allows) → es.size = es.toList.length
  | .nil => rfl
  | .cons _ _ _ rest => by simp [size, toList, size_eq rest]

theorem nth?_eq {allows : κ → Prop} : (es : Ordered κ α allows) → (i : Nat) → es.nth? i = es.toList[i]?
  | .nil, _ => rfl
  | .cons _ _ _ _, 0 => rfl
  | .cons _ _ _ rest, i + 1 => by simp [nth?, toList, nth?_eq rest i]

theorem indexOf?_eq [BEq κ] {allows : κ → Prop} (key : κ) :
    (es : Ordered κ α allows) → es.indexOf? key = es.toList.findIdx? (·.1 == key)
  | .nil => rfl
  | .cons k _ _ rest => by
    simp only [indexOf?, toList, List.findIdx?_cons, indexOf?_eq key rest]

theorem landing_eq {allows : κ → Prop} (key : κ) :
    (es : Ordered κ α allows) → es.landing key = Sorted.landing key es.toList
  | .nil => rfl
  | .cons k _ _ rest => by
    simp only [landing, toList, Sorted.landing, landing_eq key rest]

/-- Changing the value at `i` changes it in the list, where there's one. -/
theorem toList_modifyAt {allows : κ → Prop} (f : α → α) :
    (es : Ordered κ α allows) → (i : Nat) →
      (es.modifyAt f i).toList = es.toList.modify i fun x => (x.1, f x.2)
  | .nil, _ => by simp [modifyAt, toList]
  | .cons _ _ _ _, 0 => by simp [modifyAt, toList]
  | .cons _ _ _ rest, i + 1 => by simp [modifyAt, toList, toList_modifyAt f rest i]

section order

variable [Std.TransCmp (compare : κ → κ → Ordering)]

/-- Setting a key's value is `Sorted.set` of the list. -/
theorem toList_set [Std.LawfulEqCmp (compare : κ → κ → Ordering)] {allows : κ → Prop} (key : κ) (v : α) :
    (es : Ordered κ α allows) → (allowed : allows key) →
      (es.set key allowed v).toList = Sorted.set es.toList key v
  | .nil, _ => rfl
  | .cons k _ w rest, allowed => by
    simp only [set, toList, Sorted.set]
    split <;> rename_i order <;> simp only [order, toList]
    · rw [Std.LawfulEqCmp.eq_of_compare order]
    · rw [toList_set key v rest]

/-- An entry set before all the entries there are is put first. -/
theorem set_first {allows : κ → Prop} {key : κ} (passes : ∀ k, After key k → allows k)
    (allowed : allows key) (v : α) :
    (rest : Ordered κ α (After key)) → (rest.relax passes).set key allowed v = .cons key allowed v rest
  | .nil => rfl
  | .cons k before w rest => by
    simp only [relax, set]
    split <;> rename_i order
    · rfl
    · rw [before] at order; cases order
    · rw [before] at order; cases order

/-- An entry set where the first entry has its key takes the first's
place. -/
theorem set_head {allows : κ → Prop} (k : κ) (kAllowed allowed : allows k) (w v : α)
    (rest : Ordered κ α (After k)) : (cons k kAllowed w rest).set k allowed v = cons k kAllowed v rest := by
  simp only [set]
  split <;> rename_i order
  · rw [Std.ReflCmp.compare_self (cmp := (compare : κ → κ → Ordering))] at order; cases order
  · rfl
  · rw [Std.ReflCmp.compare_self (cmp := (compare : κ → κ → Ordering))] at order; cases order

/-- Erasing the entry at `i` leaves the list without its `i`th. -/
theorem toList_eraseAt {allows : κ → Prop} :
    (es : Ordered κ α allows) → (onward : ∀ a b, allows a → After a b → allows b) → (i : Nat) →
      (es.eraseAt onward i).toList = es.toList.eraseIdx i
  | .nil, _, _ => by simp [eraseAt, toList]
  | .cons _ _ _ _, _, 0 => by simp [eraseAt, toList]
  | .cons _ _ _ rest, _, i + 1 => by simp [eraseAt, toList, toList_eraseAt rest _ i]

variable [BEq κ] [LawfulBEq κ]

/-- Entries after a key have no entry with that key. -/
theorem get?_after {key : κ} (es : Ordered κ α (After key)) : es.get? key = none := by
  rw [get?_eq, Option.map_eq_none_iff, List.find?_eq_none]
  intro x here same
  have after := above es x here
  rw [eq_of_beq same, Std.ReflCmp.compare_self (cmp := (compare : κ → κ → Ordering))] at after
  cases after

/-- Erasing a key's entry leaves the list without the key's. -/
theorem toList_erase {allows : κ → Prop} (key : κ) :
    (es : Ordered κ α allows) → (onward : ∀ a b, allows a → After a b → allows b) →
      (es.erase onward key).toList = es.toList.filter (·.1 != key)
  | .nil, _ => rfl
  | .cons k _ w rest, onward => by
    simp only [erase, toList]
    by_cases same : k == key
    · have isKey : k = key := by simpa using same
      simp only [same, ↓reduceIte, toList_relax]
      rw [List.filter_cons_of_neg (by simp [isKey])]
      refine (List.filter_eq_self.mpr fun x here => ?_).symm
      have after := above rest x here
      rw [isKey] at after
      simp only [bne_iff_ne, ne_eq]
      intro back
      rw [back, Std.ReflCmp.compare_self (cmp := (compare : κ → κ → Ordering))] at after
      cases after
    · simp only [same, Bool.false_eq_true, ↓reduceIte]
      rw [List.filter_cons_of_pos (by simpa using same), toList, toList_erase key rest]

end order

end Ordered

namespace Value

/-- A record's field. -/
def field? : Value → CellId → Option Value
  | .record fields, label => fields.get? label
  | _, _ => none

/-- The value one step in. -/
def step? : Value → TreeStep → Option Value
  | v, .key label => v.field? label
  | .list items, .element p => items.get? p
  | _, _ => none

/-- The value one step of a path in, within the one definition: a `follow`
isn't taken here. -/
def pathStep? (v : Value) (s : Step) : Option Value := s.tree?.bind v.step?

/-- The value along steps within it. -/
def at? (v : Value) : TreePath → Option Value
  | [] => some v
  | s :: rest => (v.step? s).bind (·.at? rest)

/-- The value with the one a step in set: a field or an element is added
or replaced; a step that doesn't fit declines. -/
def setStep : Value → TreeStep → Value → Option Value
  | .record fields, .key label, new => some (.record (fields.set label trivial new))
  | .list items, .element p, new => some (.list (items.set p trivial new))
  | _, _, _ => none

/-- The value without the one a step in. -/
def withoutStep : Value → TreeStep → Option Value
  | .record fields, .key label => some (.record (fields.erase (fun _ _ _ _ => trivial) label))
  | .list items, .element p => some (.list (items.erase (fun _ _ _ _ => trivial) p))
  | _, _ => none

/-- The value with the one along the steps set: the last step adds or
replaces; a container missing on the way declines. -/
def set (v : Value) : TreePath → Value → Option Value
  | [], new => some new
  | [s], new => v.setStep s new
  | s :: rest, new => do
    let inner ← (← v.step? s).set rest new
    v.setStep s inner

/-- The value without the one along the steps; nothing there declines. -/
def without (v : Value) : TreePath → Option Value
  | [] => none
  | [s] => v.withoutStep s
  | s :: rest => do
    let inner ← (← v.step? s).without rest
    v.setStep s inner

/-- A list of one element. -/
def listOne (p : Position) (v : Value) : Value := .list (.cons p trivial v .nil)

/-- A list of the values given, in the order given, at positions spread
evenly. (Up to 65,534 values: past that `Position.spread` gives a position
twice, and a value at a position already taken is left out.) -/
def listOf (vs : List Value) : Value := .list (Ordered.ofList ((Position.spread vs.length).zip vs))

end Value


/-- A document: one optional root value, and each cell's definition. The
table is one where two that hold the same definitions are the same table,
however each was built, so two documents with the same root and the same
definitions are the same document. -/
structure Document where
  root : Option Value := none
  cells : Std.ExtTreeMap CellId TreeValue := {}
  deriving Inhabited

/-- Where a slot is: under the root, or under a cell's definition. -/
inductive Start where
  | root
  | cell (id : CellId)
  deriving DecidableEq, Inhabited

/-- A slot: a place that holds a value, any value. The root is one; so is
a record's field or a list's element, a step or more within the root or
within a cell's definition. A cell's definition itself isn't one: it
holds stored data only (`TreeValue`). -/
inductive Slot where
  | root
  | within (start : Start) (first : TreeStep) (rest : TreePath)
  deriving DecidableEq, Inhabited

/-- Where a path leads: a slot, or, when it ends by following a cell, that
cell's definition. -/
inductive Place where
  | slot (s : Slot)
  | definition (c : CellId)
  deriving DecidableEq, Inhabited

namespace Document

/-- A cell's definition, if it has one. -/
def definition? (d : Document) (c : CellId) : Option Value := (d.cells.get? c).map (·.value)

/-- **A cell's definition is stored data**: following a cell never comes
to a reference alone. -/
theorem definition_stored (d : Document) (c : CellId) (v : Value) (h : d.definition? c = some v) :
    v.stored = true := by
  simp only [definition?, Option.map_eq_some_iff] at h
  obtain ⟨t, _, rfl⟩ := h
  exact t.value_stored

/-- The value along a path from the root, following cells to their
definitions where the path says. -/
def at? (d : Document) (path : Path) : Option Value :=
  go d.root path
where
  go : Option Value → Path → Option Value
    | v, [] => v
    | some (.cell c), .follow :: rest => go (d.definition? c) rest
    | some v, s :: rest => go (v.pathStep? s) rest
    | none, _ :: _ => none

/-- A path split at its last `follow`: the path to the cell it follows, if
it follows one, and the steps after, which stay within one value. -/
def split : Path → Option Path × TreePath
  | [] => (none, [])
  | s :: rest =>
    match split rest, s with
    | (some toCell, steps), s => (some (s :: toCell), steps)
    | (none, steps), .key label => (none, .key label :: steps)
    | (none, steps), .element p => (none, .element p :: steps)
    | (none, steps), .follow => (some [], steps)

/-- **A path split loses nothing**: it's the path to the cell, a `follow`,
and the steps after; or, with no `follow`, the steps alone. -/
theorem split_path (path : Path) :
    path = match split path with
      | (some toCell, steps) => toCell ++ .follow :: steps.map TreeStep.step
      | (none, steps) => steps.map TreeStep.step := by
  induction path with
  | nil => rfl
  | cons s rest ih =>
    simp only [split]
    rcases h : split rest with ⟨_ | toCell, steps⟩
    · rw [h] at ih
      cases s <;> simp [ih]
    · rw [h] at ih
      simp [ih]

/-- Where a path leads: a slot under the root or under the definition of
the last cell it follows, or that cell's definition, if following it is
the path's last step. None where the path to that cell doesn't lead to
one. -/
def place? (d : Document) (path : Path) : Option Place :=
  match split path with
  | (none, []) => some (.slot .root)
  | (none, s :: rest) => some (.slot (.within .root s rest))
  | (some toCell, steps) =>
    match d.at? toCell, steps with
    | some (.cell c), [] => some (.definition c)
    | some (.cell c), s :: rest => some (.slot (.within (.cell c) s rest))
    | _, _ => none

/-- The value slots are under. -/
def startValue? (d : Document) : Start → Option Value
  | .root => d.root
  | .cell c => d.definition? c

/-- The value in a slot. -/
def held (d : Document) : Slot → Option Value
  | .root => d.root
  | .within start s rest => (d.startValue? start).bind (·.at? (s :: rest))

/-- The value at a place. -/
def valueAt (d : Document) : Place → Option Value
  | .slot s => d.held s
  | .definition c => d.definition? c

/-- The document with the value slots are under set. A cell's definition
is stored data, so a reference there is refused. -/
def setStart (d : Document) : Start → Value → Option Document
  | .root, v => some { d with root := some v }
  | .cell c, v => v.tree?.map fun t => { d with cells := d.cells.insert c t }

/-- The document with the value at a place set, said plainly. -/
def setAt (d : Document) : Place → Value → Option Document
  | .slot .root, v => some { d with root := some v }
  | .slot (.within start s rest), v => do
    let inner ← (← d.startValue? start).set (s :: rest) v
    d.setStart start inner
  | .definition c, v => v.tree?.map fun t => { d with cells := d.cells.insert c t }

/-- The document without the value at a place: an element or a field
goes; at a cell's definition, the definition goes; at the root, the
document empties. -/
def deleteAt (d : Document) : Place → Option Document
  | .slot .root => some { d with root := none }
  | .slot (.within start s rest) => do
    let inner ← (← d.startValue? start).without (s :: rest)
    d.setStart start inner
  | .definition c => some { d with cells := d.cells.erase c }

/-- Sets the value along a path from the root. -/
def set (d : Document) (path : Path) (v : Value) : Option Document :=
  (d.place? path).bind (d.setAt · v)

/-- Deletes the value along a path from the root. -/
def delete (d : Document) (path : Path) : Option Document :=
  (d.place? path).bind d.deleteAt

end Document

end Progred
