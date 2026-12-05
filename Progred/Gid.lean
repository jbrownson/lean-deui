import Std.Data.ExtTreeMap

/-!
GID: the data Progred edits. A document is one optional root value and a
table from cells to their definitions. A value is a reference to a cell,
a blob of bytes, a list, or a record whose labels are cells. There are no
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

def lt : Position → Position → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a < b || (a == b && lt as bs)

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

/-- The rule a record's first label must pass: any label does. -/
abbrev Any : CellId → Prop := fun _ => True

/-- The rule a label must pass to come after `label`: it's later in the
order of cells. -/
abbrev After (label : CellId) : CellId → Prop := fun next => compare label next = .lt

mutual
inductive Value where
  | cell (id : CellId)
  | blob (bytes : List UInt8)
  | list (items : List (Position × Value))
  | record (fields : Fields Any)

/-- A record's fields, from some field on. `allows` is the rule the first
label must pass; the fields after a field must have labels `After` its
own. So fields are in label order with no label twice, and there is no
way to build them otherwise: a field can't be put first without the proof
its label is allowed there (`Fields.ascending`).

The proof is checked when the program is built and isn't there when it
runs: a field is its label, its value and the fields after it. -/
inductive Fields : (CellId → Prop) → Type where
  | nil {allows : CellId → Prop} : Fields allows
  | cons {allows : CellId → Prop} (label : CellId) (allowed : allows label) (value : Value)
      (rest : Fields (After label)) : Fields allows
end

/-- A whole record's fields: the first label can be any. -/
abbrev Record := Fields Any

instance : Inhabited Value := ⟨.cell default⟩
instance {allows : CellId → Prop} : Inhabited (Fields allows) := ⟨.nil⟩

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

def Value.decItems : (a b : List (Position × Value)) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse nofun
  | _ :: _, [] => isFalse nofun
  | (p, v) :: xs, (q, w) :: ys =>
    if hp : p = q then
      match withPtrEqDecEq v w (fun _ => Value.decEq v w) with
      | isTrue hv =>
        match Value.decItems xs ys with
        | isTrue ht => isTrue (by rw [hp, hv, ht])
        | isFalse ht => isFalse (by intro e; injection e with _ e2; exact ht e2)
      | isFalse hv => isFalse (by intro e; injection e with e1 _; injection e1 with _ e3; exact hv e3)
    else isFalse (by intro e; injection e with e1 _; injection e1 with e3 _; exact hp e3)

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

/-- A step from a value to one inside it: a record's field, a list's
element, or from a cell to its definition. -/
inductive Step where
  | key (label : CellId)
  | element (position : Position)
  | follow
  deriving DecidableEq, Inhabited

abbrev Path := List Step

/-- Fields set as a plain list in label order: what `Fields.set` does, said
of the list of fields (`Fields.toList_set`). -/
def Value.setField (fields : List (CellId × Value)) (label : CellId) (v : Value) : List (CellId × Value) :=
  match fields with
  | [] => [(label, v)]
  | (l, w) :: rest =>
    match compare label l with
    | .lt => (label, v) :: (l, w) :: rest
    | .eq => (label, v) :: rest
    | .gt => (l, w) :: setField rest label v

namespace Fields

/-- The fields as a list, each a label and its value, in label order. -/
def toList {allows : CellId → Prop} : Fields allows → List (CellId × Value)
  | .nil => []
  | .cons label _ value rest => (label, value) :: rest.toList

/-- A label's value, if there's a field with the label. -/
def get? {allows : CellId → Prop} : Fields allows → CellId → Option Value
  | .nil, _ => none
  | .cons l _ value rest, label => if l == label then some value else rest.get? label

/-- The same fields under a rule their first label also passes. -/
def relax {allows wider : CellId → Prop} (passes : ∀ l, allows l → wider l) : Fields allows → Fields wider
  | .nil => .nil
  | .cons label allowed value rest => .cons label (passes label allowed) value rest

/-- The fields with a label's value set: replaced where the label is,
else put in at its place in the order. -/
def set {allows : CellId → Prop} : Fields allows → (label : CellId) → allows label → Value → Fields allows
  | .nil, label, allowed, v => .cons label allowed v .nil
  | .cons l lAllowed w rest, label, allowed, v =>
    match order : compare label l with
    | .lt => .cons label allowed v (.cons l order w rest)
    | .eq => .cons l lAllowed v rest
    | .gt => .cons l lAllowed w (rest.set label (Std.OrientedCmp.lt_of_gt order) v)

/-- The fields without a label's. `onward`: a label after an allowed one is
allowed, which is so of both rules there are. -/
def erase {allows : CellId → Prop} (onward : ∀ a b, allows a → After a b → allows b) :
    Fields allows → CellId → Fields allows
  | .nil, _ => .nil
  | .cons l lAllowed w rest, label =>
    if l == label then rest.relax (onward l · lAllowed)
    else .cons l lAllowed w (rest.erase (fun _ _ before after => Std.TransCmp.lt_trans before after) label)

/-- The fields with each value changed, the labels as they were. -/
def mapValues {allows : CellId → Prop} (f : CellId → Value → Value) : Fields allows → Fields allows
  | .nil => .nil
  | .cons label allowed value rest => .cons label allowed (f label value) (rest.mapValues f)

/-- A record of the fields given, in whatever order they're given: a label
given twice keeps its last value. -/
def ofList (fields : List (CellId × Value)) : Record :=
  fields.foldl (fun record (label, v) => record.set label trivial v) .nil

/-- Fields after `low` have labels after `low`. -/
theorem above {low : CellId} : (fs : Fields (After low)) → ∀ x ∈ fs.toList, compare low x.1 = .lt
  | .nil => by simp [toList]
  | .cons label allowed _ rest => by
    have later := above rest
    simp only [toList, List.mem_cons, forall_eq_or_imp]
    exact ⟨allowed, fun x here => Std.TransCmp.lt_trans allowed (later x here)⟩

/-- **A record's fields are in label order**, each label before every one
after it, so no label is there twice. It is so of every record there is. -/
theorem ascending {allows : CellId → Prop} :
    (fs : Fields allows) → fs.toList.Pairwise fun a b => compare a.1 b.1 = .lt
  | .nil => by simp [toList]
  | .cons _ _ _ rest => by
    simp only [toList, List.pairwise_cons]
    exact ⟨above rest, ascending rest⟩

/-- **A record is what its list of fields is**: two with the same list are
the same record. -/
theorem toList_inj {allows : CellId → Prop} : (a b : Fields allows) → a.toList = b.toList → a = b
  | .nil, .nil, _ => rfl
  | .nil, .cons .., same => by simp [toList] at same
  | .cons .., .nil, same => by simp [toList] at same
  | .cons l _ v rest, .cons l' _ v' rest', same => by
    simp only [toList, List.cons.injEq, Prod.mk.injEq] at same
    obtain ⟨⟨rfl, rfl⟩, later⟩ := same
    rw [toList_inj rest rest' later]

@[simp] theorem toList_nil {allows : CellId → Prop} : (nil : Fields allows).toList = [] := rfl

@[simp] theorem toList_cons {allows : CellId → Prop} (l : CellId) (allowed : allows l) (v : Value)
    (rest : Fields (After l)) : (cons l allowed v rest).toList = (l, v) :: rest.toList := rfl

@[simp] theorem toList_relax {allows wider : CellId → Prop} (passes : ∀ l, allows l → wider l) :
    (fs : Fields allows) → (fs.relax passes).toList = fs.toList
  | .nil => rfl
  | .cons .. => rfl

/-- A label's value is the value beside the label in the list. -/
theorem get?_eq {allows : CellId → Prop} (label : CellId) :
    (fs : Fields allows) → fs.get? label = (fs.toList.find? (·.1 == label)).map (·.2)
  | .nil => rfl
  | .cons l _ v rest => by
    simp only [get?, toList, List.find?_cons]
    cases l == label
    · simpa using get?_eq label rest
    · simp

@[simp] theorem get?_relax {allows wider : CellId → Prop} (passes : ∀ l, allows l → wider l) (label : CellId) :
    (fs : Fields allows) → (fs.relax passes).get? label = fs.get? label
  | .nil => rfl
  | .cons .. => rfl

/-- Fields under the rule they already pass are the same fields. -/
@[simp] theorem relax_self {allows : CellId → Prop} (passes : ∀ l, allows l → allows l) (fs : Fields allows) :
    fs.relax passes = fs := toList_inj _ _ (toList_relax passes fs)

/-- Fields after a label have no field with that label. -/
theorem get?_after {label : CellId} (fs : Fields (After label)) : fs.get? label = none := by
  rw [get?_eq, Option.map_eq_none_iff, List.find?_eq_none]
  intro x here same
  have after := above fs x here
  rw [eq_of_beq same, Std.ReflCmp.compare_self (cmp := (compare : CellId → CellId → Ordering))] at after
  cases after

/-- A field set before all the fields there are is put first. -/
theorem set_first {allows : CellId → Prop} {label : CellId} (passes : ∀ l, After label l → allows l)
    (allowed : allows label) (v : Value) :
    (rest : Fields (After label)) → (rest.relax passes).set label allowed v = .cons label allowed v rest
  | .nil => rfl
  | .cons l before w rest => by
    simp only [relax, set]
    split <;> rename_i order
    · rfl
    · rw [before] at order; cases order
    · rw [before] at order; cases order

/-- Setting a field is `Value.setField` of the list. -/
theorem toList_set {allows : CellId → Prop} (label : CellId) (v : Value) :
    (fs : Fields allows) → (allowed : allows label) →
      (fs.set label allowed v).toList = Value.setField fs.toList label v
  | .nil, _ => rfl
  | .cons l _ w rest, allowed => by
    simp only [set, toList, Value.setField]
    split <;> rename_i order <;> simp only [order, toList]
    · rw [Std.LawfulEqCmp.eq_of_compare order]
    · rw [toList_set label v rest]

/-- Erasing a field leaves the list without the label's. -/
theorem toList_erase {allows : CellId → Prop} (label : CellId) :
    (fs : Fields allows) → (onward : ∀ a b, allows a → After a b → allows b) →
      (fs.erase onward label).toList = fs.toList.filter (·.1 != label)
  | .nil, _ => rfl
  | .cons l _ w rest, onward => by
    simp only [erase, toList]
    by_cases same : l == label
    · have isLabel : l = label := by simpa using same
      simp only [same, ↓reduceIte, toList_relax]
      rw [List.filter_cons_of_neg (by simp [isLabel])]
      refine (List.filter_eq_self.mpr fun x here => ?_).symm
      have after := above rest x here
      rw [isLabel] at after
      simp only [bne_iff_ne, ne_eq]
      intro back
      rw [back, Std.ReflCmp.compare_self (cmp := (compare : CellId → CellId → Ordering))] at after
      cases after
    · simp only [same, Bool.false_eq_true, ↓reduceIte]
      rw [List.filter_cons_of_pos (by simpa using same), toList, toList_erase label rest]

/-- Changing each value changes each in the list. -/
theorem toList_mapValues {allows : CellId → Prop} (f : CellId → Value → Value) :
    (fs : Fields allows) → (fs.mapValues f).toList = fs.toList.map fun x => (x.1, f x.1 x.2)
  | .nil => rfl
  | .cons _ _ _ rest => by simp [mapValues, toList, toList_mapValues f rest]

/-- A label's value among changed values is its value, changed. -/
theorem get?_mapValues {allows : CellId → Prop} (f : CellId → Value → Value) (label : CellId) :
    (fs : Fields allows) → (fs.mapValues f).get? label = (fs.get? label).map (f label)
  | .nil => rfl
  | .cons l _ v rest => by
    simp only [mapValues, get?]
    by_cases same : l == label
    · simp [eq_of_beq same]
    · simp [same, get?_mapValues f label rest]

end Fields

namespace Value

/-- A record's field. -/
def field? : Value → CellId → Option Value
  | .record fields, label => fields.get? label
  | _, _ => none

/-- A list with an element set at a position, its elements kept in order. -/
def setElement (items : List (Position × Value)) (p : Position) (v : Value) : List (Position × Value) :=
  match items with
  | [] => [(p, v)]
  | (q, w) :: rest =>
    if p == q then (p, v) :: rest
    else if Position.lt p q then (p, v) :: (q, w) :: rest
    else (q, w) :: setElement rest p v

/-- The value one step in, within one definition: a `follow` isn't taken
here. -/
def step? : Value → Step → Option Value
  | v, .key label => v.field? label
  | .list items, .element p => (items.find? (·.1 == p)).map (·.2)
  | _, _ => none

/-- The value along steps that stay in one definition. -/
def at? (v : Value) : List Step → Option Value
  | [] => some v
  | s :: rest => (v.step? s).bind (·.at? rest)

/-- The value with the one a step in set: a field or an element is added
or replaced; a step that doesn't fit declines. -/
def setStep : Value → Step → Value → Option Value
  | .record fields, .key label, new => some (.record (fields.set label trivial new))
  | .list items, .element p, new => some (.list (setElement items p new))
  | _, _, _ => none

/-- The value without the one a step in. -/
def withoutStep : Value → Step → Option Value
  | .record fields, .key label => some (.record (fields.erase (fun _ _ _ _ => trivial) label))
  | .list items, .element p => some (.list (items.filter (·.1 != p)))
  | _, _ => none

/-- The value with the one along the steps set: the last step adds or
replaces; a container missing on the way declines. -/
def set (v : Value) : List Step → Value → Option Value
  | [], new => some new
  | [s], new => v.setStep s new
  | s :: rest, new => do
    let inner ← (← v.step? s).set rest new
    v.setStep s inner

/-- The value without the one along the steps; nothing there declines. -/
def without (v : Value) : List Step → Option Value
  | [] => none
  | [s] => v.withoutStep s
  | s :: rest => do
    let inner ← (← v.step? s).without rest
    v.setStep s inner

end Value


/-- A document: one optional root value, and each cell's definition. The
table is one where two that hold the same definitions are the same table,
however each was built, so two documents with the same root and the same
definitions are the same document. -/
structure Document where
  root : Option Value := none
  cells : Std.ExtTreeMap CellId Value := {}
  deriving Inhabited

/-- A place a write lands: the root, or a cell's definition, then steps that
stay within it. -/
inductive Start where
  | root
  | cell (id : CellId)
  deriving BEq, Inhabited

structure Location where
  start : Start
  steps : List Step
  deriving BEq, Inhabited

namespace Document

/-- A cell's definition, if it has one. -/
def definition? (d : Document) (c : CellId) : Option Value := d.cells.get? c

/-- The value along a path from the root, following cells to their
definitions where the path says. -/
def at? (d : Document) (path : Path) : Option Value :=
  go d.root path
where
  go : Option Value → Path → Option Value
    | v, [] => v
    | some (.cell c), .follow :: rest => go (d.definition? c) rest
    | some v, s :: rest => go (v.step? s) rest
    | none, _ :: _ => none

/-- Splits a path at its last `follow`: the steps to the cell it follows,
and the steps after, within that cell's definition. -/
def splitLast (path : Path) : Option (Path × List Step) :=
  let rec go (before : Path) : Path → Option (Path × List Step) → Option (Path × List Step)
    | [], found => found
    | .follow :: rest, _ => go (before ++ [.follow]) rest (some (before, rest))
    | s :: rest, found => go (before ++ [s]) rest found
  go [] path none

/-- Where a write along a path lands: in the definition of the last cell
the path follows, or under the root. -/
def location? (d : Document) (path : Path) : Option Location :=
  match splitLast path with
  | none => some ⟨.root, path⟩
  | some (toCell, steps) =>
    match d.at? toCell with
    | some (.cell c) => some ⟨.cell c, steps⟩
    | _ => none

/-- The value at a location's start. -/
def startValue? (d : Document) : Start → Option Value
  | .root => d.root
  | .cell c => d.definition? c

def setStart (d : Document) : Start → Option Value → Document
  | .root, v => { d with root := v }
  | .cell c, some v => { d with cells := d.cells.insert c v }
  | .cell c, none => { d with cells := d.cells.erase c }

/-- The document with the value at a location set. -/
def setAt (d : Document) (l : Location) (v : Value) : Option Document :=
  match l.steps with
  | [] => some (d.setStart l.start (some v))
  | steps => do
    let inner ← (← d.startValue? l.start).set steps v
    return d.setStart l.start (some inner)

/-- The document without the value at a location: an element or a field
goes; at a cell, its definition goes; at the root, the document empties. -/
def deleteAt (d : Document) (l : Location) : Option Document :=
  match l.steps with
  | [] => some (d.setStart l.start none)
  | steps => do
    let inner ← (← d.startValue? l.start).without steps
    return d.setStart l.start (some inner)

/-- Sets the value along a path from the root. -/
def set (d : Document) (path : Path) (v : Value) : Option Document :=
  (d.location? path).bind (d.setAt · v)

/-- Deletes the value along a path from the root. -/
def delete (d : Document) (path : Path) : Option Document :=
  (d.location? path).bind d.deleteAt

end Document

end Progred
