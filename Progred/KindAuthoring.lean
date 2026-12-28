import Progred.Derived.Own
import Progred.Writes

/-! Grow a reusable record kind from an existing structure. A kind is a
normal, named cell definition, and its fields are the original labels,
not new identities allocated from their spelling. -/
namespace Progred.KindAuthoring

/-- Only populated, untyped records may introduce a kind. In particular,
a record with a malformed `isa` is not silently repaired or retyped. -/
def fields? (value : Value) : Option (Fields Any) :=
  match value with
  | .record fields => if fields.get? Kinds.isa == none && fields.size != 0 then
      some fields else none
  | _ => none

/-- Read field order as the ordinary record projection does. The field
identities and their values are taken from that record itself. -/
def labels (look : CellId → Option Value) (fields : Fields Any) : List CellId :=
  (Derived.ordered look fields.toList).map Prod.fst

theorem labels_perm (look : CellId → Option Value) (fields : Fields Any) :
    (labels look fields).Perm (fields.toList.map Prod.fst) :=
  (Derived.ordered_perm look fields.toList).map Prod.fst

/-- The new definition uses the field identities in display order. Its
projection is intentionally absent: the ordinary kinded projection is
already editable, and an author can replace it with a graph expression. -/
def definition (look : CellId → Option Value) (name : String) (fields : Fields Any) : Value :=
  Builtin.kind name (labels look fields)

/-- The record becomes the first instance of the new kind. No existing
field or nested value is reconstructed. -/
def firstInstance (fields : Fields Any) (kind : CellId) : Value :=
  .record (fields.set Kinds.isa trivial (.cell kind))

/-- Every field other than the kind marker is unchanged, including the
values' internal cell references and exact nested list positions. -/
theorem instance_field (fields : Fields Any) (kind field : CellId) (h : field ≠ Kinds.isa) :
    (firstInstance fields kind).field? field = (Value.record fields).field? field := by
  exact Ordered.get?_set_other fields Kinds.isa trivial (.cell kind) field h

/-- The new record refers to the newly declared kind by ID. -/
theorem instance_kind (fields : Fields Any) (kind : CellId) :
    (firstInstance fields kind).field? Kinds.isa = some (.cell kind) :=
  Ordered.get?_set_same fields Kinds.isa trivial (.cell kind)

/-- A reusable definition declares precisely the original fields, in the
same reading order. Every field's identity remains a cell reference. -/
theorem definition_fields (look : CellId → Option Value) (name : String) (fields : Fields Any) :
    (definition look name fields).field? Kinds.fields = some (Value.listOf ((labels look fields).map .cell)) := by
  unfold definition Builtin.kind Value.ofKind
  change (Value.record ((_ : Fields Any).set Kinds.fields trivial _)).field? Kinds.fields = some _
  exact Ordered.get?_set_same _ _ _ _

/-- The resulting definition is itself of the ordinary definition kind. -/
theorem definition_kind (look : CellId → Option Value) (name : String) (fields : Fields Any) :
    (definition look name fields).field? Kinds.isa = some (.cell Kinds.def_) := by
  unfold definition Builtin.kind Value.ofKind
  change ((_ : Fields Any).set Kinds.fields trivial _).get? Kinds.isa = some _
  rw [Ordered.get?_set_other _ _ _ _ _ (by decide : Kinds.isa ≠ Kinds.fields)]
  rw [Ordered.get?_set_other _ _ _ _ _ (by decide : Kinds.isa ≠ Kinds.name)]
  rfl

/-- The first part mentioned by a static layout comes first when
authoring a new record. Undeclared parts do not fabricate new fields;
unmentioned declared fields remain available. -/
def preferParts (declared layout : List CellId) : List CellId :=
  let first := layout.eraseDups.filter (declared.contains ·)
  first ++ declared.filter (!first.contains ·)

/-- Choosing an entry order introduces no undeclared field and forgets
none of the declared fields. This is not a change to the stored schema. -/
theorem preferParts_mem (declared layout : List CellId) (field : CellId) :
    field ∈ preferParts declared layout ↔ field ∈ declared := by
  simp [preferParts, List.mem_filter, List.mem_eraseDups]
  by_cases h : field ∈ declared <;> by_cases hl : field ∈ layout <;> simp_all

end Progred.KindAuthoring
