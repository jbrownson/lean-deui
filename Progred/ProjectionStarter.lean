import Progred.Display

/-! A starter is just an ordinary static projection expression. No new
schema, rendering mode, generated evaluator, or cell identity. Only the
caller may choose to install it into a definition without a projection. -/
namespace Progred.ProjectionStarter

open Builtin.Layout

/-- A starter is appropriate only for a real declared record kind, not
for a malformed or existing projection. Do not invent or silently omit
fields in a partial or duplicate declaration. -/
def declared? (definition : Value) : Option (List CellId) := do
  guard (definition.kind? == some Kinds.def_ && (definition.field? Kinds.projection).isNone)
  let some (.list items) := definition.field? Kinds.fields | none
  let fields ← items.toList.mapM fun (_, v) => match v with
    | .cell c => some c
    | _ => none
  guard (!fields.isEmpty && !fields.contains Kinds.isa && fields.eraseDups == fields)
  return fields

/-- Even an invalid authored projection is existing work, never a
license to replace it with a starter. -/
theorem declared_existing_refused (definition existing : Value)
    (h : definition.field? Kinds.projection = some existing) :
    declared? definition = none := by
  simp [declared?, h, guard]

private def call (f : CellId) (args : List (CellId × Value)) : Value :=
  Value.ofKind Kinds.call ((Kinds.function, .cell f) :: args)

/-- A live part always uses the actual cell identity; its neighboring
caption is an editable presentation choice and never resolves a field
by spelling. -/
def slot (field : CellId) : Value := call part [(partField, .cell field)]

def caption (name : String) : Value :=
  call faint [(faintContent, .text (name.replace "\n" " " |>.replace "\r" " " |>.append ": "))]

/-- One labeled row per declared field. The value remains a live part
even for nested lists, references, records and missing values. -/
def fieldRow (name : String) (field : CellId) : Value :=
  call row [(rowChildren, Value.listOf [caption name, slot field])]

/-- A quiet column of labels and actual fields. Do not repeat the kind
name above its values; this is a starter to be reshaped as graph data. -/
def layout (shown : CellId → String) (fields : List CellId) : Value :=
  call column [(columnChildren, Value.listOf (fields.map fun c => fieldRow (shown c) c))]

/-- The exact part reference is independent of the caption, and does
not invent a field based on an equal name. -/
theorem slot_field (field : CellId) : (slot field).field? partField = some (.cell field) := by
  unfold slot call Value.ofKind
  change (Value.record ((_ : Fields Any).set partField trivial _)).field? partField = some _
  exact Ordered.get?_set_same _ _ _ _

theorem row_children (name : String) (field : CellId) :
    (fieldRow name field).field? rowChildren = some (Value.listOf [caption name, slot field]) := by
  unfold fieldRow call Value.ofKind
  change (Value.record ((_ : Fields Any).set rowChildren trivial _)).field? rowChildren = some _
  exact Ordered.get?_set_same _ _ _ _

/-- The actual stored row sequence follows the original declared order,
including the precise field references. -/
theorem layout_rows (shown : CellId → String) (fields : List CellId) :
    (layout shown fields).field? columnChildren =
      some (Value.listOf (fields.map fun c => fieldRow (shown c) c)) := by
  unfold layout call Value.ofKind
  change (Value.record ((_ : Fields Any).set columnChildren trivial _)).field? columnChildren = some _
  exact Ordered.get?_set_same _ _ _ _

/-- A declaration is decoded without replacing cells by spelling or dropping positions' values. -/
theorem ids_exact (items : List (Position × Value)) (fields : List CellId)
    (h : (items.mapM (fun (_, v) => match v with | .cell c => some c | _ => none)) = some fields) :
    items.map Prod.snd = fields.map Value.cell := by
  induction items generalizing fields with
  | nil =>
    simp at h
    subst fields
    rfl
  | cons head tail ih =>
    obtain ⟨p,v⟩ := head
    cases v <;> simp [List.mapM_cons] at h
    case cell c =>
      obtain ⟨tailFields, ht, hfields⟩ := Option.bind_eq_some_iff.mp h
      cases hfields
      simp [ih _ ht]

/-- A successful starter declaration contains exactly the stored field-cell values in their order. -/
theorem declared_values (definition : Value) (fields : List CellId)
    (h : declared? definition = some fields) :
    ∃ items : Elements, definition.field? Kinds.fields = some (.list items) ∧
      items.toList.map Prod.snd = fields.map Value.cell := by
  unfold declared? at h
  simp only [bind, Option.bind, guard] at h
  split at h
  · cases h
  · split at h
    · rename_i items hitems
      split at h
      · cases h
      · rename_i found hm
        dsimp only at h
        split at h
        · cases h
        · cases h
          exact ⟨items, hitems, ids_exact _ _ hm⟩
    · cases h

/-- Installing a projection field leaves every other field exactly as it was. -/
theorem installed_other (definition after projection : Value) (key : CellId)
    (h : definition.setStep (.key Kinds.projection) projection = some after)
    (other : key ≠ Kinds.projection) :
    after.field? key = definition.field? key := by
  change after.step? (.key key) = definition.step? (.key key)
  exact Value.step_setStep_other definition (.key Kinds.projection) projection after h (.key key)
    (fun e => by cases e; exact other rfl)

end Progred.ProjectionStarter
