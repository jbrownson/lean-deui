import Progred.ViewLaws

/-! An editable child can move between alternatives. Its occurrence must
survive the width choice even when the alternatives order fields differently. -/

namespace Progred.ProjectionFields
open Deui Deui.Boxes ViewLaws

/-- The stop is present both in the preferred layout and at every width.
An outer choice can ask for the preferred layout of its entire subtree. -/
def Visible (o : Occ) (b : Box Mark) : Prop :=
  o ∈ boxStops b ∧ ∀ room ribbon, o ∈ boxStops (b.choose room ribbon)

variable {o : Occ} {l : Look} {kids : Array (Box Mark)} {f g : Form}

private theorem along {b : Box Mark} (h : Visible o b) (bs : List (Box Mark)) (mem : b ∈ bs) :
    o ∈ (Box.marksEach bs).filterMap Mark.stop? ∧
    ∀ ribbon spare, o ∈ (Box.marksEach (Box.chooseAlong ribbon spare bs).1).filterMap Mark.stop? := by
  induction bs with
  | nil => contradiction
  | cons a bs ih =>
    simp only [Box.marksEach, Box.chooseAlong, List.filterMap_append, List.mem_append]
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨.inl h.1, fun _ _ => .inl (h.2 _ _)⟩
    · exact ⟨.inr (ih rest).1, fun _ _ => .inr ((ih rest).2 _ _)⟩

private theorem each {b : Box Mark} (h : Visible o b) (bs : List (Box Mark)) (mem : b ∈ bs)
    (room ribbon : Pixels) :
    o ∈ (Box.marksEach (Box.chooseEach room ribbon bs)).filterMap Mark.stop? := by
  induction bs with
  | nil => contradiction
  | cons a bs ih =>
    simp only [Box.marksEach, Box.chooseEach, List.filterMap_append, List.mem_append]
    rcases List.mem_cons.mp mem with rfl | rest
    · exact .inl (h.2 _ _)
    · exact .inr (ih rest)

private theorem boxes (fs : List Form) (mem : f ∈ fs) : f.box l kids ∈ Form.boxes l kids fs := by
  induction fs with
  | nil => contradiction
  | cons a fs ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih rest)

private theorem row (h : Visible o (f.box l kids)) {fs : List Form} (mem : f ∈ fs) :
    Visible o ((Form.row fs).box l kids) := by
  have a := along h _ (boxes fs mem)
  exact ⟨a.1, fun _ _ => a.2 _ _⟩

private theorem col (h : Visible o (f.box l kids)) {fs : List Form} (gap : Nat) (mem : f ∈ fs) :
    Visible o ((Form.col fs gap).box l kids) := by
  have m := boxes (l := l) (kids := kids) fs mem
  simp only [Form.box, List.drop_zero]
  cases eq : Form.boxes l kids fs with
  | nil => simp [eq] at m
  | cons a bs =>
    rw [eq] at m
    simp only [Visible, boxStops, Box.choose, Box.marks, List.take_zero, Box.chooseEach, Box.marksEach,
      List.nil_append, List.filterMap_append, List.mem_append]
    rcases List.mem_cons.mp m with rfl | rest
    · exact ⟨.inl h.1, fun _ _ => .inl (h.2 _ _)⟩
    · exact ⟨.inr (along h _ rest).1, fun _ _ => .inr (each h _ rest _ _)⟩

private theorem alt (a : Visible o (f.box l kids)) (b : Visible o (g.box l kids)) :
    Visible o ((Form.alt f g).box l kids) := by
  refine ⟨a.1, fun room ribbon => ?_⟩
  simp only [Form.box, Box.choose, Box.fitting]
  by_cases fits : (f.box l kids).natural.width ≤ min room ribbon
  · simp only [fits, ↓reduceIte, boxStops_first]; exact a.1
  · simp only [fits, ↓reduceIte]
    by_cases retry : (f.box l kids).natural.width ≤ ((g.box l kids).choose room ribbon).natural.width
    · simp only [retry, ↓reduceIte, boxStops_first]; exact a.1
    · simp only [retry, ↓reduceIte]; exact b.2 _ _


private theorem hug (h : Visible o (f.box l kids) ∨ Visible o (g.box l kids)) :
    Visible o ((Boxed.hug f g).box l kids) := by
  rcases h with h | h
  · exact alt (row h (by simp)) (col h _ (by simp))
  · have ind : Visible o ((Form.indent g).box l kids) := ⟨h.1, fun _ _ => h.2 _ _⟩
    exact alt (row h (by simp)) (col ind _ (by simp))

private theorem separated {fs : List Form} (h : f ∈ fs) (sep : Form) : f ∈ Form.sep sep fs := by
  induction fs with
  | nil => contradiction
  | cons a fs ih =>
    cases fs with
    | nil => exact h
    | cons b fs =>
      rcases List.mem_cons.mp h with rfl | rest
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih rest))

private theorem braced {fs : List Boxed.Field} {field : Boxed.Field} (tail : List Form)
    (mem : field ∈ fs) (h : Visible o (field.value.box l kids)) :
    Visible o ((Boxed.braced fs tail).box l kids) := by
  have flat : Visible o (field.flat.box l kids) := row h (by simp)
  have stacked : Visible o (field.stacked.box l kids) := hug (.inr h)
  unfold Boxed.braced
  suffices mid : ∀ b : Form, Visible o (b.box l kids) → Visible o ((Form.around .brace b).box l kids) by
    apply mid
    apply alt
    · exact row flat (List.mem_append_left _ (separated (List.mem_map_of_mem mem) _))
    · have has := List.mem_reverse.mpr (List.mem_map_of_mem (f := Boxed.Field.stacked) mem)
      split <;> rename_i eq <;> rw [eq] at has
      · rcases List.mem_cons.mp has with eq | earlier
        · rw [← eq]
          exact col (row stacked (List.mem_cons_self ..)) _ (List.mem_append_right _ (List.mem_cons_self ..))
        · exact col stacked _ (List.mem_append_left _ (List.mem_reverse.mpr earlier))
      · contradiction
  intro b hb
  have a := along hb [l.side .brace false, b.box l kids, l.side .brace true] (by simp)
  exact ⟨a.1, fun _ _ => a.2 _ _⟩

private theorem panes (h : Visible o (f.box l kids) ∨ Visible o (g.box l kids)) :
    Visible o ((Form.panes f g).box l kids) := by
  simp only [Form.box]
  split <;>
    simp only [Visible, boxStops, Box.choose, Box.chooseEach, Box.chooseAlong, Box.marks,
      Box.marksEach, List.filterMap_append, List.append_nil, List.nil_append, List.mem_append,
      List.filterMap_cons, Mark.stop?] <;>
    rcases h with h | h
  all_goals first
    | exact ⟨.inl h.1, fun _ _ => .inl (h.2 _ _)⟩
    | exact ⟨.inr h.1, fun _ _ => .inr (h.2 _ _)⟩

private theorem choices (fs : List Form) (nonempty : fs ≠ [])
    (all : ∀ f ∈ fs, Visible o (f.box l kids)) :
    Visible o ((Boxed.alternatives fs).box l kids) := by
  induction fs with
  | nil => contradiction
  | cons f fs ih =>
    have head := all f (by simp)
    cases fs with
    | nil => exact head
    | cons g fs =>
      rw [Boxed.alternatives]
      exact alt head (ih (by simp) (fun f hf => all _ (List.mem_cons_of_mem _ hf)))

variable {look : CellId → Option Value} {w : Derived.View} {p : Path}
  {fields : List (CellId × Value)} {key : CellId} {v : Value}

private theorem attached {fs : List Boxed.Field} (h : Visible o (f.box l kids) ∨ ∃ x ∈ fs, Visible o (x.value.box l kids)) :
    Visible o ((if (fs : List Boxed.Field).isEmpty then f else Boxed.hug f (Boxed.braced fs)).box l kids) := by
  split
  · rename_i empty
    simpa [List.isEmpty_iff.mp empty] using h
  · apply hug
    exact h.imp_right fun ⟨_, mem, shows⟩ => braced _ mem shows

private theorem branch (keys present : List CellId) (stored : (key, v) ∈ fields)
    (explicit : key ≠ Kinds.isa) (required : key ∈ keys)
    (slot : Visible o ((Boxed.at_ w p fields key).box l kids))
    (body : key ∈ present → Visible o (f.box l kids)) :
    Visible o ((Boxed.completeBranch look w p fields keys present f).box l kids) := by
  unfold Boxed.completeBranch
  apply attached
  by_cases inBody : key ∈ present
  · exact .inl (body inBody)
  · right
    refine ⟨Boxed.field look w p fields key, List.mem_append_left _ ?_, slot⟩
    exact List.mem_map.mpr ⟨(key, v), List.mem_filter.mpr
      ⟨(Derived.ordered_perm look fields).mem_iff.mpr stored, by simp [explicit, required, inBody]⟩, rfl⟩

private theorem layout (stored : (key, v) ∈ fields) (explicit : key ≠ Kinds.isa)
    (slot : Visible o ((Boxed.at_ w p fields key).box l kids)) (node : Node) :
    key ∈ Boxed.layoutFields node → Visible o ((Boxed.layout look w p fields node).box l kids) := by
  induction node using Node.rec (motive_2 := fun ns =>
      ∀ n ∈ ns, key ∈ Boxed.layoutFields n → Visible o ((Boxed.layout look w p fields n).box l kids)) with
  | nil => contradiction
  | cons n ns h hs a mem hk =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact h hk
    · exact hs a rest hk
  | words | heading | faint | mono | linkedMono | rule | drawing => simp [Boxed.layoutFields, Node.fieldKeys]
  | part k =>
    intro used
    have : key = k := by simpa [Boxed.layoutFields, Node.fieldKeys] using used
    subst k; rw [Boxed.layout]; exact slot
  | row ns ih | column ns ih =>
    rw [Boxed.layoutFields, Node.fieldKeys]
    intro used
    obtain ⟨n, mem, part⟩ := List.mem_flatMap.mp used
    rw [Boxed.layout]
    first
      | exact row (ih n mem part) (List.mem_map_of_mem mem)
      | exact col (ih n mem part) _ (List.mem_map_of_mem mem)
  | indent child ih | center child ih | pad _ child ih =>
    rw [Boxed.layoutFields, Node.fieldKeys, Boxed.layout]
    intro used
    exact ⟨(ih used).1, fun _ _ => (ih used).2 _ _⟩
  | border child ih =>
    rw [Boxed.layoutFields, Node.fieldKeys]
    intro used
    have h := ih used
    simp only [Boxed.layout, Form.box, Visible, boxStops, Box.choose, Box.chooseEach,
      Box.marks, Box.marksEach, List.append_nil]
    exact ⟨h.1, fun _ _ => h.2 _ _⟩
  | disclose title child ih =>
    rw [Boxed.layoutFields, Node.fieldKeys, Boxed.layout]
    intro used
    have nonempty : child.fieldKeys.isEmpty = false :=
      List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem used)
    simp only [nonempty, Bool.false_eq_true, ite_false]
    exact col (ih used) _ (by simp)
  | panes left right a b =>
    rw [Boxed.layoutFields, Node.fieldKeys, Boxed.layout]
    intro used
    exact panes ((List.mem_append.mp used).imp a b)
  | either ns ih =>
    rw [Boxed.layoutFields, Node.fieldKeys, Boxed.layout]
    intro used
    apply choices
    · intro h; have := List.map_eq_nil_iff.mp h; subst ns; simp at used
    · intro f hf
      obtain ⟨n, mem, rfl⟩ := List.mem_map.mp hf
      exact branch _ _ stored explicit used slot (ih n mem)

/-- Whatever stop a stored field supplies at all widths survives the
custom projection, including every nested alternative and the fields
following it. No ordering agreement between alternatives is assumed. -/
theorem projected (look : CellId → Option Value) (w : Derived.View) (p : Path)
    (fields : List (CellId × Value)) (node : Node) (key : CellId) (v : Value)
    (stored : (key, v) ∈ fields) (explicit : key ≠ Kinds.isa) (l : Look) (kids : Array (Box Mark)) :
    ∃ i, Derived.slotOf fields key = some i ∧
      ∀ child o, kids[i]? = some child → Visible o child →
        Visible o ((Boxed.withFields look w p fields (Boxed.layoutFields node)
          (Boxed.layout look w p fields node)).box l kids) := by
  cases slot : Derived.slotOf fields key with
  | none => exact absurd (List.findIdx?_eq_none_iff.mp slot _ stored) (by simp)
  | some i =>
    refine ⟨i, rfl, ?_⟩
    intro child o h visible
    have atSlot : Visible o ((Boxed.at_ w p fields key).box l kids) := by
      simpa only [Boxed.at_, slot, Form.box, h, Option.getD_some] using visible
    unfold Boxed.withFields
    apply attached
    by_cases named : key ∈ Boxed.layoutFields node
    · exact .inl (layout stored explicit atSlot node named)
    · right
      refine ⟨Boxed.field look w p fields key, List.mem_append_left _ (List.mem_append_left _ ?_), atSlot⟩
      exact List.mem_map.mpr ⟨(key, v), List.mem_filter.mpr
        ⟨(Derived.ordered_perm look fields).mem_iff.mpr stored, by simp [explicit, named]⟩, rfl⟩

/-- A notebook's final part exposes every child beside the entry control,
including when its braces or the fields inside have to stack. -/
theorem notebook (look : CellId → Option Value) (w : Derived.View) (label : Derived.Label)
    (fields : Record) (endPart : label.hint = .end_) (record : label.value = .record fields)
    (key : CellId) (v : Value) (stored : (key, v) ∈ fields.toList) (extra : key ≠ Kinds.entries)
    (l : Look) (kids : Array (Box Mark)) :
    ∃ i, Derived.slotOf fields.toList key = some i ∧
      ∀ child o, kids[i]? = some child → Visible o child →
        Visible o ((Boxed.shape look w label).box l kids) := by
  cases slot : Derived.slotOf fields.toList key with
  | none => exact absurd (List.findIdx?_eq_none_iff.mp slot _ stored) (by simp)
  | some i =>
    refine ⟨i, rfl, ?_⟩
    intro child o h visible
    have atSlot : Visible o ((Boxed.field look w label.path fields.toList key).value.box l kids) := by
      simpa only [Boxed.field, Boxed.fieldWithTone, Boxed.at_, slot, Form.box, h, Option.getD_some] using visible
    have present : ((Derived.ordered look fields.toList).filter (·.1 != Kinds.entries)).isEmpty = false :=
      List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem (List.mem_filter.mpr
        ⟨(Derived.ordered_perm look _).mem_iff.mpr stored, by simp [extra]⟩))
    simp only [Boxed.shape, endPart, record, present, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    apply col _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    apply braced _ _ atSlot
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨(key, v), List.mem_filter.mpr
      ⟨(Derived.ordered_perm look _).mem_iff.mpr stored, by simp [extra]⟩, rfl⟩

end Progred.ProjectionFields
