import Progred.Window

/-!
# View, Menu, Preset, Multi-line, Offer & Form Proof Machinery

Holds the proof bodies for Progred's menu, preset, split-pane, form width
consistency (`choose_stopMarks_eq`), multi-line text, custom offers, and
external library laws. Public, human-readable product laws are re-exported
in `Progred/Spec.lean`.
-/

namespace Progred.ViewLaws

open Deui Deui.Boxes Progred

/-! ## 1. Clipboard round-trip -/

theorem clipping_roundTrip (m : Model) (text : String) (h : Model.clipping m = some text) :
    ∃ sel v, m.selection = some sel ∧ m.at? sel.path = some v ∧
      GidText.load [] text =
        .ok { root := some v, cells := Model.reach m.doc (GidText.mentions v) } := by
  unfold Model.clipping at h
  cases hs : m.selection with
  | none => simp [hs] at h
  | some sel =>
    rw [hs] at h
    simp only [Option.bind_some] at h
    cases ha : m.at? sel.path with
    | none => simp [ha] at h
    | some v =>
      rw [ha] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨sel, v, rfl, ha, GidText.load_write _ m.library []⟩

/-! ## 2. Menu & Command consistency -/

theorem all_covers_commands (c : Command) : c ∈ Menu.all.flatMap Menu.commands := by
  cases c <;> (try cases ‹Example›) <;> decide

theorem keyed_shortcut (c : Command) :
    Menu.keyed? c.shortcut.1.toNat.toUInt32 c.shortcut.2 = some c := by
  cases c <;> (try cases ‹Example›) <;> decide

theorem key_command_perform (r : Model.Reading) (m : Model) (c : Command) :
    Model.key r m c.shortcut.1.toNat.toUInt32
        (App.Mods.control ||| (if c.shortcut.2 then App.Mods.shift else 0)) =
      Model.perform r m c := by
  unfold Model.key Model.shortcut?
  have hshift : Deui.App.Mods.has (App.Mods.control ||| (if c.shortcut.2 then App.Mods.shift else 0))
      App.Mods.shift = c.shortcut.2 := by cases c <;> (try cases ‹Example›) <;> decide
  have hcmd : (Deui.App.Mods.has (App.Mods.control ||| (if c.shortcut.2 then App.Mods.shift else 0))
      App.Mods.control || Deui.App.Mods.has (App.Mods.control ||| (if c.shortcut.2 then App.Mods.shift else 0))
      App.Mods.super) = true := by cases c <;> (try cases ‹Example›) <;> decide
  simp only [hshift, hcmd, ite_true, keyed_shortcut]

theorem menuTaken_disabled (r : Model.Reading) (m : Model) (menu entry : Nat) (c : Command)
    (hat : (m.menuAt? menu).bind (fun x => x.commands[entry]?) = some c) (hdis : m.can c = false) :
    Model.menuTaken r m menu entry = m := by
  simp [Model.menuTaken, Model.menuCommand, hat, hdis]

private theorem restDrawn_keeps (r : Model.Reading) (m : Model) (path : Path) :
    (Model.restDrawn r m path).doc = m.doc ∧
    (Model.restDrawn r m path).preset = m.preset ∧
    (Model.restDrawn r m path).split = m.split := by
  induction h : path.length using Nat.strongRecOn generalizing path with
  | _ n ih =>
    unfold Model.restDrawn
    dsimp only
    split
    · exact ⟨rfl, rfl, rfl⟩
    split
    · exact ⟨rfl, rfl, rfl⟩
    · rename_i more
      cases path with
      | nil => simp at more
      | cons step rest => exact ih _ (by subst h; simp) _ rfl

private theorem dropRawLine_keeps (m : Model) :
    (Model.dropRawLine m).doc = m.doc ∧
    (Model.dropRawLine m).preset = m.preset ∧
    (Model.dropRawLine m).split = m.split := by
  unfold Model.dropRawLine
  split
  · split <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

private theorem restIfHidden_keeps (r : Model.Reading) (m : Model) :
    (Model.restIfHidden r m).doc = m.doc ∧
    (Model.restIfHidden r m).preset = m.preset ∧
    (Model.restIfHidden r m).split = m.split := by
  unfold Model.restIfHidden
  dsimp only
  have h1 := dropRawLine_keeps m
  cases hs : (Model.dropRawLine m).selection with
  | none => exact h1
  | some sel =>
    by_cases hd : r.drawn (Model.dropRawLine m) = true
    · simp only [hd, ite_true]; exact h1
    · simp only [hd]
      have hk := restDrawn_keeps r (Model.dropRawLine m) sel.path
      exact ⟨hk.1.trans h1.1, hk.2.1.trans h1.2.1, hk.2.2.trans h1.2.2⟩

private theorem hidden_exceptFor (kinds : List CellId) :
    (Preset.exceptFor kinds).hiddenKinds = kinds := by
  cases kinds <;> rfl

private theorem toggle_hidden (p : Preset) (k j : CellId) :
    (p.toggle k).hiddenKinds.contains j =
      if j == k then !(p.hiddenKinds.contains j) else p.hiddenKinds.contains j := by
  simp only [Preset.toggle]
  generalize p.hiddenKinds = kinds
  apply Bool.eq_iff_iff.mpr
  by_cases h : k ∈ kinds
  · by_cases he : j = k <;> simp [h, he, hidden_exceptFor]
  · by_cases he : j = k <;> simp [h, he, Preset.hiddenKinds]

/-- Toggling the selected kind changes just that kind's projection in
this pane. The document and the other pane's preset stay put. -/
theorem toggleProjection_perform (r : Model.Reading) (m : Model) (k : CellId)
    (selected : m.projectionKind? = some k) :
    let next := m.perform r .toggleProjection
    next.doc = m.doc ∧ next.split = m.split ∧ next.preset.projected = true ∧
      ∀ j, next.preset.hiddenKinds.contains j =
        if j == k then !(m.preset.hiddenKinds.contains j) else m.preset.hiddenKinds.contains j := by
  simp only [Model.perform, selected]
  have h := restIfHidden_keeps r (m.change (.preset (m.preset.toggle k)))
  rw [h.2.1]
  refine ⟨h.1, h.2.2, ?_, toggle_hidden m.preset k⟩
  change (m.preset.toggle k).projected = true
  simp only [Preset.toggle]
  split
  · cases m.preset.hiddenKinds.filter (· != k) <;> rfl
  · rfl

/-- Select Parent rests on the enclosing value when it is drawn,
leaving the document untouched and ending any text selection. -/
theorem select_parent (r : Model.Reading) (m : Model) (path : Path)
    (parent : m.parentPath? = some path) (shown : r.drawn (m.rest path) = true) :
    m.perform r .selectParent = m.rest path := by
  simp only [Model.perform, parent]
  rw [Model.restDrawn, ite_eq_left shown]
  rfl

theorem preset_perform (r : Model.Reading) (m : Model) :
    let mAll := Model.perform r m .presetAll
    let mPlain := Model.perform r m .presetPlain
    let mRaw := Model.perform r m .presetRaw
    (mAll.preset = .all ∧ mAll.doc = m.doc) ∧
    (mPlain.preset = .plain ∧ mPlain.doc = m.doc) ∧
    (mRaw.preset = .raw ∧ mRaw.doc = m.doc) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := restIfHidden_keeps r (m.change (.preset .all)); exact ⟨h.2.1, h.1⟩
  · have h := restIfHidden_keeps r (m.change (.preset .plain)); exact ⟨h.2.1, h.1⟩
  · have h := restIfHidden_keeps r (m.change (.preset .raw)); exact ⟨h.2.1, h.1⟩

theorem splitPane_perform (r : Model.Reading) (m : Model) :
    let m' := Model.perform r m .splitPane
    m'.split.isSome = !m.split.isSome ∧ m'.doc = m.doc ∧ m'.selection = m.selection ∧ m'.preset = m.preset := by
  unfold Model.perform
  cases m.split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem switchPane_perform (r : Model.Reading) (m : Model) :
    match m.split with
    | some (other, right) =>
      let m' := Model.perform r m .switchPane
      m'.preset = other ∧ m'.split = some (m.preset, !right) ∧ m'.doc = m.doc
    | none => Model.perform r m .switchPane = m := by
  cases h : m.split with
  | none => simp [Model.perform, h]
  | some p =>
    obtain ⟨other, right⟩ := p
    dsimp only [Model.perform]
    rw [h]
    have hk := restIfHidden_keeps r (m.switched other right)
    exact ⟨hk.2.1, hk.2.2, hk.1⟩

theorem split_other_eq (w : Boxed.Window) (k : Boxed.Kept (Boxed.paneSetting w.d w.width true) (Editor.otherModel w.m))
    (_h : w.other = some k) :
    k.pieces = Boxed.pieces (Boxed.paneSetting w.d w.width true) w.m.doc (Editor.otherModel w.m).seen w.m.selection := by
  rw [Boxed.Kept.pieces_eq]
  unfold Editor.otherModel
  cases w.m.split <;> rfl

/-! ## 3. View Preset contract -/

theorem drawn_raw (look : CellId → Option Value) (w : Derived.View) (l : Derived.Label)
    (held : Record) (hval : l.value = .record held) (hraw : w.preset = .raw) :
    Boxed.drawn look w l = Boxed.record look w l.path held.toList := by
  unfold Boxed.drawn
  rw [hval]
  simp only [hraw, beq_self_eq_true, ite_true]

theorem raw_cell_id (look : CellId → Option Value) (w : Derived.View) (l : Derived.Label)
    (c : CellId) (v : Value) (hval : l.value = .cell c) (hclosed : l.opened = false)
    (hdef : look c = some v) (hraw : w.preset = .raw) :
    Boxed.drawn look w l = Boxed.dim c.short := by
  simp only [Boxed.drawn, Boxed.cell, hval, hclosed, hdef, hraw]
  rfl

theorem drawn_plain (look : CellId → Option Value) (w : Derived.View) (l : Derived.Label)
    (held : Record) (k : CellId) (hval : l.value = .record held) (hplain : w.preset = .plain)
    (hkind : l.value.kind? = some k)
    (hnonlit : !(((l.value.text?.isSome || l.value.u64?.isSome || l.value.f64?.isSome) &&
        held.toList.length == 2) ||
        l.value.literal? Kinds.bool == some [1] ||
        l.value.literal? Kinds.bool == some [0])) :
    Boxed.drawn look w l = Boxed.kinded look w l.path k held.toList := by
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hnonlit
  obtain ⟨⟨h1, h2⟩, h3⟩ := hnonlit
  have h1' : (((Value.record held).text?.isSome || (Value.record held).u64?.isSome ||
      (Value.record held).f64?.isSome) && held.toList.length == 2) = false := by
    rw [← hval]; exact h1
  have h2' : ((Value.record held).literal? Kinds.bool == some [1]) = false := by rw [← hval]; exact h2
  have h3' : ((Value.record held).literal? Kinds.bool == some [0]) = false := by rw [← hval]; exact h3
  have hk' : (Value.record held).kind? = some k := by rw [← hval]; exact hkind
  have hpr : (Preset.plain == Preset.raw) = false := rfl
  simp [Boxed.drawn, Boxed.registeredRecord, hval, hplain, hpr, h1', h2', h3', hk', Preset.projected]

/-! ## 4. Form width consistency (inline vs. stacked alternatives) -/

mutual
/-- The stop occurrences and child slots exposed by a `Form`, in reading order. -/
def stopItems : Form → List (Occ ⊕ Nat)
  | .text .. | .linkedText .. | .wrapped .. | .subscript .. | .caption .. | .disclosure .. | .line .. | .frame | .point | .space _ | .rule | .drawing .. => []
  | .strip _ (some o) => [.inl o]
  | .strip _ none => []
  | .row parts | .col parts _ _ | .flow _ _ parts => stopItemsAll parts
  | .indent f | .center f | .pad _ f | .border f | .around _ f => stopItems f
  | .panes left right => stopItems left ++ stopItems right
  | .alt flat _ => stopItems flat
  | .marked o f => if f.stopsAt o then .inl o :: stopItems f else stopItems f
  | .slot i => [.inr i]

def stopItemsAll : List Form → List (Occ ⊕ Nat)
  | [] => []
  | f :: fs => stopItems f ++ stopItemsAll fs
end

theorem stopItemsAll_append (a b : List Form) : stopItemsAll (a ++ b) = stopItemsAll a ++ stopItemsAll b := by
  induction a with
  | nil => rfl
  | cons f fs ih => simp [stopItemsAll, ih, List.append_assoc]

theorem elements_alt_stops (e : Boxed.Elements) :
    stopItems e.flat = stopItems e.stacked := by
  obtain ⟨items, last⟩ := e
  cases items with
  | nil => simp [Boxed.Elements.flat, Boxed.Elements.stacked, stopItems]
  | cons head rest =>
    obtain ⟨before, item⟩ := head
    have go : ∀ rs : List (Option Occ × Form),
        stopItemsAll (rs.flatMap fun (b, it) =>
          [match b with | some o => .marked o (Boxed.dim ", ") | none => Boxed.dim ", ", it]) =
        stopItemsAll (rs.flatMap fun (b, it) => [.strip 4 b, it]) := by
      intro rs
      induction rs with
      | nil => rfl
      | cons r rs ih =>
        obtain ⟨b, it⟩ := r
        cases b with
        | none =>
          change stopItems it ++ stopItemsAll (rs.flatMap fun (b, it) =>
            [match b with | some o => .marked o (Boxed.dim ", ") | none => Boxed.dim ", ", it]) =
            stopItems it ++ stopItemsAll (rs.flatMap fun (b, it) => [.strip 4 b, it])
          rw [ih]
        | some o =>
          change Sum.inl o :: (stopItems it ++ stopItemsAll (rs.flatMap fun (b, it) =>
            [match b with | some o => .marked o (Boxed.dim ", ") | none => Boxed.dim ", ", it])) =
            Sum.inl o :: (stopItems it ++ stopItemsAll (rs.flatMap fun (b, it) => [.strip 4 b, it]))
          rw [ih]
    cases before <;> cases last <;>
      simp only [Boxed.Elements.flat, Boxed.Elements.stacked, Boxed.Elements.place,
        Option.map_some, Option.map_none, Option.toList_some, Option.toList_none,
        List.cons_append, List.nil_append, List.append_nil, stopItems, stopItemsAll,
        stopItemsAll_append, Form.stopsAt, Form.own, Bool.true_or, ite_true] <;>
      first
        | exact congrArg (stopItems item ++ ·) (go rest)
        | exact congrArg (fun xs => stopItems item ++ (xs ++ _)) (go rest)
        | exact congrArg (fun xs => _ :: (stopItems item ++ xs)) (go rest)
        | exact congrArg (fun xs => _ :: (stopItems item ++ (xs ++ _))) (go rest)

/-- The form actually offers an inline and a stacked version, and they
expose the same occurrences and child slots in order. This concerns the
outer choice alone. A document-supplied layout inside may make its own choices. -/
def sameStops : Form → Prop
  | .alt a b | .around _ (.alt a b) => stopItems a = stopItems b
  | _ => False

theorem hug_alt_stops (head body : Form) : sameStops (Boxed.hug head body) := by
  simp [Boxed.hug, sameStops, stopItems, stopItemsAll]

theorem evaluation_alt_stops (look : CellId → Option Value) (w : Derived.View) (path : Path) (fields : List (CellId × Value))
    (outcome : Option Outcome) : sameStops (Boxed.evaluation look w path fields outcome) := by
  simp [Boxed.evaluation, Boxed.evaluationWithFields, sameStops, stopItems, stopItemsAll, Boxed.dim]

theorem lambda_alt_stops (w : Derived.View) (path : Path) (fields : List (CellId × Value)) :
    sameStops (Boxed.lambda w path fields) := by
  simp [Boxed.lambda, sameStops, stopItems, stopItemsAll, stopItemsAll_append, Boxed.dim, Boxed.t, Boxed.op]

theorem let_alt_stops (w : Derived.View) (path : Path) (fields : List (CellId × Value)) :
    sameStops (Boxed.let_ w path fields) := by
  simp [Boxed.let_, sameStops, stopItems, stopItemsAll, Boxed.t, Boxed.op]

/-- A group may use either text parentheses or a grown delimiter, but
its operand's selection stops are identical. -/
theorem codeGroup_alt_stops (f : Form) : sameStops (Boxed.codeGroup f) := by
  simp [Boxed.codeGroup, sameStops, stopItems, stopItemsAll, Boxed.dim]

/-- Flowing a call does not add or lose argument stops. -/
theorem codeApply_alt_stops (head : Form) (args : List Form) (h : args ≠ []) :
    sameStops (Boxed.codeApply head args) := by
  have same : ∀ xs : List Form, stopItemsAll (xs.flatMap fun a => [Boxed.t " ", a]) = stopItemsAll xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a as ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, stopItemsAll]
      change stopItems (Boxed.t " ") ++ (stopItems a ++ _) = _
      rw [ih]
      rfl
  simp [Boxed.codeApply, h, sameStops, stopItems, stopItemsAll, same]

theorem field_alt_stops (f : Boxed.Field) :
    stopItems f.flat = stopItems f.stacked := by
  simp [Boxed.Field.flat, Boxed.Field.stacked, Boxed.hug, Boxed.dim, stopItems, stopItemsAll]

private theorem sep_stops (fs : List Form) : stopItemsAll (Form.sep (Boxed.dim ", ") fs) = stopItemsAll fs := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    cases rest with
    | nil => rfl
    | cons g gs =>
      simp only [Form.sep, stopItemsAll, stopItems, Boxed.dim, List.nil_append]
      exact congrArg (stopItems f ++ ·) ih

theorem braced_alt_stops (shown : List Boxed.Field) (end_ : List Form) :
    sameStops (Boxed.braced shown end_) := by
  unfold Boxed.braced
  have map_stops : ∀ fs : List Boxed.Field,
      stopItemsAll (fs.map Boxed.Field.flat) = stopItemsAll (fs.map Boxed.Field.stacked) := by
    intro fs
    induction fs with
    | nil => rfl
    | cons f fs ih => simp [stopItemsAll, field_alt_stops f, ih]
  simp only [sameStops, stopItems, stopItemsAll_append, sep_stops, map_stops]
  cases hr : (shown.map Boxed.Field.stacked).reverse with
  | nil =>
    have hnil : shown.map Boxed.Field.stacked = [] := List.reverse_eq_nil_iff.mp hr
    simp [hnil, stopItemsAll]
  | cons last before =>
    have hsplit : shown.map Boxed.Field.stacked = before.reverse ++ [last] := by
      have := congrArg List.reverse hr
      simpa using this
    rw [hsplit]
    simp [stopItemsAll_append, stopItemsAll, stopItems, List.append_assoc]

/-! ## Adding fields to a projected record -/

private theorem braced_stops (fs : List Boxed.Field) :
    stopItems (Boxed.braced fs) = fs.flatMap (fun f => stopItems f.flat) := by
  simp only [Boxed.braced, stopItems, List.append_nil, sep_stops]
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [stopItemsAll, ih]

private theorem withFields_stops (look : CellId → Option Value) (w : Derived.View) (path : Path)
    (fields : List (CellId × Value)) (covered : List CellId) (content : Form) :
    let rest := (Derived.ordered look fields).filter fun x => x.1 != Kinds.isa && !covered.contains x.1
    let pending := if Derived.selectedAmong w path covered then [] else Boxed.pendingField look w path fields
    stopItems (Boxed.withFields look w path fields covered content) = stopItems content ++
      rest.flatMap (fun x => stopItems (Boxed.field look w path fields x.1).flat) ++
      pending.flatMap (fun f => stopItems f.flat) ++ (Boxed.newLabel w path).flatMap (fun f => stopItems f.flat) := by
  have join (fs : List Boxed.Field) :
      stopItems (if fs.isEmpty then content else Boxed.hug content (Boxed.braced fs)) =
        stopItems content ++ fs.flatMap (fun f => stopItems f.flat) := by
    cases fs with
    | nil => simp
    | cons f fs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, Boxed.hug, stopItems, stopItemsAll,
        List.nil_append, List.append_nil, braced_stops]
  simp only [Boxed.withFields, join, List.flatMap_append, List.flatMap_map, List.append_assoc]

private theorem label_value (look : CellId → Option Value) (w : Derived.View) (p : Path)
    (fields : List (CellId × Value)) (key : CellId) :
    stopItems (Boxed.field look w p fields key).flat =
      [.inl ⟨p ++ [.key key], .label, false, some key⟩,
       match Derived.slotOf fields key with
       | some i => .inr i
       | none => .inl ⟨p ++ [.key key], .hole, false, none⟩] := by
  simp only [Boxed.field, Boxed.fieldWithTone, Boxed.at_]
  split <;> cases Derived.slotOf fields key with
  | some => rfl
  | none =>
    simp only [Boxed.hole]
    split <;> first | rfl | split <;> rfl

/-- The stop for the label being typed, or the label and hole of a
field being filled outside the projection. -/
def addingStops (w : Derived.View) (p : Path) (fields : List (CellId × Value)) (covered : List CellId) :
    List (Occ ⊕ Nat) :=
  match Derived.pendingIn w p with
  | some (.key k) =>
    if covered.contains k || (Derived.slotOf fields k).isSome then []
    else [.inl ⟨p ++ [.key k], .label, false, some k⟩, .inl ⟨p ++ [.key k], .hole, false, none⟩]
  | _ => if (Derived.editingAt w p .label).isSome then [.inl ⟨p, .fieldEnd, false, none⟩] else []

private theorem pending_covered (w : Derived.View) (p : Path) (covered : List CellId) (k : CellId)
    (h : Derived.pendingIn w p = some (.key k)) :
    Derived.selectedAmong w p covered = covered.contains k := by
  unfold Derived.pendingIn at h
  cases he : w.selection with
  | none => simp [he] at h
  | some s =>
    simp only [he] at h
    split at h
    · next hl =>
      have hp : s.path = p ++ [.key k] := by
        rw [← (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hl).2)]
        obtain ⟨ys, hy⟩ := List.getLast?_eq_some_iff.mp h
        simp [hy]
      apply Bool.eq_iff_iff.mpr
      simp [Derived.selectedAmong, he, hp]
    · contradiction

private theorem adding_stops (look : CellId → Option Value) (w : Derived.View) (p : Path)
    (fields : List (CellId × Value)) (covered : List CellId) :
    let pending := if Derived.selectedAmong w p covered then [] else Boxed.pendingField look w p fields
    pending.flatMap (fun f => stopItems f.flat) ++ (Boxed.newLabel w p).flatMap (fun f => stopItems f.flat) =
      addingStops w p fields covered := by
  have label : (Boxed.newLabel w p).flatMap (fun f => stopItems f.flat) =
      if (Derived.editingAt w p .label).isSome then [.inl ⟨p, .fieldEnd, false, none⟩] else [] := by
    unfold Boxed.newLabel
    cases Derived.editingAt w p .label with
    | none => rfl
    | some pair => cases pair; rfl
  simp only [label, addingStops, Boxed.pendingField]
  cases h : Derived.pendingIn w p with
  | none => simp
  | some step =>
    cases step with
    | element | follow => simp
    | key k =>
      have off : Derived.editingAt w p .label = none := by
        unfold Derived.pendingIn at h
        unfold Derived.editingAt
        cases hs : w.selection <;> simp only [hs] at h
        · contradiction
        split at h
        · next a => simp [eq_of_beq (Bool.and_eq_true_iff.mp a).1]
        · contradiction
      have has : fields.any (·.1 == k) = (Derived.slotOf fields k).isSome := List.findIdx?_isSome.symm
      simp only [pending_covered w p covered k h, off, has]
      cases covered.contains k <;> cases hk : Derived.slotOf fields k <;>
        simp [label_value, hk]

theorem projected_fields (look : CellId → Option Value) (w : Derived.View) (p : Path)
    (fields : List (CellId × Value)) (covered : List CellId) (content : Form) :
    ∃ extra : List (CellId × Nat),
      (extra.map Prod.fst).Perm ((fields.map Prod.fst).filter fun k => k != Kinds.isa && !covered.contains k) ∧
      (∀ x ∈ extra, Derived.slotOf fields x.1 = some x.2) ∧
      stopItems (Boxed.withFields look w p fields covered content) = stopItems content ++
        extra.flatMap (fun x => [.inl ⟨p ++ [.key x.1], .label, false, some x.1⟩, .inr x.2]) ++
        addingStops w p fields covered := by
  let rest := (Derived.ordered look fields).filter fun x => x.1 != Kinds.isa && !covered.contains x.1
  let slot (x : CellId × Value) := (x.1, (Derived.slotOf fields x.1).getD 0)
  have atSlot (x : CellId × Value) (hx : x ∈ rest) :
      Derived.slotOf fields x.1 = some (slot x).2 := by
    have mem := (Derived.ordered_perm look fields).mem_iff.mp (List.mem_filter.mp hx).1
    unfold slot
    cases he : Derived.slotOf fields x.1 with
    | some => rfl
    | none => exact absurd (List.findIdx?_eq_none_iff.mp he x mem) (by simp)
  refine ⟨rest.map slot, ?_, ?_, ?_⟩
  · simp only [rest, List.map_map, slot, Function.comp_def, List.filter_map]
    exact (((Derived.ordered_perm look fields).filter _).map _)
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact atSlot y hy
  · rw [withFields_stops, List.append_assoc _ _ ((Boxed.newLabel w p).flatMap _), adding_stops]
    rw [List.flatMap_map]
    congr 2
    simp only [List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro x hx
    rw [label_value, atSlot x hx]

theorem custom_projection (look : CellId → Option Value) (w : Derived.View) (l : Derived.Label)
    (held : Record) (k : CellId) (node : Node) (hv : l.value = .record held) (hall : w.preset = .all)
    (hk : l.value.kind? = some k)
    (_custom : k ∉ [Kinds.text, Kinds.u64, Kinds.f64, Kinds.bool, Kinds.notebook, Kinds.section_,
      Kinds.evaluation, Kinds.lambda, Kinds.let_, Kinds.call, Kinds.valueWrapper])
    (hp : Derived.projection look w.layouts k = some node) :
    Boxed.drawn look w l = Boxed.withFields look w l.path held.toList (Boxed.layoutFields node)
      (Boxed.layout look w l.path held.toList node) := by
  have hk' : (Value.record held).kind? = some k := by rw [← hv]; exact hk
  simp [Boxed.drawn, hv, hall, Preset.projected, Preset.hiddenKinds, hk', hp]

/-- An authored layout has priority even for kinds with registered
expression, notebook, literal, or other native forms. -/
theorem authored_projection_first (look : CellId → Option Value) (w : Derived.View) (l : Derived.Label)
    (held : Record) (k : CellId) (node : Node) (hv : l.value = .record held)
    (hall : w.preset = .all) (hk : l.value.kind? = some k)
    (hp : Derived.projection look w.layouts k = some node) :
    Boxed.drawn look w l = Boxed.withFields look w l.path held.toList (Boxed.layoutFields node)
      (Boxed.layout look w l.path held.toList node) := by
  have hk' : (Value.record held).kind? = some k := by rw [← hv]; exact hk
  simp [Boxed.drawn, hv, hall, Preset.projected, Preset.hiddenKinds, hk', hp]

/-- A kind shown as fields uses the ordinary record form at every occurrence.
Other custom kinds keep their layouts, including their extra fields. -/
theorem projection_except (look : CellId → Option Value) (w : Derived.View) (l : Derived.Label)
    (held : Record) (k : CellId) (node : Node) (hv : l.value = .record held)
    (hidden : List CellId) (filtered : w.preset = .exceptKinds hidden)
    (hk : l.value.kind? = some k)
    (custom : k ∉ [Kinds.text, Kinds.u64, Kinds.f64, Kinds.bool, Kinds.notebook, Kinds.section_,
      Kinds.evaluation, Kinds.lambda, Kinds.let_, Kinds.call, Kinds.valueWrapper])
    (hp : Derived.projection look w.layouts k = some node) :
    Boxed.drawn look w l =
      if hidden.contains k then Boxed.kinded look w l.path k held.toList
      else Boxed.withFields look w l.path held.toList (Boxed.layoutFields node)
        (Boxed.layout look w l.path held.toList node) := by
  rw [hv] at hk
  simp at custom
  obtain ⟨a,b,c,d,_⟩ := custom
  by_cases inHidden : k ∈ hidden <;>
    simp [Boxed.drawn, Boxed.registeredRecord, hv, filtered, Preset.projected, Preset.hiddenKinds,
      Value.text?, Value.u64?, Value.f64?, Value.literal?, hk, a, b, c, d, hp, inHidden]


theorem controlReturn_field (r : Model.Reading) (m : Model) (p : Path) (held : Record)
    (hs : m.selection = some { path := p }) (hr : m.at? p = some (.record held))
    (hw : m.doc.writable m.library p = true) (hd : r.drawn (m.openAt p .label) = true) :
    let next := Model.key r m Model.keyReturn App.Mods.control
    next.doc = m.doc ∧ next.selection = some { path := p, stage := .label, editing := some (Model.picker "") } := by
  have entered : Model.key r m Model.keyReturn App.Mods.control =
      Model.placed r m (Model.within m p false) := by
    have shift : App.Mods.has App.Mods.control App.Mods.shift = false := by decide
    have cmd : App.Mods.has App.Mods.control App.Mods.control = true := by decide
    have enter : Menu.keyed? 13 false = none := by decide
    simp [Model.key, Model.shortcut?, shift, cmd, enter, hs, hw, Model.keyReturn, Model.keyLeft, Model.keyRight,
      Model.keyUp, Model.keyDown, Model.keyTab, Model.keyEscape, Model.keyBackspace, Model.keyDelete]
  rw [entered]
  have chosen : Model.within m p false = m.openAt p .label := by rw [Model.within, hr]
  rw [chosen]
  have sel : (m.openAt p .label).selection =
      some { path := p, stage := .label, editing := some (Model.picker "") } := rfl
  simp only [Model.placed, sel, hd, Bool.or_true, ite_true]
  exact ⟨rfl, trivial⟩

/-! ## Choosing boxes at a width -/

/-- The stop occurrences of a `Box Mark`, in reading order. -/
def boxStops (b : Box Mark) : List Occ := b.marks.filterMap Mark.stop?

theorem boxStops_first (b : Box Mark) : boxStops b.first = boxStops b := by
  have hm : ∀ b : Box Mark, b.first.marks = b.marks := by
    intro b
    induction b using Box.induct with
    | leaf _ _ => rfl
    | row _ _ kids ih =>
      have hList : ∀ xs : List (Box Mark), (∀ k ∈ xs, k.first.marks = k.marks) →
          Box.marksEach (Box.firsts xs) = Box.marksEach xs := by
        intro xs h; induction xs with
        | nil => rfl
        | cons x xs ihx => simp [Box.firsts, Box.marksEach, h x (by simp), ihx (fun c hc => h c (by simp [hc]))]
      simp [Box.first, Box.marks, hList kids ih]
    | rowTop _ before on after ihb iho iha =>
      have hList : ∀ xs : List (Box Mark), (∀ k ∈ xs, k.first.marks = k.marks) →
          Box.marksEach (Box.firsts xs) = Box.marksEach xs := by
        intro xs h; induction xs with
        | nil => rfl
        | cons x xs ihx => simp [Box.firsts, Box.marksEach, h x (by simp), ihx (fun c hc => h c (by simp [hc]))]
      simp [Box.first, Box.marks, hList before ihb, iho, hList after iha]
    | column _ above on below iha iho ihb =>
      have hList : ∀ xs : List (Box Mark), (∀ k ∈ xs, k.first.marks = k.marks) →
          Box.marksEach (Box.firsts xs) = Box.marksEach xs := by
        intro xs h; induction xs with
        | nil => rfl
        | cons x xs ihx => simp [Box.firsts, Box.marksEach, h x (by simp), ihx (fun c hc => h c (by simp [hc]))]
      simp [Box.first, Box.marks, hList above iha, iho, hList below ihb]
    | layers kids ih =>
      have hList : ∀ xs : List (Box Mark), (∀ k ∈ xs, k.first.marks = k.marks) →
          Box.marksEach (Box.firsts xs) = Box.marksEach xs := by
        intro xs h; induction xs with
        | nil => rfl
        | cons x xs ihx => simp [Box.firsts, Box.marksEach, h x (by simp), ihx (fun c hc => h c (by simp [hc]))]
      simp [Box.first, Box.marks, hList kids ih]
    | pad _ _ _ _ kid ih => simpa [Box.first, Box.marks] using ih
    | center kid ih => simpa [Box.first, Box.marks] using ih
    | flow _ _ kids ih =>
      have hList : ∀ xs : List (Box Mark), (∀ k ∈ xs, k.first.marks = k.marks) →
          Box.marksEach (Box.firsts xs) = Box.marksEach xs := by
        intro xs h; induction xs with
        | nil => rfl
        | cons x xs ihx => simp [Box.firsts, Box.marksEach, h x (by simp), ihx (fun c hc => h c (by simp [hc]))]
      simp [Box.first, Box.marks, hList kids ih]
    | either preferred last ihp ihl =>
      cases preferred with
      | nil => simpa [Box.first, Box.marks] using ihl
      | cons first rest => simpa [Box.first, Box.marks] using ihp first (by simp)
    | marked _ kid _ ih => simp [Box.first, Box.marks, ih]
    | slot _ _ _ _ => rfl
  simp [boxStops, hm]

/-- A box whose `either` alternatives all expose the same stop occurrences,
recursively. -/
def StopsConsistent (b : Box Mark) : Prop :=
  match b with
  | .leaf _ _ | .slot _ _ _ _ => True
  | .row _ _ kids | .layers kids | .flow _ _ kids => ∀ k ∈ kids, StopsConsistent k
  | .rowTop _ before on after =>
    (∀ k ∈ before, StopsConsistent k) ∧ StopsConsistent on ∧ (∀ k ∈ after, StopsConsistent k)
  | .column _ above on below =>
    (∀ k ∈ above, StopsConsistent k) ∧ StopsConsistent on ∧ (∀ k ∈ below, StopsConsistent k)
  | .pad _ _ _ _ kid | .center kid | .marked _ kid _ => StopsConsistent kid
  | .either preferred last =>
    (∀ k ∈ preferred, StopsConsistent k ∧ boxStops k = boxStops last) ∧ StopsConsistent last

private theorem box_marks_lines (gap lineGap : Pixels) (ls : List (List (Box Mark))) :
    (Box.lines gap lineGap ls).marks = ls.flatMap Box.marksEach := by
  cases ls with
  | nil => rfl
  | cons l ls =>
    cases ls with
    | nil => simp [Box.lines, Box.marks]
    | cons l2 rest =>
      have hmap : ∀ xs : List (List (Box Mark)),
          Box.marksEach (xs.map (Box.row .baseline gap)) = xs.flatMap Box.marksEach := by
        intro xs
        induction xs with
        | nil => rfl
        | cons x xs ih => simp [Box.marksEach, Box.marks, ih]
      simp [Box.lines, Box.marks, Box.marksEach, hmap]

private theorem box_marks_broken (gap across : Pixels) : ∀ (kids line : List (Box Mark)) (used : Pixels),
    (Box.broken gap across kids line used).flatMap Box.marksEach =
      Box.marksEach line.reverse ++ Box.marksEach kids
  | [], [], _ => rfl
  | [], _ :: _, _ => by simp [Box.broken, Box.marksEach]
  | b :: rest, [], _ => by
    simp only [Box.broken]
    rw [box_marks_broken gap across rest [b] b.natural.width]
    simp [Box.marksEach]
  | b :: rest, x :: xs, used => by
    have hrev : ∀ a b : List (Box Mark), Box.marksEach (a ++ b) = Box.marksEach a ++ Box.marksEach b := by
      intro a b; induction a with
      | nil => rfl
      | cons h t ih => simp [Box.marksEach, ih, List.append_assoc]
    simp only [Box.broken]
    split
    · rw [box_marks_broken gap across rest (b :: x :: xs) _]
      simp [hrev, Box.marksEach, List.append_assoc]
    · simp only [List.flatMap_cons]
      rw [box_marks_broken gap across rest [b] _]
      simp [Box.marksEach]

theorem choose_stopMarks_eq (b : Box Mark) (hc : StopsConsistent b) (room ribbon : Pixels) :
    boxStops (b.choose room ribbon) = boxStops b := by
  have hEach : ∀ (r rib : Pixels) (xs : List (Box Mark)),
      (∀ k ∈ xs, StopsConsistent k → ∀ r rib, boxStops (k.choose r rib) = boxStops k) →
      (∀ k ∈ xs, StopsConsistent k) →
      (Box.marksEach (Box.chooseEach r rib xs)).filterMap Mark.stop? =
        (Box.marksEach xs).filterMap Mark.stop? := by
    intro r rib xs ih hxs
    induction xs with
    | nil => rfl
    | cons k ks ihk =>
      simp only [Box.chooseEach, Box.marksEach, List.filterMap_append]
      have hk : List.filterMap Mark.stop? (k.choose r rib).marks = List.filterMap Mark.stop? k.marks :=
        ih k (by simp) (hxs k (by simp)) r rib
      rw [hk, ihk (fun c hc => ih c (by simp [hc])) (fun c hc => hxs c (by simp [hc]))]
  have hAlong : ∀ (rib spare : Pixels) (xs : List (Box Mark)),
      (∀ k ∈ xs, StopsConsistent k → ∀ r rib, boxStops (k.choose r rib) = boxStops k) →
      (∀ k ∈ xs, StopsConsistent k) →
      (Box.marksEach (Box.chooseAlong rib spare xs).1).filterMap Mark.stop? =
        (Box.marksEach xs).filterMap Mark.stop? := by
    intro rib spare xs ih hxs
    induction xs generalizing spare with
    | nil => rfl
    | cons k ks ihk =>
      simp only [Box.chooseAlong, Box.marksEach, List.filterMap_append]
      have hk : List.filterMap Mark.stop? (k.choose (k.least + spare) rib).marks = List.filterMap Mark.stop? k.marks :=
        ih k (by simp) (hxs k (by simp)) _ rib
      rw [hk, ihk _ (fun c hc => ih c (by simp [hc])) (fun c hc => hxs c (by simp [hc]))]
  induction b using Box.induct generalizing room ribbon with
  | leaf _ _ => rfl
  | row align gap kids ih =>
    unfold StopsConsistent at hc
    simpa [boxStops, Box.choose, Box.marks] using hAlong ribbon _ kids ih hc
  | rowTop gap before on after ihb iho iha =>
    unfold StopsConsistent at hc
    obtain ⟨hb, ho, ha⟩ := hc
    simp only [boxStops, Box.choose, Box.marks, List.filterMap_append]
    rw [hAlong ribbon _ before ihb hb, show List.filterMap Mark.stop? (on.choose _ ribbon).marks =
      List.filterMap Mark.stop? on.marks from iho ho _ ribbon, hAlong ribbon _ after iha ha]
  | column gap above on below iha iho ihb =>
    unfold StopsConsistent at hc
    obtain ⟨ha, ho, hb⟩ := hc
    simp only [boxStops, Box.choose, Box.marks, List.filterMap_append]
    rw [hEach room ribbon above iha ha, show List.filterMap Mark.stop? (on.choose room ribbon).marks =
      List.filterMap Mark.stop? on.marks from iho ho room ribbon, hEach room ribbon below ihb hb]
  | layers kids ih =>
    unfold StopsConsistent at hc
    simpa [boxStops, Box.choose, Box.marks] using hEach room ribbon kids ih hc
  | pad _ _ _ _ kid ih =>
    unfold StopsConsistent at hc
    simpa [boxStops, Box.choose, Box.marks] using ih hc _ ribbon
  | center kid ih =>
    unfold StopsConsistent at hc
    simpa [boxStops, Box.choose, Box.marks] using ih hc room ribbon
  | flow gap lineGap kids ih =>
    unfold StopsConsistent at hc
    simp only [boxStops, Box.choose, box_marks_lines, box_marks_broken, List.reverse_nil, Box.marksEach,
      List.nil_append, Box.marks]
    exact hEach room ribbon kids ih hc
  | either preferred last ihp ihl =>
    unfold StopsConsistent at hc
    obtain ⟨hp, hl⟩ := hc
    have hfit : ∀ (w : Pixels) (ps : List (Box Mark)) (form : Box Mark),
        Box.fitting w ps = some form → form ∈ ps := by
      intro w ps form h
      induction ps with
      | nil => simp [Box.fitting] at h
      | cons p ps ih =>
        simp only [Box.fitting] at h
        split at h
        · simp only [Option.some.injEq] at h; subst h; simp
        · exact List.mem_cons_of_mem p (ih h)
    have hbase : boxStops (.either preferred last) = boxStops last := by
      cases preferred with
      | nil => rfl
      | cons first rest =>
        show boxStops first = boxStops last
        exact (hp first (by simp)).2
    rw [hbase]
    simp only [Box.choose]
    cases hf1 : Box.fitting (min room ribbon) preferred with
    | some form =>
      rw [boxStops_first, (hp form (hfit _ _ _ hf1)).2]
    | none =>
      cases hf2 : Box.fitting (last.choose room ribbon).natural.width preferred with
      | some form =>
        rw [boxStops_first, (hp form (hfit _ _ _ hf2)).2]
      | none =>
        exact ihl hl room ribbon
  | marked mark kid _ ih =>
    unfold StopsConsistent at hc
    simp only [boxStops, Box.choose, Box.marks, List.filterMap_cons]
    have hkid : List.filterMap Mark.stop? (kid.choose room ribbon).marks = List.filterMap Mark.stop? kid.marks :=
      ih hc room ribbon
    cases mark.stop? <;> simp [hkid]
  | slot _ _ _ _ =>
    simp only [Box.choose]
    split <;> rfl

/-! ## 5. Multi-line text editing -/

private theorem splitLinesChars_ne_nil : ∀ cs : List Char, splitLinesChars cs ≠ []
  | [] => by simp [splitLinesChars]
  | c :: rest => by
    have hne := splitLinesChars_ne_nil rest
    simp only [splitLinesChars]
    split
    · simp
    · cases h : splitLinesChars rest with
      | nil => exact absurd h hne
      | cons _ _ => simp

private theorem lineColChars_row_lt : ∀ (cs : List Char) (i : Nat),
    (lineColChars cs i).1 < (splitLinesChars cs).length
  | [], i => by cases i <;> simp [lineColChars, splitLinesChars]
  | c :: rest, 0 => by
    have hne := splitLinesChars_ne_nil (c :: rest)
    cases h : splitLinesChars (c :: rest) with
    | nil => exact absurd h hne
    | cons _ _ => simp [lineColChars]
  | c :: rest, k + 1 => by
    have ih := lineColChars_row_lt rest k
    have hne := splitLinesChars_ne_nil rest
    simp only [lineColChars, splitLinesChars]
    by_cases hnl : c = '\n'
    · subst hnl
      simp only [beq_self_eq_true, ↓reduceIte, List.length_cons]
      omega
    · have hne_b : (c == '\n') = false := beq_false_of_ne hnl
      simp only [hne_b, Bool.false_eq_true, ↓reduceIte]
      cases h : splitLinesChars rest with
      | nil => exact absurd h hne
      | cons l more =>
        rw [h] at ih
        simp only [List.length_cons] at ih ⊢
        split <;> omega

private theorem indexOfLineColLines_lineColChars : ∀ (cs : List Char) (i : Nat), i ≤ cs.length →
    indexOfLineColLines (splitLinesChars cs) (lineColChars cs i).1 (lineColChars cs i).2 = i
  | [], i, hi => by
    have h0 : i = 0 := by simp at hi; exact hi
    subst h0; rfl
  | c :: rest, 0, _ => by
    have hne := splitLinesChars_ne_nil (c :: rest)
    cases h : splitLinesChars (c :: rest) with
    | nil => exact absurd h hne
    | cons l more =>
      cases more <;> simp [lineColChars, indexOfLineColLines]
  | c :: rest, k + 1, hi => by
    have hk : k ≤ rest.length := by simp at hi; omega
    have ih := indexOfLineColLines_lineColChars rest k hk
    have hne := splitLinesChars_ne_nil rest
    have hlt := lineColChars_row_lt rest k
    by_cases hnl : c = '\n'
    · subst hnl
      cases h : splitLinesChars rest with
      | nil => exact absurd h hne
      | cons r1 more =>
        rw [h] at ih
        simp only [splitLinesChars, lineColChars, beq_self_eq_true, ↓reduceIte, h,
          indexOfLineColLines, List.length_nil]
        omega
    · have hne_b : (c == '\n') = false := beq_false_of_ne hnl
      cases h : splitLinesChars rest with
      | nil => exact absurd h hne
      | cons l more =>
        rw [h] at ih hlt
        simp only [splitLinesChars, lineColChars, hne_b, Bool.false_eq_true, ↓reduceIte, h]
        cases hp : lineColChars rest k with
        | mk r col =>
          rw [hp] at ih hlt
          cases r with
          | zero =>
            simp only [beq_self_eq_true, ↓reduceIte]
            cases more with
            | nil =>
              simp only [indexOfLineColLines, List.length_cons] at ih ⊢
              omega
            | cons r1 more' =>
              simp only [indexOfLineColLines, List.length_cons] at ih ⊢
              omega
          | succ r' =>
            simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte]
            cases more with
            | nil =>
              simp only [List.length_singleton] at hlt
              omega
            | cons r1 more' =>
              simp only [indexOfLineColLines, List.length_cons] at ih ⊢
              omega

theorem indexOfLineCol_lineColOf (s : String) (i : Nat) (hi : i ≤ s.toList.length) :
    indexOfLineCol s (lineColOf s i).1 (lineColOf s i).2 = i :=
  indexOfLineColLines_lineColChars s.toList i hi

theorem shiftReturn_newline (r : Model.Reading) (m : Model) (sel : Selection) (e : Editing)
    (hsel : m.selection = some sel) (hed : sel.editing = some e) (hnp : e.picker = false)
    (hstage : sel.stage = .edge) (hnotname : sel.path.getLast? ≠ some (.key Kinds.name))
    (htxt : ((m.at? sel.path).bind Value.text?).isSome = true)
    (hwr : m.doc.writable m.library sel.path = true) :
    let typed := m.typedIn sel e
    Model.key r m Model.keyReturn App.Mods.shift = Model.retype m sel (typed.put "\n") false := by
  have hfk : Model.fieldKey (m.typedIn sel e) Model.keyReturn App.Mods.shift = none := by
    simp [Model.fieldKey, Model.keyReturn, Model.keyLeft, Model.keyRight, Model.keyHome, Model.keyEnd,
      Model.keyBackspace, Model.keyDelete, Deui.App.Mods.has, Deui.App.Mods.shift, Deui.App.Mods.control,
      Deui.App.Mods.super]
  have hshift : Deui.App.Mods.has App.Mods.shift App.Mods.shift = true := by decide
  have hcmd : (Deui.App.Mods.has App.Mods.shift App.Mods.control ||
      Deui.App.Mods.has App.Mods.shift App.Mods.super) = false := by decide
  have hnn : (sel.path.getLast? != some (.key Kinds.name)) = true := by
    simp [bne_iff_ne, hnotname]
  unfold Model.key Model.shortcut?
  simp only [hshift, hcmd, Bool.false_eq_true, ↓reduceIte, Bool.false_and, hsel, hed, hnp, Model.multiline, hstage,
    hnn, htxt, hwr, beq_self_eq_true, Bool.not_false, Bool.and_self]
  rw [hfk]
  simp [Model.keyReturn, Model.keyLeft, Model.keyRight, Model.keyBackspace, Model.keyDelete,
    Model.keyUp, Model.keyDown]

/-! ## 6. Custom field offers & document libraries -/

theorem customOffers_included (m : Model) (path : Path) (l : CellId) (def_ : Value)
    (items : List (Position × Value)) (v : Value)
    (hlast : path.getLast? = some (.key l))
    (hnname : l ≠ Kinds.name) (hnisa : l ≠ Kinds.isa)
    (hdef : m.doc.lookup? m.library l = some def_)
    (hoffs : def_.field? Kinds.offers = some (.list (Ordered.ofList items)))
    (hmem : v ∈ (Ordered.ofList items).toList.map (·.2)) :
    Model.customOfferOf m path v ∈ Model.valueOffers m path "" := by
  have h1 : (path.getLast? == some (.key Kinds.name)) = false := by
    rw [hlast]; simp [hnname]
  have h2 : (path.getLast? == some (.key Kinds.isa)) = false := by
    rw [hlast]; simp [hnisa]
  have hq : ("".startsWith "\"") = false := by decide
  have hmemCustom : Model.customOfferOf m path v ∈ Model.customOffers m path := by
    unfold Model.customOffers
    rw [hlast]
    dsimp only
    rw [hdef]
    simp only [Option.bind_some, hoffs, List.mem_map]
    exact ⟨v, List.mem_append_left _ hmem, rfl⟩
  have off : m.starting path = false := by
    cases path with
    | nil => cases hlast
    | cons => rfl
  simp only [Model.valueOffers, off, Bool.false_and, Model.queriedOffers, h1, h2, hq,
    Bool.false_eq_true, ↓reduceIte]
  split
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hmemCustom))
  · exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ hmemCustom)))

theorem library_merge_lookup (doc : Document) (extra base : Library) (c : CellId) (v : Value)
    (hnone : doc.definition? c = none)
    (hfind : extra.find? (·.1 == c) = some (c, v)) :
    doc.lookup? (Library.merge extra base) c = some v := by
  simp only [Document.lookup?, Library.merge, hnone, Option.orElse, List.find?_append, hfind]
  rfl

/-- **2D drawings expose zero navigation stops**: `Form.drawing` and its
source links never introduce Tab or arrow stops. -/
theorem drawing_box_stops (l : Look) (kids : Array (Box Mark)) (width height : Nat) (gs : List Graphic) :
    stopItems (.drawing width height gs) = [] ∧ boxStops ((Form.drawing width height gs).box l kids) = [] := by
  exact ⟨rfl, rfl⟩

end Progred.ViewLaws
