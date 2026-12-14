import Progred.Window
import Progred.Protocol

/-!
# Progred's Specification Surface

This file is the readable contract for Progred: the behavioral promises a
reviewer needs to keep in mind, independent of how the incremental layout
engine (`Progred/Derived/`, `Progred/Laid.lean`, `Deui/Nested.lean`) achieves
its speed.

Every theorem here is checked by Lean with no `sorry` and no custom axioms
(verified in `Progred/Axioms.lean`). Anything behind the engine wall
(`Kept.pieces_eq`, `Window.pageFor_eq`, `Editor.emitted_all`) can be
refactored or aggressively optimized without breaking these guarantees.

## What this contract covers

1. **Data & Persistence**: records and lists are ordered without duplicates
   by type (`Ordered.ascending`), saving then loading any document gives
   back that exact document (`GidText.load_write`), and the pure outside
   protocol guarantees save/open round-trips and error safety
   (`save_then_open_doc`, `save_ok_clears_dirty`, `save_err_keeps_dirty`,
   `open_err_keeps_doc`).
2. **Whole-Event Document, Undo & Safety Laws**: every atomic `Window.step`
   event is accounted for by undo (`accounted`), typing runs always have an
   undo step to join (`run_joins`), movement events never change the document
   (`moving_doc`), Ctrl+Z followed by Ctrl+Shift+Z restores the document
   (`undo_redo`), settling never changes the document (`settled_doc`), no
   event quits unasked with unsaved changes (`asked_first`), and a menu and
   a prompt are never both open (`one_open`).
3. **Text Editing**: retyping a text literal writes its exact UTF-8 bytes
   (`text_written`), typed text is never lost (`retype_typed`), `(line, col)`
   round-trips (`indexOfLineCol_lineColOf`), and `Shift+Return` inserts a
   newline (`shiftReturn_newline`).
4. **Selection, Escape & Scroll**: starting with nothing selected, the
   selection is always drawn (`Window.play_grounded`), four Escapes dismiss
   everything (`escape_leaves`), pressing on empty space clears the selection
   (`press_nothing`), and scroll stays clamped within the page
   (`scroll_within`).
5. **Clipboard**: copying a selected value produces valid GID text that loads
   back to that exact value and its reachable definitions (`clipping_roundTrip`,
   `copied_reads`), pasting a copied line into a line inserts its text
   (`pasted_line`), pasting a value at a writable non-cyclic hole places it
   there (`pasted_value`), and cutting then pasting restores the exact
   document (`cut_then_paste_restores`).
6. **Menus & Commands**: every `Command` appears in the menu bar
   (`all_covers_commands`), every command's shortcut maps uniquely back to it
   (`keyed_shortcut`), shortcuts invoke `Model.perform` (`key_command_perform`),
   and disabled menu entries are no-ops (`menuTaken_disabled`).
7. **View Presets & Split Panes**: switching presets (`All`, `Plain`, `Raw`)
   updates only the active preset (`preset_perform`), in `Raw` mode every
   non-literal record draws as a raw record (`drawn_raw`), toggling a split
   pane preserves the document and selection (`splitPane_perform`), switching
   panes swaps the active and other presets (`switchPane_perform`), and the
   other pane renders with the other preset and no selection (`split_other_eq`).
8. **Custom Offers & Document Libraries**: a field's `offers` definitions
   appear in `Model.valueOffers` (`customOffers_included`), and merging an
   external library resolves its cells without shadowing built-ins or the
   document's own cells (`library_merge_lookup`).
9. **Form Width Consistency**: both inline and stacked branches of Progred's
   built-in `Form.alt` forms (`Elements`, `hug`, `braced`, `evaluation`,
   `lambda`, `let_`) expose the exact same sequence of stop occurrences and kid
   slots, and choosing any width preserves stop marks (`choose_stopMarks_eq`).
10. **Engine Equivalence**: the incremental engine kept by `Window` always
    produces the exact same page as laying the document out from nothing
    (`Kept.pieces_eq`, `Window.pageFor_eq`), and incremental screen updates
    produce the exact same scene (`Window.play_frame`).
-/

namespace Progred.Spec

open Deui Deui.Boxes Progred

/-! ## 1. Clipboard round-trip -/

/-- Copying a value produces GID text that loads back without error to that
exact value and its reachable definitions. -/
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

/-- Every `Command` appears in the menu bar (`Menu.all`). -/
theorem all_covers_commands (c : Command) : c ∈ Menu.all.flatMap Menu.commands := by
  cases c <;> decide

/-- Every command's shortcut maps uniquely back to that command via `Menu.keyed?`. -/
theorem keyed_shortcut (c : Command) :
    Menu.keyed? c.shortcut.1.toNat.toUInt32 c.shortcut.2 = some c := by
  cases c <;> decide

/-- Pressing a command's shortcut with Ctrl held dispatches directly to `Model.perform`. -/
theorem key_command_perform (r : Model.Reading) (m : Model) (c : Command) :
    Model.key r m c.shortcut.1.toNat.toUInt32
        (App.Mods.control ||| (if c.shortcut.2 then App.Mods.shift else 0)) =
      Model.perform r m c := by
  unfold Model.key
  have hshift : Deui.App.Mods.has (App.Mods.control ||| (if c.shortcut.2 then App.Mods.shift else 0))
      App.Mods.shift = c.shortcut.2 := by cases c <;> decide
  have hcmd : (Deui.App.Mods.has (App.Mods.control ||| (if c.shortcut.2 then App.Mods.shift else 0))
      App.Mods.control || Deui.App.Mods.has (App.Mods.control ||| (if c.shortcut.2 then App.Mods.shift else 0))
      App.Mods.super) = true := by cases c <;> decide
  simp only [hshift, hcmd, ite_true, keyed_shortcut]

/-- Taking a disabled menu entry leaves the model untouched. -/
theorem menuTaken_disabled (r : Model.Reading) (m : Model) (menu entry : Nat) (c : Command)
    (hat : (Menu.all[menu]?).bind (fun x => x.commands[entry]?) = some c) (hdis : m.can c = false) :
    Model.menuTaken r m menu entry = m := by
  simp [Model.menuTaken, hat, hdis]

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
    · rename_i more
      cases path with
      | nil => simp at more
      | cons step rest => exact ih _ (by subst h; simp) _ rfl

private theorem restIfHidden_keeps (r : Model.Reading) (m : Model) :
    (Model.restIfHidden r m).doc = m.doc ∧
    (Model.restIfHidden r m).preset = m.preset ∧
    (Model.restIfHidden r m).split = m.split := by
  unfold Model.restIfHidden
  cases m.selection with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some sel =>
    dsimp only
    split
    · exact ⟨rfl, rfl, rfl⟩
    · exact restDrawn_keeps r m sel.path.dropLast

/-- Performing a preset command updates `preset` and leaves the document
untouched (resting the selection only if the new preset hides it). -/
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

/-- Toggling split view flips `split.isSome` and leaves the document,
selection, and active preset untouched. -/
theorem splitPane_perform (r : Model.Reading) (m : Model) :
    let m' := Model.perform r m .splitPane
    m'.split.isSome = !m.split.isSome ∧ m'.doc = m.doc ∧ m'.selection = m.selection ∧ m'.preset = m.preset := by
  unfold Model.perform
  cases m.split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Switching split panes swaps the active and inactive presets, flips which
side is active, and leaves the document untouched. When not split,
`switchPane` is a no-op. -/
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
    have hk := restIfHidden_keeps r { m.change (.preset other) with split := some (m.preset, !right) }
    exact ⟨hk.2.1, hk.2.2, hk.1⟩

/-- When split view is open, the inactive pane's kept layout always equals
laying out the exact same document from nothing under the inactive preset. -/
theorem split_other_eq (w : Boxed.Window) (k : Boxed.Kept (Boxed.paneSetting w.d w.width true) (Editor.otherModel w.m))
    (_h : w.other = some k) :
    k.pieces = Boxed.pieces (Boxed.paneSetting w.d w.width true) w.m.doc (Editor.otherModel w.m).seen w.m.selection := by
  rw [Boxed.Kept.pieces_eq]
  unfold Editor.otherModel
  cases w.m.split <;> rfl

/-! ## 3. View Preset contract -/

/-- In `Raw` preset, any non-literal record draws as a raw `{label: value, …}`
record regardless of its kind or custom projections. -/
theorem drawn_raw (look : CellId → Option Value) (w : Derived.View) (l : Derived.Label)
    (held : Record) (hval : l.value = .record held) (hraw : w.preset = .raw)
    (hnonlit : !(((l.value.text?.isSome || l.value.u64?.isSome || l.value.f64?.isSome) &&
        held.toList.length == 2) ||
        l.value.literal? Kinds.bool == some [1] ||
        l.value.literal? Kinds.bool == some [0])) :
    Boxed.drawn look w l = Boxed.record look w l.path held.toList := by
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hnonlit
  obtain ⟨⟨h1, h2⟩, h3⟩ := hnonlit
  have h1' : (((Value.record held).text?.isSome || (Value.record held).u64?.isSome ||
      (Value.record held).f64?.isSome) && held.toList.length == 2) = false := by
    rw [← hval]; exact h1
  have h2' : ((Value.record held).literal? Kinds.bool == some [1]) = false := by rw [← hval]; exact h2
  have h3' : ((Value.record held).literal? Kinds.bool == some [0]) = false := by rw [← hval]; exact h3
  unfold Boxed.drawn
  rw [hval]
  simp only [h1', h2', h3', hraw, beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true]

/-! ## 4. Form width consistency (inline vs. stacked alternatives) -/

mutual
/-- The stop occurrences and child slots exposed by a `Form`, in reading order. -/
def stopItems : Form → List (Occ ⊕ Nat)
  | .text .. | .line .. | .frame | .point | .space _ | .rule => []
  | .strip _ (some o) => [.inl o]
  | .strip _ none => []
  | .row parts | .col parts _ _ => stopItemsAll parts
  | .indent f | .center f | .pad _ f | .border f | .around _ f => stopItems f
  | .alt flat _ => stopItems flat
  | .marked o f => if f.own then .inl o :: stopItems f else stopItems f
  | .slot i => [.inr i]

def stopItemsAll : List Form → List (Occ ⊕ Nat)
  | [] => []
  | f :: fs => stopItems f ++ stopItemsAll fs
end

theorem stopItemsAll_append (a b : List Form) : stopItemsAll (a ++ b) = stopItemsAll a ++ stopItemsAll b := by
  induction a with
  | nil => rfl
  | cons f fs ih => simp [stopItemsAll, ih, List.append_assoc]

theorem stopItems_place (o : Option Occ) : stopItemsAll (Boxed.Elements.place o) = (o.map .inl).toList := by
  cases o <;> simp [Boxed.Elements.place, stopItemsAll, stopItems, Form.own]

/-- A list's inline (`flat`) and stacked (`stacked`) forms expose the exact
same sequence of stop occurrences and kid slots. -/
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
        stopItemsAll_append, Form.own, ite_true] <;>
      first
        | exact congrArg (stopItems item ++ ·) (go rest)
        | exact congrArg (fun xs => stopItems item ++ (xs ++ _)) (go rest)
        | exact congrArg (fun xs => _ :: (stopItems item ++ xs)) (go rest)
        | exact congrArg (fun xs => _ :: (stopItems item ++ (xs ++ _))) (go rest)

/-- `hug head body` exposes the exact same stop occurrences and kid slots
whether `body` sits beside `head` or indented below it. -/
theorem hug_alt_stops (head body : Form) :
    stopItems (.row [head, .space 6, body]) = stopItems (.col [head, .indent body] 2) := by
  simp [stopItems, stopItemsAll]

/-- `evaluation` exposes the exact same stop occurrences and kid slots inline
and stacked. -/
theorem evaluation_alt_stops (expression marked : Form) :
    stopItems (.row [expression, Boxed.dim " → ", marked]) =
      stopItems (.col [expression, .indent (.row [Boxed.dim "→ ", marked])]) := by
  simp [stopItems, stopItemsAll, Boxed.dim]

/-- `lambda` exposes the exact same stop occurrences and kid slots inline and
stacked. -/
theorem lambda_alt_stops (head : List Form) (body : Form) :
    stopItems (.row (head ++ [Boxed.dim " → ", body])) =
      stopItems (.col [.row (head ++ [Boxed.dim " →"]), .indent body]) := by
  simp [stopItems, stopItemsAll, stopItemsAll_append, Boxed.dim]

/-- `let_` exposes the exact same stop occurrences and kid slots inline and
stacked. -/
theorem let_alt_stops (head body : Form) :
    stopItems (.row [head, Boxed.t " in " .name, body]) =
      stopItems (.col [head, .indent body] 2) := by
  simp [stopItems, stopItemsAll, Boxed.t]

/-- A `Field`'s inline and stacked forms expose the exact same stop occurrences
and kid slots. -/
theorem field_alt_stops (f : Boxed.Field) :
    stopItems f.flat = stopItems f.stacked := by
  simp [Boxed.Field.flat, Boxed.Field.stacked, Boxed.hug, Boxed.dim, stopItems, stopItemsAll]

/-- `braced` exposes the exact same stop occurrences and kid slots inline and
stacked. -/
theorem braced_alt_stops (shown : List Boxed.Field) (end_ : List Form) :
    let flat : Form := .row (Form.sep (Boxed.dim ", ") (shown.map Boxed.Field.flat) ++ end_)
    let lines : List Form := match (shown.map Boxed.Field.stacked).reverse with
      | last :: before => before.reverse ++ [.row (last :: end_)]
      | [] => end_
    stopItems flat = stopItems (.col lines 2) := by
  have sep_stops : ∀ fs : List Form, stopItemsAll (Form.sep (Boxed.dim ", ") fs) = stopItemsAll fs := by
    intro fs
    induction fs with
    | nil => rfl
    | cons f rest ih =>
      cases rest with
      | nil => rfl
      | cons g gs =>
        simp only [Form.sep, stopItemsAll, stopItems, Boxed.dim, List.nil_append]
        exact congrArg (stopItems f ++ ·) ih
  have map_stops : ∀ fs : List Boxed.Field,
      stopItemsAll (fs.map Boxed.Field.flat) = stopItemsAll (fs.map Boxed.Field.stacked) := by
    intro fs
    induction fs with
    | nil => rfl
    | cons f fs ih => simp [stopItemsAll, field_alt_stops f, ih]
  dsimp only
  simp only [stopItems, stopItemsAll_append, sep_stops, map_stops]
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

/-! ### Box-level stop preservation across choices -/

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

/-- **Width-invariant stops**: for any box whose `either` branches agree on
stops, choosing for *any* room and ribbon preserves the exact sequence of
stop occurrences. Resizing a window can never drop or reorder a stop. -/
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

/-- Mapping any character index `i ≤ s.length` to `(row, col)` and back
recovers the exact character index `i`. -/
theorem indexOfLineCol_lineColOf (s : String) (i : Nat) (hi : i ≤ s.toList.length) :
    indexOfLineCol s (lineColOf s i).1 (lineColOf s i).2 = i :=
  indexOfLineColLines_lineColChars s.toList i hi

/-- Pressing Shift+Return while editing a writable, non-name text literal
inserts a newline at the caret and updates the text literal in place. -/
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
  unfold Model.key
  simp only [hshift, hcmd, Bool.false_eq_true, ↓reduceIte, Bool.false_and, hsel, hed, hnp, hstage,
    hnn, htxt, hwr, beq_self_eq_true, Bool.not_false, Bool.and_self]
  rw [hfk]
  simp [Model.keyReturn, Model.keyLeft, Model.keyRight, Model.keyBackspace, Model.keyDelete,
    Model.keyUp, Model.keyDown]

/-! ## 6. Custom field offers & document libraries -/

/-- Any offer declared in `Kinds.offers` on a field cell `l` (not `name` or
`isa`) appears in `Model.valueOffers` when filling a hole at that field with
an empty query. -/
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
  have hrank : ∀ t : String, (Model.matchRank "" t).isSome = true := by
    intro t; simp [Model.matchRank]
  have hmemCustom : Model.customOfferOf m path v ∈ Model.customOffers m path := by
    unfold Model.customOffers
    rw [hlast]
    dsimp only
    rw [hdef]
    simp only [Option.bind_some, hoffs, List.mem_map]
    exact ⟨v, List.mem_append_left _ hmem, rfl⟩
  have hmemFiltered : Model.customOfferOf m path v ∈
      (Model.customOffers m path).filter (fun o => (Model.matchRank "" o.text).isSome) :=
    List.mem_filter.mpr ⟨hmemCustom, hrank _⟩
  unfold Model.valueOffers
  simp only [h1, h2, hq, Bool.false_eq_true, ↓reduceIte]
  split
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hmemFiltered))))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ hmemFiltered)))))

/-- Merging an external library ahead of a base library resolves cells defined
in the external library when the document itself does not shadow them, while
falling back to the base library otherwise. -/
theorem library_merge_lookup (doc : Document) (extra base : Library) (c : CellId) (v : Value)
    (hnone : doc.definition? c = none)
    (hfind : extra.find? (·.1 == c) = some (c, v)) :
    doc.lookup? (Library.merge extra base) c = some v := by
  simp only [Document.lookup?, Library.merge, hnone, Option.orElse, List.find?_append, hfind]
  rfl

/-! ## 7. Whole-Event Behavioral Laws (`Window.step`) -/

/-- **1.1 Every atomic event is accounted for by undo**: every single
`Window.step` event either leaves `doc`/undo/redo unchanged, adds one
invertible undo step, joins an active typing run, performs an invertible undo
or redo, or opens another document only when clean or after a prompt asked. -/
theorem accounted (w : Boxed.Window) (e : App.Event) (hs : Laws.single e) :
    Laws.Accounted w.m (w.step e).m :=
  (Laws.step_invariants w e hs).1

/-- **1.1b A run of typing has a step to join**: whenever `typingRun` is set,
the undo stack is non-empty, preserved by every atomic event. -/
theorem run_joins (w : Boxed.Window) (e : App.Event) (hs : Laws.single e)
    (h : w.m.typingRun = true → w.m.undo ≠ []) :
    (w.step e).m.typingRun = true → (w.step e).m.undo ≠ [] :=
  (Laws.step_invariants w e hs).2.1 h

/-- **1.2 Moving leaves the document**: arrows, Home, End, Escape, pointer
moves/releases, scroll, leave, resize, and density never modify `doc`. -/
theorem moving_doc (w : Boxed.Window) (e : App.Event) (hm : Laws.moves e = true) :
    (w.step e).m.doc = w.m.doc :=
  Laws.moving_doc w e hm

/-- **1.3 Undo, then redo, as keys, gives the document back**. -/
theorem undo_redo (w : Boxed.Window) (hq : Laws.quiet w) (hne : w.m.undo ≠ []) :
    ((w.step (Laws.ctrl 'z')).step (Laws.ctrl 'z' true)).m.sameDoc w.m :=
  Laws.undo_redo w hq hne

/-- **1.4 Settling leaves the document**. -/
theorem settled_doc (w : Boxed.Window) : w.settled.m.doc = w.m.doc :=
  Laws.settled_doc w

/-- **1.7 No quitting with unsaved changes, unasked**: when the document is
dirty and no prompt is asking, no atomic event sets `quitAsked`. -/
theorem asked_first (w : Boxed.Window) (e : App.Event) (hs : Laws.single e)
    (hd : w.m.dirty = true) (hp : w.m.prompt = none) (hq : w.m.quitAsked = false) :
    (w.step e).m.quitAsked = false :=
  (Laws.step_invariants w e hs).2.2.1 hd hp hq

/-- **2.2 A text is written as typed**: retyping any text literal in the
document writes its exact UTF-8 bytes so reading `text?` back returns `f.text`. -/
theorem text_written (m : Model) (sel : Selection) (f : Deui.Field)
    (htext : ((m.doc.at? sel.path).bind (·.text?)).isSome = true) :
    ((Model.retype m sel f).at? sel.path).bind (·.text?) = some f.text :=
  Laws.text_written m sel f htext

/-- **3.1e A menu and a prompt are never both open**, preserved by every
atomic event. -/
theorem one_open (w : Boxed.Window) (e : App.Event) (hs : Laws.single e)
    (h : w.m.menu = none ∨ w.m.prompt = none) :
    (w.step e).m.menu = none ∨ (w.step e).m.prompt = none :=
  (Laws.step_invariants w e hs).2.2.2 h

/-- **3.6b A press on nothing selects nothing**. -/
theorem press_nothing (w : Boxed.Window) (x y : Float)
    (hq : Laws.quiet w) (hactive : w.inOtherPane (App.pointAt x y) = false)
    (hcard : w.laid.targetAt (App.pointAt x y) = none)
    (hoff : ((w.page.pieceAt (App.pointAt x y - w.origin)).bind fun (at_, piece) =>
      Boxed.occAt piece (App.pointAt x y - w.origin - at_)) = none) :
    (w.step (.press x y 0 true 1 0)).m.selection = none :=
  Laws.press_nothing w x y hq hactive hcard hoff

/-- **3.7 Escape, four times, leaves everything**: from any window state,
four Escape presses leave nothing selected, no menu open, and no prompt asking. -/
theorem escape_leaves (w : Boxed.Window) :
    let left := (List.replicate 4 (Laws.plainKey Model.keyEscape)).foldl Boxed.Window.step w
    left.m.selection = none ∧ left.m.menu = none ∧ left.m.prompt = none :=
  Laws.escape_leaves w

/-- **3.8 The scroll stays within the page**, after any event, if it was
before. -/
theorem scroll_within (w : Boxed.Window) (e : App.Event)
    (h : w.scroll = w.within w.page w.scroll) :
    (w.step e).scroll = (w.step e).within (w.step e).page (w.step e).scroll :=
  Laws.scroll_within w e h

/-- **4.1 What's copied reads back** to the selected value's root. -/
theorem copied_reads (m : Model) (sel : Selection) (v : Value) (others : List (String × CellId))
    (hs : m.selection = some sel) (ha : m.at? sel.path = some v) :
    ∃ text, Model.clipping m = some text ∧ (GidText.load others text).map (·.root) = .ok (some v) :=
  Laws.copied_reads m sel v others hs ha

/-- **4.2 A value pasted in an empty place is there**: pasting a parsed
document at a writable, non-cyclic pending hole places its root value there. -/
theorem pasted_value (m : Model) (sel : Selection) (text : String) (clip : Document) (v : Value)
    (hs : m.selection = some sel) (hed : sel.editing = none) (hstage : sel.stage = .pending)
    (hroot : clip.root = some v) (hwr : m.doc.writable m.library sel.path = true)
    (hset : (m.doc.set sel.path v).isSome = true) (hacyc : Laws.AcyclicAt m.doc sel.path) :
    (Model.pasted m text (some clip)).at? sel.path = some v :=
  Laws.pasted_value m sel text clip v hs hed hstage hroot hwr hset hacyc

/-- **4.4 A copied line, pasted in a line, puts its text there**. -/
theorem pasted_line (m : Model) (sel : Selection) (caret : Nat) (rested : Bool)
    (text : String) (clip : Document) (v : Value) (s : String)
    (hs : m.selection = some sel) (he : sel.editing = some (.line caret caret rested))
    (hroot : clip.root = some v) (hline : Model.lineOf v = some s)
    (hnolf : ∀ c ∈ s.toList, c ≠ '\n' ∧ c ≠ '\r') :
    let made := Model.pasted m text (some clip)
    (made.selection.bind fun now => now.editing.map (made.typedIn now)) =
      some ((m.typedIn sel (.line caret caret rested)).put s) :=
  Laws.pasted_line m sel caret rested text clip v s hs he hroot hline hnolf

/-! ## 8. Pure Outside Protocol Laws (Files & Cut-then-Paste) -/

/-- **Save then open gives the exact same document**, clears `dirty`, `prompt`,
and `openAsked`, and records the opened path. -/
theorem save_then_open_doc (m m' : Model) (path : String) (others : List (String × CellId)) :
    let out := Protocol.openText m' path (.ok (Protocol.savePayload m)) others
    out.doc = m.doc ∧ out.dirty = false ∧ out.file = some path ∧
      out.prompt = none ∧ out.openAsked = none :=
  Protocol.save_then_open_doc m m' path others

/-- **Successful save clears `dirty` and preserves `doc`**. -/
theorem save_ok_clears_dirty (m : Model) (path : String) :
    let out := Protocol.saved m path (.ok ())
    out.doc = m.doc ∧ out.dirty = false ∧ out.file = some path ∧
      out.prompt = none ∧ out.saveAsked = none :=
  Protocol.save_ok_clears_dirty m path

/-- **Failed save leaves `doc` untouched and `dirty` unchanged** (so a dirty
document stays dirty) and shows the error prompt. -/
theorem save_err_keeps_dirty (m : Model) (path err : String) :
    let out := Protocol.saved m path (.error err)
    out.doc = m.doc ∧ out.dirty = m.dirty ∧ out.file = m.file ∧
      out.saveAsked = none ∧ out.prompt = some (.path true (.of path) (some err)) :=
  Protocol.save_err_keeps_dirty m path err

/-- **Failed open leaves the document untouched** (`doc`, `dirty`, `file`,
`undo`, `redo` all unchanged) and shows the error prompt. -/
theorem open_err_keeps_doc (m : Model) (path err : String) :
    let out := Protocol.opened m path (.error err)
    out.doc = m.doc ∧ out.dirty = m.dirty ∧ out.file = m.file ∧
      out.undo = m.undo ∧ out.redo = m.redo ∧
      out.openAsked = none ∧ out.prompt = some (.path false (.of path) (some err)) :=
  Protocol.open_err_keeps_doc m path err

/-- **Cut then paste restores the exact document**: cutting a selected value at
a writable, non-cyclic inner path whose deletion leaves a pending hole copies
valid GID text, and pasting that parsed clipboard text back restores `doc`
identically. -/
theorem cut_then_paste_restores (r : Model.Reading) (m : Model) (sel : Selection) (v : Value)
    (l : Location)
    (hs : m.selection = some sel) (hed : sel.editing = none) (hstage : sel.stage = .edge)
    (hprompt : m.prompt = none) (hwr : m.doc.writable m.library sel.path = true)
    (hat : m.doc.at? sel.path = some v) (hloc : m.doc.location? sel.path = some l)
    (hsteps : l.steps ≠ []) (hlands : m.doc.lands l = true)
    (hacyc : Laws.AcyclicAt m.doc sel.path)
    (hhole : ∀ made : Model, made.doc = m.doc.written l none → made.library = m.library →
      Model.holeDrawn made sel.path = true) :
    let cut := Model.perform r m .cut
    ∃ text clip,
      cut.copied = some text ∧
      GidText.load [] text = .ok clip ∧
      (Protocol.paste (Protocol.copyDelivered cut) text (some clip)).doc = m.doc :=
  Protocol.cut_then_paste_restores r m sel v l hs hed hstage hprompt hwr hat hloc hsteps hlands hacyc hhole

end Progred.Spec
