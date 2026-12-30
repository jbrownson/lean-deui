import Progred.Window

/-!
# Whole-Event Behavioral Proof Machinery

Proves the structural invariants that lift Progred's per-helper laws
(`Progred/Model.lean`, `Progred/Editing.lean`) up to whole `Window.step`
events:

- Every event handler preserves `m.base`, so `Editor.emitted_all` ties
  `(w.edited m.emitted).m` directly back to `m.taken`.
- Every single event satisfies `Accounted` (undo knows of every document
  change), `run_joins` (`typingRun = true → undo ≠ []`), `asked_first`
  (never quits with unsaved changes unasked), and `one_open` (never has
  both a menu and a prompt open).
- Dedicated proofs for `settled_doc`, `moving_doc`, `undo_redo`,
  `escape_leaves`, `scroll_within`, `text_written`, `pasted_value`, and
  `pasted_line`.

Public, human-readable product laws are re-exported in `Progred/Spec.lean`.
-/

namespace Progred.Laws

open Deui Deui.Boxes Progred Progred.Boxed

/-! ## 1. Core Transition Predicates -/

/-- An event that is one atomic user action (not a multi-character text burst,
which corresponds to several keystrokes of a typing run). -/
def single : App.Event → Prop
  | .text t => t.length ≤ 1
  | _ => True

/-- Undo and redo as two sequences of actual documents, nearest first.
An ordinary step pushes, typing can extend the most recent step, and
undo and redo transfer the current document between the two sequences.
Only New can clear both stacks here. Files and examples open outside. -/
inductive Accounted (a b : Model) : Prop
  | nothing (doc : b.doc = a.doc) (undo : b.undo = a.undo) (redo : b.redo = a.redo)
  | step (past : b.past = a.doc :: a.past) (redo : b.redo = []) (back : b.undone.sameDoc a)
  | joined (run : a.typingRun = true) (active : a.undo ≠ []) (past : b.past = a.past)
      (redo : b.redo = []) (back : b.undone.sameDoc a.undone)
  | undone (past : a.past = b.doc :: b.past) (future : b.future = a.doc :: a.future)
      (is : b.sameDoc a.undone) (again : b.redone.sameDoc a)
  | redone (past : b.past = a.doc :: a.past) (future : a.future = b.doc :: b.future)
      (is : b.sameDoc a.redone) (back : b.undone.sameDoc a)
  | new (doc : b.doc = {}) (undo : b.undo = []) (redo : b.redo = [])
      (asked : a.dirty = false ∨ ∃ card, a.prompt = some (.discard .new card))

/-- A transition that leaves document, folds, undo/redo, dirty, quitAsked,
menu, prompt, and base untouched, and never turns `typingRun` from `false` to `true`. -/
structure SilentStep (a b : Model) : Prop where
  base : b.base = a.base
  doc : b.doc = a.doc
  folds : b.folds = a.folds
  undo : b.undo = a.undo
  redo : b.redo = a.redo
  dirty : b.dirty = a.dirty
  quitAsked : b.quitAsked = a.quitAsked
  menu : b.menu = a.menu
  prompt : b.prompt = a.prompt
  typingRun : b.typingRun = true → a.typingRun = true

/-- Like `SilentStep`, except `folds` may change (for `unfolded`, `settle`,
`within`, `peer`, `toggleFold`). -/
structure FoldStep (a b : Model) : Prop where
  base : b.base = a.base
  doc : b.doc = a.doc
  undo : b.undo = a.undo
  redo : b.redo = a.redo
  dirty : b.dirty = a.dirty
  quitAsked : b.quitAsked = a.quitAsked
  menu : b.menu = a.menu
  prompt : b.prompt = a.prompt
  typingRun : b.typingRun = true → a.typingRun = true

/-- Bundled behavioral invariants satisfied by every pure single-event handler. -/
structure ValidStep (a b : Model) : Prop where
  base : b.base = a.base
  accounted : Accounted a b
  runJoins : (a.typingRun = true → a.undo ≠ []) → b.typingRun = true → b.undo ≠ []
  askedFirst : a.dirty = true → a.prompt = none → a.quitAsked = false → b.quitAsked = false
  oneOpen : (a.menu = none ∨ a.prompt = none) → (b.menu = none ∨ b.prompt = none)

namespace SilentStep

theorem refl (a : Model) : SilentStep a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩

theorem trans {a b c : Model} (ab : SilentStep a b) (bc : SilentStep b c) : SilentStep a c :=
  ⟨bc.base.trans ab.base, bc.doc.trans ab.doc, bc.folds.trans ab.folds,
   bc.undo.trans ab.undo, bc.redo.trans ab.redo, bc.dirty.trans ab.dirty,
   bc.quitAsked.trans ab.quitAsked, bc.menu.trans ab.menu, bc.prompt.trans ab.prompt,
   fun h => ab.typingRun (bc.typingRun h)⟩

theorem sameDoc {a b : Model} (h : SilentStep a b) : b.sameDoc a :=
  ⟨congrArg (·.root) h.doc, fun k => congrArg (·.cells[k]?) h.doc, h.folds⟩

theorem toFold {a b : Model} (h : SilentStep a b) : FoldStep a b :=
  ⟨h.base, h.doc, h.undo, h.redo, h.dirty, h.quitAsked, h.menu, h.prompt, h.typingRun⟩

theorem toValid {a b : Model} (h : SilentStep a b) : ValidStep a b where
  base := h.base
  accounted := .nothing h.doc h.undo h.redo
  runJoins := fun hr ht => h.undo ▸ hr (h.typingRun ht)
  askedFirst := fun _ _ hq => h.quitAsked.trans hq
  oneOpen := fun ho => by rw [h.menu, h.prompt]; exact ho

end SilentStep

namespace FoldStep

theorem refl (a : Model) : FoldStep a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩

theorem trans {a b c : Model} (ab : FoldStep a b) (bc : FoldStep b c) : FoldStep a c :=
  ⟨bc.base.trans ab.base, bc.doc.trans ab.doc, bc.undo.trans ab.undo, bc.redo.trans ab.redo,
   bc.dirty.trans ab.dirty, bc.quitAsked.trans ab.quitAsked, bc.menu.trans ab.menu,
   bc.prompt.trans ab.prompt, fun h => ab.typingRun (bc.typingRun h)⟩

theorem toValid {a b : Model} (h : FoldStep a b) : ValidStep a b where
  base := h.base
  accounted := .nothing h.doc h.undo h.redo
  runJoins := fun hr ht => h.undo ▸ hr (h.typingRun ht)
  askedFirst := fun _ _ hq => h.quitAsked.trans hq
  oneOpen := fun ho => by rw [h.menu, h.prompt]; exact ho

end FoldStep

private theorem Accounted.after {a b c : Model} (ab : Accounted a b) (same : c.sameDoc b)
    (undo : c.undo = b.undo) (redo : c.redo = b.redo) : Accounted a c := by
  have hu := Model.undone_sameDoc same undo
  have hr := Model.redone_sameDoc same redo
  have p : c.past = b.past := by rw [Model.past, Model.past, undo, same.doc]
  have f : c.future = b.future := by rw [Model.future, Model.future, redo, same.doc]
  cases ab with
  | nothing d u r => exact .nothing (same.doc.trans d) (undo.trans u) (redo.trans r)
  | step u r back => exact .step (p.trans u) (redo.trans r) (hu.trans back)
  | joined run active u r back => exact .joined run active (p.trans u) (redo.trans r) (hu.trans back)
  | undone u r is again => exact .undone (by rw [p, same.doc, u]) (f.trans r) (same.trans is) (hr.trans again)
  | redone u r is back => exact .redone (p.trans u) (by rw [f, same.doc, r]) (same.trans is) (hu.trans back)
  | new d u r asked => exact .new (same.doc.trans d) (undo.trans u) (redo.trans r) asked

private theorem Accounted.before {a b c : Model} (bc : Accounted b c) (same : b.sameDoc a)
    (undo : b.undo = a.undo) (redo : b.redo = a.redo) (run : b.typingRun = true → a.typingRun = true)
    (dirty : b.dirty = a.dirty) (prompt : b.prompt = a.prompt) : Accounted a c := by
  have hu := Model.undone_sameDoc same undo
  have hr := Model.redone_sameDoc same redo
  have p : b.past = a.past := by rw [Model.past, Model.past, undo, same.doc]
  have f : b.future = a.future := by rw [Model.future, Model.future, redo, same.doc]
  cases bc with
  | nothing d u r => exact .nothing (d.trans same.doc) (u.trans undo) (r.trans redo)
  | step u r back => exact .step (by rw [u, p, same.doc]) r (back.trans same)
  | joined t active u r back => exact .joined (run t) (undo ▸ active) (u.trans p) r (back.trans hu)
  | undone u r is again => exact .undone (p.symm.trans u) (by rw [r, f, same.doc]) (is.trans hu) (again.trans same)
  | redone u r is back => exact .redone (by rw [u, p, same.doc]) (f.symm.trans r) (is.trans hr) (back.trans same)
  | new d u r asked => exact .new d u r (by rw [← dirty, ← prompt]; exact asked)

theorem Accounted.trans_silent {a b c : Model} (ab : Accounted a b) (bc : SilentStep b c) : Accounted a c :=
  ab.after bc.sameDoc bc.undo bc.redo

theorem ValidStep.trans_silent {a b c : Model} (ab : ValidStep a b) (bc : SilentStep b c) : ValidStep a c where
  base := bc.base.trans ab.base
  accounted := ab.accounted.trans_silent bc
  runJoins := fun hr ht => bc.undo ▸ ab.runJoins hr (bc.typingRun ht)
  askedFirst := fun hd hp hq => bc.quitAsked.trans (ab.askedFirst hd hp hq)
  oneOpen := fun ho => by rw [bc.menu, bc.prompt]; exact ab.oneOpen ho

theorem Accounted.silent_trans {a b c : Model} (ab : SilentStep a b) (bc : Accounted b c) : Accounted a c :=
  bc.before ab.sameDoc ab.undo ab.redo ab.typingRun ab.dirty ab.prompt

theorem ValidStep.silent_trans {a b c : Model} (ab : SilentStep a b) (bc : ValidStep b c) : ValidStep a c where
  base := bc.base.trans ab.base
  accounted := Accounted.silent_trans ab bc.accounted
  runJoins := fun hr ht => bc.runJoins (fun hbt => ab.undo ▸ hr (ab.typingRun hbt)) ht
  askedFirst := fun hd hp hq => bc.askedFirst (ab.dirty.trans hd) (ab.prompt.trans hp) (ab.quitAsked.trans hq)
  oneOpen := fun ho => bc.oneOpen (by rw [ab.menu, ab.prompt]; exact ho)

/-- Same document/undo/menu/prompt fields, ignoring `base` and `log` (used to
transfer invariants through `Model.taken` and `Window.settled`). -/
structure DocSame (a b : Model) : Prop where
  doc : b.doc = a.doc
  folds : b.folds = a.folds
  undo : b.undo = a.undo
  redo : b.redo = a.redo
  dirty : b.dirty = a.dirty
  quitAsked : b.quitAsked = a.quitAsked
  menu : b.menu = a.menu
  prompt : b.prompt = a.prompt
  typingRun : b.typingRun = true → a.typingRun = true

theorem DocSame.trans {a b c : Model} (ab : DocSame a b) (bc : DocSame b c) : DocSame a c :=
  ⟨bc.doc.trans ab.doc, bc.folds.trans ab.folds, bc.undo.trans ab.undo, bc.redo.trans ab.redo,
   bc.dirty.trans ab.dirty, bc.quitAsked.trans ab.quitAsked, bc.menu.trans ab.menu,
   bc.prompt.trans ab.prompt, fun h => ab.typingRun (bc.typingRun h)⟩

theorem DocSame.sameDoc {a b : Model} (h : DocSame a b) : b.sameDoc a :=
  ⟨congrArg (·.root) h.doc, fun k => congrArg (·.cells[k]?) h.doc, h.folds⟩

theorem Accounted.trans_docSame {a b c : Model} (ab : Accounted a b) (bc : DocSame b c) : Accounted a c :=
  ab.after bc.sameDoc bc.undo bc.redo

theorem Accounted.docSame_trans {a b c : Model} (ab : DocSame a b) (bc : Accounted b c) : Accounted a c :=
  bc.before ab.sameDoc ab.undo ab.redo ab.typingRun ab.dirty ab.prompt

theorem ValidStep.refl (a : Model) : ValidStep a a := (SilentStep.refl a).toValid

/-- A `Model.write` with `typing = false` followed by any `FoldStep` (such as
`unfolded`, `settle`, `rest`, `openAt`) is a `ValidStep`. -/
theorem write_false_fold_valid {m made out : Model} {ws : List Model.Write}
    (hw : m.write ws false = some made) (hf : FoldStep made out) : ValidStep m out := by
  simp only [Model.write, Option.map_eq_some_iff] at hw
  obtain ⟨places, _, rfl⟩ := hw
  let cs := places.map fun (l, v) => Change.write l v
  refine ⟨hf.base.trans (Model.enact_base m cs false), ?_, ?_, ?_, ?_⟩
  · refine .step (by rw [Model.past, hf.doc, hf.undo]; exact Model.enact_past m cs false (Or.inl rfl))
      (hf.redo.trans (Model.enact_redo m cs false)) ?_
    exact Model.enact_undone_of_doc m out cs false (Or.inl rfl) hf.doc hf.undo
  · intro _ ht
    have htf : (m.enact cs false).typingRun = true := hf.typingRun ht
    rw [Model.enact_typingRun] at htf; cases htf
  · intro _ _ hq
    exact hf.quitAsked.trans ((Model.enact_quitAsked m cs false).trans hq)
  · intro ho
    rw [hf.menu, hf.prompt, Model.enact_menu, Model.enact_prompt]
    exact ho

/-- A `Model.write` with `typing = true` (e.g. `writeLine`) is a `ValidStep`. -/
theorem write_true_valid {m made : Model} {ws : List Model.Write}
    (hw : m.write ws true = some made) : ValidStep m made := by
  simp only [Model.write, Option.map_eq_some_iff] at hw
  obtain ⟨places, _, rfl⟩ := hw
  let cs := places.map fun (l, v) => Change.write l v
  refine ⟨Model.enact_base m cs true, ?_, ?_, ?_, ?_⟩
  · cases hrun : m.typingRun with
    | false =>
      exact .step (Model.enact_past m cs true (Or.inl (by simp [hrun])))
        (Model.enact_redo m cs true)
        (Model.enact_undone_of_doc m (m.enact cs true) cs true (Or.inl (by simp [hrun])) rfl rfl)
    | true =>
      cases hu : m.undo with
      | nil =>
        exact .step (Model.enact_past m cs true (Or.inr hu))
          (Model.enact_redo m cs true)
          (Model.enact_undone_of_doc m (m.enact cs true) cs true (Or.inr hu) rfl rfl)
      | cons step rest =>
        have hj := Model.enact_joined m cs step rest hrun hu
        exact .joined hrun (by simp [hu]) (Model.joined_past m cs step rest hrun hu) rfl hj.1
  · intro _ _
    exact Model.enact_undo_ne_nil m cs true
  · intro _ _ hq
    exact (Model.enact_quitAsked m cs true).trans hq
  · intro ho
    rw [Model.enact_menu, Model.enact_prompt]
    exact ho

theorem undone_valid (m : Model) : ValidStep m m.undone := by
  cases hu : m.undo with
  | nil =>
    have h : m.undone = m := by unfold Model.undone; rw [hu]
    rw [h]; exact ValidStep.refl m
  | cons step rest =>
    have hne : m.undo ≠ [] := by rw [hu]; simp
    refine ⟨Model.undone_base m, ?_, ?_, ?_, ?_⟩
    · exact .undone (m.past_undo hne) (m.future_undo hne) (Model.sameDoc.refl _) (Model.undone_redone m step rest hu)
    · intro _ ht
      rw [Model.undone_typingRun m hne] at ht; cases ht
    · intro _ _ hq
      exact (Model.undone_quitAsked m).trans hq
    · intro ho
      rw [Model.undone_menu, Model.undone_prompt]
      exact ho

theorem redone_valid (m : Model) : ValidStep m m.redone := by
  cases hr : m.redo with
  | nil =>
    have h : m.redone = m := by unfold Model.redone; rw [hr]
    rw [h]; exact ValidStep.refl m
  | cons step rest =>
    have hne : m.redo ≠ [] := by rw [hr]; simp
    refine ⟨Model.redone_base m, ?_, ?_, ?_, ?_⟩
    · exact .redone (m.past_redo hne) (m.future_redo hne) (Model.sameDoc.refl _) (Model.redone_undone m step rest hr)
    · intro _ ht
      rw [Model.redone_typingRun m hne] at ht; cases ht
    · intro _ _ hq
      exact (Model.redone_quitAsked m).trans hq
    · intro ho
      rw [Model.redone_menu, Model.redone_prompt]
      exact ho

theorem new_valid (m : Model) (clean : m.dirty = false) : ValidStep m (m.opened {} none) where
  base := Model.opened_base m {} none
  accounted := .new rfl rfl rfl (Or.inl clean)
  runJoins := fun _ ht => by simp [Model.opened] at ht
  askedFirst := fun _ _ hq => hq
  oneOpen := fun ho => ho

/-! ## 2. Silent & Valid Lemmas for Editing & Moves Helpers -/

theorem change_silent (m : Model) (c : Change) (h : c.ofDocument = false) (hf : ∀ fs, c ≠ .folds fs) :
    SilentStep m (m.change c h) := by
  cases c with
  | select _ | results _ | layouts _ | preset _ | focus _ | projectionErrors _ | libraryView _ _ =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
  | folds fs => exact absurd rfl (hf fs)
  | write _ _ | document _ _ _ => simp [Change.ofDocument] at h

theorem selecting_silent (m : Model) (sel : Option Selection) : SilentStep m (m.selecting sel) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩

theorem folding_fold (m : Model) (fs : List (Path × Bool)) : FoldStep m (m.folding fs) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩

theorem rest_silent (m : Model) (path : Path) : SilentStep m (m.rest path) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => by simp [Model.rest] at h⟩

theorem openAt_silent (m : Model) (path : Path) (stage : Stage := .pending) (text : String := "")
    (label : Option String := none) (insertedBefore := false) :
    SilentStep m (m.openAt path stage text label insertedBefore) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => by simp [Model.openAt] at h⟩

private theorem withFresh_valid (m : Model) (make : CellId → Model → Model)
    (ok : ∀ id next, ValidStep next (make id next)) : ValidStep m (m.withFresh make) := by
  unfold Model.withFresh
  cases m.ids with
  | nil => exact ValidStep.refl m
  | cons id rest =>
    have silent : SilentStep m {m with ids := rest} := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => h⟩
    exact ValidStep.silent_trans silent (ok id _)

theorem select_silent (m : Model) (o : Occ) (start : Bool := false) : SilentStep m (m.select o start) := by
  unfold Model.select
  cases o.kind <;> dsimp only
  all_goals first
    | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => by simp at h⟩
    | (split
       · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => by simp at h⟩
       · exact SilentStep.refl m)

theorem caretIn_silent (m : Model) : SilentStep m (Model.caretIn m) := by
  unfold Model.caretIn
  cases m.selection with
  | none => exact SilentStep.refl m
  | some sel =>
    dsimp only
    split
    · exact selecting_silent m _
    · exact SilentStep.refl m

theorem unfolded_fold (m : Model) (path : Path) : FoldStep m (m.unfolded path) := by
  unfold Model.unfolded
  split
  · exact folding_fold m _
  · exact FoldStep.refl m

theorem settle_fold (m : Model) (path : Path) (fuel : Nat) : FoldStep m (m.settle path fuel) := by
  induction fuel generalizing m path with
  | zero => exact (rest_silent m path).toFold
  | succ fuel ih =>
    unfold Model.settle
    cases m.at? path with
    | none => exact (rest_silent m path).toFold
    | some v =>
      cases v with
      | cell c =>
        dsimp only
        split
        · exact (folding_fold m _).trans (ih _ _)
        · exact (rest_silent m path).toFold
      | blob _ => exact (rest_silent m path).toFold
      | list items =>
        cases items with
        | nil => exact (openAt_silent m _).toFold
        | cons _ _ _ _ => exact (rest_silent m path).toFold
      | record fields =>
        dsimp only
        split
        · split
          · exact (openAt_silent m _).toFold
          · split
            · exact ih m _
            · exact (rest_silent m _).toFold
        · split
          · exact (openAt_silent m _ _).toFold
          · exact (rest_silent m path).toFold

theorem within_fold (m : Model) (path : Path) (first : Bool) (fuel : Nat) :
    FoldStep m (Model.within m path first fuel) := by
  induction fuel generalizing m path with
  | zero => exact FoldStep.refl m
  | succ fuel ih =>
    unfold Model.within
    cases m.at? path with
    | none => exact FoldStep.refl m
    | some v =>
      cases v with
      | record _ => exact (openAt_silent m _ _).toFold
      | list _ => exact (openAt_silent m _).toFold
      | cell _ =>
        dsimp only
        split
        · exact (folding_fold m _).trans (ih _ _)
        · exact (openAt_silent m _).toFold
      | blob _ => exact FoldStep.refl m

theorem peer_fold (m : Model) (path : Path) (before : Bool) : FoldStep m (Model.peer m path before) := by
  induction hlen : path.length using Nat.strongRecOn generalizing path with
  | _ n ih =>
    unfold Model.peer
    split
    · exact (openAt_silent m _ (insertedBefore := before)).toFold
    · next holder _ h =>
      have hlt : holder.length < n := by
        subst hlen
        unfold Model.parent? at h
        cases hp : path.getLast? with
        | none => simp [hp] at h
        | some _ =>
          simp [hp] at h
          rw [← h.1, List.length_dropLast]
          cases path with
          | nil => simp at hp
          | cons _ _ => simp
      split
      · exact ih _ hlt holder rfl
      · exact (openAt_silent m _ _).toFold
    · next holder h =>
      have hlt : holder.length < n := by
        subst hlen
        unfold Model.parent? at h
        cases hp : path.getLast? with
        | none => simp [hp] at h
        | some _ =>
          simp [hp] at h
          rw [← h.1, List.length_dropLast]
          cases path with
          | nil => simp at hp
          | cons _ _ => simp
      exact ih _ hlt holder rfl
    · exact within_fold m path false 32

theorem put_valid (m : Model) (path : Path) (v : Value) : ValidStep m (m.put path v) := by
  unfold Model.put
  cases hw : m.write (m.labelWrites path ++ [.set path v]) with
  | none => exact ValidStep.refl m
  | some made =>
    exact write_false_fold_valid hw ((unfolded_fold made path).trans (settle_fold _ _ 32))

theorem putNew_valid (m : Model) (path : Path) (kind : CellId) : ValidStep m (m.putNew path kind) := by
  unfold Model.putNew
  dsimp only
  split
  · apply withFresh_valid
    intro id next
    split
    · rename_i made hw
      exact write_false_fold_valid hw ((unfolded_fold made path).trans (settle_fold _ _ 32))
    · exact ValidStep.refl next
  · exact put_valid m path _

theorem customOfferOf_valid (m : Model) (path : Path) (v : Value) :
    ValidStep m ((Model.customOfferOf m path v).take m) := by
  unfold Model.customOfferOf
  cases v with
  | cell c =>
    dsimp only
    split
    · exact putNew_valid m path c
    · dsimp only
      cases hw : m.write (m.labelWrites path ++ [.set path (.cell c)]) with
      | none => exact ValidStep.refl m
      | some made =>
        exact write_false_fold_valid hw ((unfolded_fold made path).trans (rest_silent _ path).toFold)
  | blob _ | list _ | record _ => exact put_valid m path _

theorem customOffers_valid (m : Model) (path : Path) {o : Model.Offer}
    (h : o ∈ Model.customOffers m path) : ValidStep m (o.take m) := by
  unfold Model.customOffers at h
  simp only [List.mem_map] at h
  obtain ⟨v, _, rfl⟩ := h
  exact customOfferOf_valid m path v

theorem basicOffers_valid (m : Model) (path : Path) {o : Model.Offer}
    (h : o ∈ Model.basicOffers path) : ValidStep m (o.take m) := by
  unfold Model.basicOffers at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact put_valid m path _
  · exact put_valid m path _
  · exact withFresh_valid m _ (fun id next => put_valid next path (.cell id))

theorem templates_valid (m : Model) {o : Model.Offer} (h : o ∈ m.templates) :
    ValidStep m (o.take m) := by
  obtain ⟨⟨name, value⟩, _, rfl⟩ := List.mem_map.mp h
  exact put_valid m [] value

private theorem mem_searchOffers {o : Model.Offer} {q : String} {ts bs ks cs : List Model.Offer}
    (h : o ∈ Model.searchOffers q ts bs ks cs) : o ∈ ts ∨ o ∈ bs ∨ o ∈ ks ∨ o ∈ cs := by
  rw [Model.searchOffers_eq] at h
  dsimp only at h
  split at h <;> simp only [Model.mem_exactOffers, List.mem_append, List.mem_filter] at h <;> grind

private theorem mem_matchingOffers {o : Model.Offer} {q : String} {os : List Model.Offer}
    (h : o ∈ Model.matchingOffers q os) : o ∈ os := by
  unfold Model.matchingOffers at h
  split at h
  · exact h
  · simpa using mem_searchOffers h

theorem chooseFunction_valid (m : Model) (path : Path) (c : CellId) :
    ValidStep m (m.chooseFunction path c) := by
  unfold Model.chooseFunction
  dsimp only
  split
  · exact ValidStep.refl m
  · next made hw =>
    apply write_false_fold_valid hw
    split
    · exact (openAt_silent made _).toFold
    · exact (rest_silent made _).toFold

theorem functionOffers_valid (m : Model) (site : Model.FunctionSite) (path : Path)
    (c : CellId) (name : String) {o : Model.Offer}
    (h : o ∈ Model.functionOffers site path c name) : ValidStep m (o.take m) := by
  have href : ValidStep m ((Model.referenceOffer path c name "function").take m) := by
    unfold Model.referenceOffer
    dsimp only
    split
    · next made hw => exact write_false_fold_valid hw ((unfolded_fold made path).trans (rest_silent _ path).toFold)
    · exact ValidStep.refl m
  cases site <;> simp only [Model.functionOffers, List.mem_cons, List.not_mem_nil, or_false] at h
  · subst o; exact chooseFunction_valid m path c
  · rcases h with rfl | rfl
    · exact href
    · exact put_valid m path _
  · rcases h with rfl | rfl
    · exact put_valid m path _
    · exact href

theorem contextualOffers_valid (m : Model) (path : Path) (query : String) (choices : List Model.Offer)
    (valid : ∀ x ∈ choices, ValidStep m (x.take m)) {o : Model.Offer}
    (h : o ∈ m.contextualOffers path query choices) : ValidStep m (o.take m) := by
  unfold Model.contextualOffers at h
  split at h
  · rcases List.mem_append.mp h with h | h <;> exact valid o (List.mem_filter.mp h).1
  rcases List.mem_append.mp h with h | h
  · exact valid o h
  unfold Model.symbolOffers at h
  split at h
  · cases h
  split at h
  · simp only [List.mem_singleton] at h; subst o; exact putNew_valid m path Kinds.evaluation
  split at h
  · cases h
  · exact functionOffers_valid m _ path _ _ h

theorem queriedOffers_valid (m : Model) (path : Path) (query : String) {o : Model.Offer}
    (h : o ∈ Model.queriedOffers m path query) : ValidStep m (o.take m) := by
  unfold Model.queriedOffers at h
  dsimp only at h
  split at h
  · simp only [List.mem_singleton] at h; subst h; exact put_valid m path _
  · split at h
    · simp only [List.mem_singleton] at h; subst h; exact put_valid m path _
    · split at h
      · obtain ⟨⟨k, _⟩, _, rfl⟩ := List.mem_map.mp (mem_matchingOffers h)
        exact put_valid m path _
      · have hcustom : ∀ x ∈ Model.matchingOffers query (Model.customOffers m path),
            ValidStep m (x.take m) := by
          intro x hx
          exact customOffers_valid m path (mem_matchingOffers hx)
        have hkinds : ∀ x ∈ (Model.kindsOffered m).map fun (k, name) =>
            (⟨name, "record", .construct k, none, fun m => m.putNew path k⟩ : Model.Offer), ValidStep m (x.take m) := by
          intro x hx
          simp only [List.mem_map] at hx
          obtain ⟨⟨k, _⟩, _, rfl⟩ := hx
          exact putNew_valid m path k
        have hcells : ∀ x ∈ Model.cellOffers m path, ValidStep m (x.take m) := by
          intro x hx
          have href (c : CellId) : ∀ m : Model, ValidStep m (match m.write (m.labelWrites path ++ [.set path (.cell c)]) with
              | some made => (made.unfolded path).rest path | none => m) := by
            intro m
            cases hw : m.write (m.labelWrites path ++ [.set path (.cell c)]) with
            | none => exact ValidStep.refl m
            | some made => exact write_false_fold_valid hw ((unfolded_fold made path).trans (rest_silent _ path).toFold)
          simp only [Model.cellOffers, List.mem_append, List.mem_map, List.mem_flatMap] at hx
          rcases hx with (⟨⟨c, name⟩, _, rfl⟩ | ⟨c, _, rfl⟩) | ⟨⟨c, name, v⟩, _, hmem⟩
          · exact href c m
          · exact href c m
          dsimp only at hmem
          split at hmem
          · simp only [List.mem_singleton] at hmem; subst hmem; exact href c m
          · split at hmem
            · exact functionOffers_valid m _ path c name hmem
            · simp only [List.mem_singleton] at hmem; subst hmem; exact href c m
        have hnamed : ∀ x ∈ (if query.isEmpty || Model.oversizedInteger path query || Model.blobQuery path query then [] else [⟨query, "", .namedCell, none, fun m =>
            m.withFresh fun id m =>
            match m.write (m.labelWrites path ++ [.define id (Builtin.named query), .set path (.cell id)]) with
            | some made => (made.unfolded path).rest path
            | none => m⟩] : List Model.Offer), ValidStep m (x.take m) := by
          intro x hx
          split at hx
          · cases hx
          · simp only [List.mem_singleton] at hx; subst hx
            dsimp only
            apply withFresh_valid
            intro id next
            cases hw : next.write (next.labelWrites path ++ [.define id (Builtin.named query), .set path (.cell id)]) with
            | none => exact ValidStep.refl next
            | some made =>
              exact write_false_fold_valid hw ((unfolded_fold made path).trans (rest_silent _ path).toFold)
        have htext : ∀ x ∈ (if query.isEmpty || Model.oversizedInteger path query || Model.blobQuery path query then [] else [⟨"\"" ++ query ++ "\"", "text", .insert, none, fun m => m.put path (Value.text query)⟩] : List Model.Offer),
            ValidStep m (x.take m) := by
          intro x hx
          split at hx
          · cases hx
          · simp only [List.mem_singleton] at hx; subst hx; exact put_valid m path _
        have hchoices : ∀ x ∈ Model.searchOffers query (if m.starting path then m.templates else [])
            (Model.basicOffers path) ((Model.kindsOffered m).map fun (k, name) =>
              ⟨name, "record", .construct k, none, fun m => m.putNew path k⟩) (Model.cellOffers m path),
            ValidStep m (x.take m) := by
          intro x hx
          rcases mem_searchOffers hx with ht | hb | hk | hc
          · split at ht
            · exact templates_valid m ht
            · cases ht
          · exact basicOffers_valid m path hb
          · exact hkinds x hk
          · exact hcells x hc
        simp only [List.mem_append] at h
        rcases h with hmain | htail
        · split at hmain <;> simp only [List.mem_append] at hmain
          · rcases hmain with (h1 | h2) | h3
            · exact hnamed o h1
            · exact hcustom o h2
            · exact contextualOffers_valid m path query _ hchoices h3
          · rcases hmain with ((h1 | h2) | h3) | h4
            · rcases h1 with (h | h) | h
              · cases hp : Model.parseNat? query <;> simp [hp] at h
                subst h; exact put_valid m path _
              · cases hp : Model.parseFloat? query <;> simp [hp] at h
                subst h; exact put_valid m path _
              · cases hp : Model.parseBlob? query <;> simp [hp] at h
                subst h; exact put_valid m path _
            · exact hcustom o h2
            · exact contextualOffers_valid m path query _ hchoices h3
            · exact hnamed o h4
        · exact htext o htail

theorem valueOffers_valid (m : Model) (path : Path) (query : String) {o : Model.Offer}
    (h : o ∈ Model.valueOffers m path query) : ValidStep m (o.take m) := by
  unfold Model.valueOffers at h
  split at h
  · simp only [Model.startOffers, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ((rfl | rfl) | h) | h
    · exact putNew_valid m [] Kinds.notebook
    · exact putNew_valid m [] Kinds.library
    · exact templates_valid m h
    · exact basicOffers_valid m [] h
  · exact queriedOffers_valid m path query h

theorem labelOffers_valid (m : Model) (path : Path) (query : String) {o : Model.Offer}
    (h : o ∈ Model.labelOffers m path query) : ValidStep m (o.take m) := by
  unfold Model.labelOffers at h
  cases hm : m.at? path with
  | none => simp [hm] at h
  | some v =>
    cases v with
    | cell _ | blob _ | list _ => simp [hm] at h
    | record fields =>
      simp only [hm, List.mem_append] at h
      rcases h with known | h4
      · have entry := mem_matchingOffers known
        simp only [List.mem_append] at entry
        rcases entry with (declared | label) | common
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp declared
          exact (openAt_silent m _).toValid
        · obtain ⟨⟨c, d⟩, _, heq⟩ := List.mem_filterMap.mp label
          dsimp only at heq
          split at heq
          · split at heq
            · cases heq
              exact (openAt_silent m _).toValid
            · cases heq
          · cases heq
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp common
          exact (openAt_silent m _).toValid
      · split at h4
        · cases h4
        · simp only [List.mem_singleton] at h4
          subst h4
          dsimp only [Model.beginField]
          apply withFresh_valid
          intro id next
          exact (openAt_silent next _ (label := some query)).toValid

theorem offers_valid (m : Model) {o : Model.Offer} (h : o ∈ Model.offers m) : ValidStep m (o.take m) := by
  unfold Model.offers at h
  cases hs : m.selection with
  | none => simp [hs] at h
  | some sel =>
    simp only [hs] at h
    cases he : sel.editing with
    | none => simp [he] at h
    | some e =>
      cases e with
      | line _ _ _ | draft _ => simp [he] at h
      | query typed _ =>
        simp only [he] at h
        split at h
        · exact labelOffers_valid m sel.path typed.text h
        · exact valueOffers_valid m sel.path typed.text ((Model.rankedOffers_perm _ _ _).mem_iff.mp h)

theorem commit_valid (m : Model) : ValidStep m (Model.commit m) := by
  unfold Model.commit
  cases hs : m.selection with
  | none => exact ValidStep.refl m
  | some sel =>
    cases sel with
    | mk path stage editing anchor =>
      cases editing with
      | none => exact ValidStep.refl m
      | some e =>
        dsimp only
        cases hg : (Model.offers m)[e.choice]? with
        | none => exact ValidStep.refl m
        | some o => exact offers_valid m (List.mem_of_getElem? hg)

theorem clickedOffer_valid (m : Model) (index : Nat) : ValidStep m (Model.clickedOffer m index) := by
  unfold Model.clickedOffer
  cases hs : m.selection with
  | none => exact ValidStep.refl m
  | some sel =>
    dsimp only
    cases he : sel.editing with
    | none => exact ValidStep.refl m
    | some e => exact ValidStep.silent_trans (selecting_silent m _) (commit_valid _)

theorem writeLine_valid (m : Model) (path : Path) (text : String) :
    ValidStep m (Model.writeLine m path text) := by
  unfold Model.writeLine
  dsimp only
  have hbind : ∀ ob : Option (List Model.Write),
      ValidStep m ((ob.bind fun b => m.write b (typing := true)).getD m) := by
    intro ob
    cases ob with
    | none => exact ValidStep.refl m
    | some b =>
      simp only [Option.bind_some]
      cases hw : m.write b (typing := true) with
      | none => exact ValidStep.refl m
      | some made => exact write_true_valid hw
  exact hbind _

theorem retype_valid (m : Model) (sel : Selection) (f : Deui.Field) (query : Bool) :
    ValidStep m (Model.retype m sel f query) := by
  unfold Model.retype
  cases query with
  | true => exact (selecting_silent m _).toValid
  | false => exact (writeLine_valid m sel.path f.text).trans_silent (selecting_silent _ _)

private theorem moveToRow_silent (r : Model.Reading) (m : Model) (sel : Selection) (e : Editing)
    (f : Deui.Field) (lines : List String) (row col dest : Nat) (shift : Bool) :
    SilentStep m (Model.moveToRow r m sel e f lines row col dest shift) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => by cases h⟩

private theorem endTyping_silent (m : Model) : SilentStep m { m with typingRun := false } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => by cases h⟩

private theorem clipboardEdit_valid (m : Model) (sel : Selection) (f : Deui.Field) (query : Bool) :
    ValidStep m (Model.clipboardEdit m sel f query) :=
  ValidStep.silent_trans (endTyping_silent m)
    ((retype_valid _ sel f query).trans_silent (endTyping_silent _))

theorem toggleFold_fold (m : Model) (path : Path) (c : CellId) :
    FoldStep m (Model.toggleFold m path c) :=
  folding_fold m _

theorem typed_valid (m : Model) (c : Char) : ValidStep m (m.typed c) := by
  unfold Model.typed
  cases hs : m.selection with
  | none => exact ValidStep.refl m
  | some sel =>
    dsimp only
    cases he : sel.editing with
    | some e =>
      dsimp only
      split
      · cases hf : (if m.starting sel.path then Model.basicOffers sel.path
            else m.valueOffers sel.path "").find? _ with
        | none => exact ValidStep.refl m
        | some o =>
          have hm := List.mem_of_find?_eq_some hf
          split at hm
          · exact basicOffers_valid m sel.path hm
          · exact valueOffers_valid m sel.path "" hm
      · exact retype_valid m sel _ e.picker
    | none =>
      dsimp only
      split
      · next v _ =>
        have hplace : ∀ p, SilentStep m (if (m.at? p).isSome then m.rest p else m.openAt p) := by
          intro p; split; exact rest_silent m p; exact openAt_silent m p
        have hfall : ValidStep m (
            if c == ':' && (((m.at? sel.path).bind (·.kind?)) == some Kinds.lambda) then
              (if (m.at? (sel.path ++ [.key Kinds.returns])).isSome then m.rest (sel.path ++ [.key Kinds.returns])
               else m.openAt (sel.path ++ [.key Kinds.returns]))
            else if !m.doc.writable m.library sel.path then m
            else if !m.allowsLine sel.path then m.selecting (some { sel with editing := some (Model.picker c.toString) })
            else match Model.lineOf v with
              | some text => Model.retype m sel (.of (text ++ c.toString))
              | none => m.selecting (some { sel with editing := some (Model.picker c.toString) })) := by
          split
          · exact (hplace _).toValid
          · split
            · exact ValidStep.refl m
            · split
              · exact (selecting_silent m _).toValid
              · split
                · exact retype_valid m sel _ false
                · exact (selecting_silent m _).toValid
        split
        · exact (toggleFold_fold m sel.path _).toValid
        · split
          · exact (hplace _).toValid
          · exact ValidStep.refl m
        · split
          · exact (hplace _).toValid
          · exact ValidStep.refl m
        · split
          · exact (folding_fold m _).toValid
          · split
            · exact ValidStep.refl m
            · exact hfall
      · split
        · exact ValidStep.refl m
        · split
          · cases hw : m.write [.set sel.path (Value.text c.toString)] with
            | none => exact ValidStep.refl m
            | some made =>
              simp only [Model.write, Option.map_eq_some_iff] at hw
              obtain ⟨places, _, rfl⟩ := hw
              let cs := places.map fun (l, v) => Change.write l v
              let out : Model := { ((m.enact cs false).unfolded sel.path).selecting (some { path := sel.path, editing := some (.line 1) }) with typingRun := true }
              have huf := unfolded_fold (m.enact cs false) sel.path
              have hdoc : out.doc = (m.enact cs false).doc := huf.doc
              have hu : out.undo = (m.enact cs false).undo := huf.undo
              refine ⟨huf.base.trans (Model.enact_base m cs false), ?_, ?_, ?_, ?_⟩
              · exact .step (by rw [Model.past, hdoc, hu]; exact Model.enact_past m cs false (Or.inl rfl))
                  (huf.redo.trans (Model.enact_redo m cs false))
                  (Model.enact_undone_of_doc m out cs false (Or.inl rfl) hdoc hu)
              · intro _ _
                rw [hu]; exact Model.enact_undo_ne_nil m cs false
              · intro _ _ hq
                exact huf.quitAsked.trans ((Model.enact_quitAsked m cs false).trans hq)
              · intro ho
                show ((m.enact cs false).unfolded sel.path).menu = none ∨ ((m.enact cs false).unfolded sel.path).prompt = none
                rw [huf.menu, huf.prompt, Model.enact_menu, Model.enact_prompt]
                exact ho
          · exact (openAt_silent m sel.path sel.stage c.toString).toValid

/-- A `Reading` whose `step` and `line` only move the selection. -/
structure ReadingSilent (r : Model.Reading) : Prop where
  step : ∀ m forward tab start, SilentStep m (r.step m forward tab start)
  line : ∀ m down, SilentStep m (r.line m down)

theorem arrowed_silent (m : Model) (page : Page) (arrow : Arrow) (start : Bool) :
    SilentStep m (arrowed m page arrow start) := by
  unfold arrowed
  split
  · split
    · exact select_silent m _ start
    · exact SilentStep.refl m
  · dsimp only
    split
    · exact select_silent m _ start
    · exact SilentStep.refl m

theorem tabAfterCommit_silent (r : Model.Reading) (hr : ReadingSilent r) (m : Model) (forward : Bool) :
    SilentStep m (Model.tabAfterCommit r m forward) := by
  unfold Model.tabAfterCommit
  split
  · exact SilentStep.refl m
  · dsimp only
    split
    · exact SilentStep.refl m
    · exact hr.step m forward true false

theorem tabbed_silent (m : Model) (page : Page) (forward : Bool) :
    SilentStep m (tabbed m page forward) := by
  unfold tabbed
  dsimp only
  split
  · exact select_silent m _
  · exact change_silent m (.select none) rfl (fun _ h => by cases h)

theorem boxed_reading_silent (laid : Model → Page) (l : Look) : ReadingSilent (Boxed.reading laid l) where
  step := fun m forward tab start => by
    show SilentStep m (if tab then tabbed m (laid m) forward else arrowed m (laid m) (if forward then .right else .left) start)
    split
    · exact tabbed_silent m (laid m) forward
    · exact arrowed_silent m (laid m) _ start
  line := fun m down => arrowed_silent m (laid m) _ _

theorem restDrawn_silent (r : Model.Reading) (m : Model) (path : Path) :
    SilentStep m (Model.restDrawn r m path) := by
  induction hlen : path.length using Nat.strongRecOn generalizing path with
  | _ n ih =>
    unfold Model.restDrawn
    dsimp only
    split
    · exact rest_silent m path
    split
    · exact selecting_silent m none
    · rename_i more
      cases path with
      | nil => simp at more
      | cons step rest => exact ih _ (by subst hlen; simp) _ rfl

theorem dropRawLine_silent (m : Model) : SilentStep m (Model.dropRawLine m) := by
  unfold Model.dropRawLine
  split
  · split
    · exact selecting_silent m _
    · exact SilentStep.refl m
  · exact SilentStep.refl m

theorem restIfHidden_silent (r : Model.Reading) (m : Model) : SilentStep m (Model.restIfHidden r m) := by
  unfold Model.restIfHidden
  dsimp only
  have h1 := dropRawLine_silent m
  cases hs : (Model.dropRawLine m).selection with
  | none => exact h1
  | some sel =>
    by_cases hd : r.drawn (Model.dropRawLine m) = true
    · simp only [hd, ite_true]; exact h1
    · simp only [hd]; exact SilentStep.trans h1 (restDrawn_silent r (Model.dropRawLine m) sel.path)

theorem restStepped_silent (r : Model.Reading) (m : Model) : SilentStep m (Model.restStepped r m) := by
  unfold Model.restStepped
  split
  · split
    · split
      · exact restDrawn_silent r m _
      · split
        · exact SilentStep.refl m
        · exact selecting_silent m none
    · split
      · exact SilentStep.refl m
      · exact restDrawn_silent r m _
  · exact SilentStep.refl m

theorem placed_valid (r : Model.Reading) {before after : Model} (h : ValidStep before after) :
    ValidStep before (Model.placed r before after) := by
  unfold Model.placed
  split
  · split
    · exact h
    · exact ValidStep.refl before
  · exact h

theorem stopTyping_silent (m : Model) (sel : Selection) : SilentStep m (Model.stopTyping m sel) := by
  unfold Model.stopTyping
  split
  · exact rest_silent m sel.path
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => by simp at h⟩

theorem leaving_silent (m : Model) (sel : Selection) :
    SilentStep m (Model.leaving m sel Model.stopTyping) := by
  unfold Model.leaving
  split
  · exact SilentStep.refl m
  · exact stopTyping_silent m sel

theorem leave_silent (r : Model.Reading) (m : Model) (sel : Selection) (backward := !sel.insertedBefore) :
    SilentStep m (Model.leave r m sel backward) := by
  unfold Model.leave
  split
  · split
    · exact rest_silent m sel.path
    · split
      · split
        · exact restDrawn_silent r m _
        · split
          · exact selecting_silent m none
          · exact restDrawn_silent r m _
      · exact restDrawn_silent r m _
  · exact selecting_silent m none

theorem delete_valid (r : Model.Reading) (m : Model) (sel : Selection) (backward := false) :
    ValidStep m (Model.delete r m sel backward) := by
  unfold Model.delete
  split
  · cases hw : m.write [.delete sel.path] with
    | none => exact ValidStep.refl m
    | some made =>
      have hpost : SilentStep made (if r.drawn (made.vacated sel.path) then
          made.vacated sel.path else made.selecting none) := by
        split
        · exact selecting_silent made _
        · exact selecting_silent made none
      exact write_false_fold_valid hw hpost.toFold
  · exact (leave_silent r m sel backward).toValid

theorem visit_silent (r : Model.Reading) (m : Model) (d : Visit) (trail : List Visit) :
    SilentStep m (Model.visit r m d trail) := by
  let moved := { m.change (.focus d.focus) with trail, reveal := true, typingRun := false }
  have same : SilentStep m moved :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by intro h; cases h⟩
  unfold Model.visit
  cases d.selection with
  | some path => exact same.trans (restDrawn_silent r moved path)
  | none => exact same.trans (selecting_silent moved none)

theorem browseReply_valid (r : Model.Reading) (m : Model) (answer : Model.BrowseReply) :
    ValidStep m (Model.browseReply r m answer) := by
  unfold Model.browseReply
  split
  · exact ValidStep.trans_silent
      (⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun _ => Or.inr rfl⟩ :
        ValidStep m { m with prompt := none, drag := none })
      (visit_silent r _ _ _)
  · exact ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun _ => Or.inl rfl⟩

theorem browseReply_doc (r : Model.Reading) (m : Model) (answer : Model.BrowseReply) :
    (Model.browseReply r m answer).doc = m.doc := by
  unfold Model.browseReply
  split
  · exact (visit_silent r _ _ _).doc
  · rfl

private theorem inspectField_valid (m : Model) (c : CellId) : ValidStep m (m.inspectField c) :=
  ⟨rfl, .nothing rfl rfl rfl, (fun _ ht => by cases ht), fun _ _ hq => hq, fun _ => Or.inl rfl⟩

theorem setFold_fold (m : Model) (closed : Bool) : FoldStep m (m.setFold closed) := by
  unfold Model.setFold
  split
  · exact FoldStep.refl m
  · exact folding_fold m _

private theorem moveList_valid (r : Model.Reading) (m : Model) (later : Bool) :
    ValidStep m (Model.moveList r m later) := by
  unfold Model.moveList
  cases hs : m.moveSite? later with
  | none => exact ValidStep.refl m
  | some site =>
    simp only
    cases hm : ListReorder.move? site.entries site.previous later with
    | none => exact ValidStep.refl m
    | some moved =>
      simp only
      cases hw : m.write [.set site.path (.list moved.entries)] with
      | none => exact ValidStep.refl m
      | some made =>
        simp only
        apply write_false_fold_valid hw
        let fs : PaneFolds := {
          left := ListReorder.moveFolds m.doc site.holder site.previous moved.position m.folds.left
          right := ListReorder.moveFolds m.doc site.holder site.previous moved.position m.folds.right }
        let folded := made.change (.folds fs)
        let path := ListReorder.readdress m.doc site.holder site.previous moved.position site.selected
        have hf : FoldStep made folded := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
        exact hf.trans ((restDrawn_silent r folded path).toFold.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩)

private theorem createProjectionStarter_valid (r : Model.Reading) (m : Model) :
    ValidStep m (Model.createProjectionStarter r m) := by
  unfold Model.createProjectionStarter
  cases hs : m.starterTarget? with
  | none => exact ValidStep.refl m
  | some site =>
    rcases site with ⟨target, fields⟩
    simp only
    let layout := ProjectionStarter.layout (m.doc.shown m.library) fields
    cases hw : m.write [.set (target.path ++ [.key Kinds.projection]) layout] with
    | none =>
      simp [layout, hw] at *
      exact ValidStep.refl m
    | some made =>
      simp only
      apply write_false_fold_valid hw
      cases hsel : m.selection with
      | none => exact FoldStep.refl made
      | some sel =>
        exact (restDrawn_silent r made sel.path).toFold.trans
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩

private theorem setPortableProjection_valid (r : Model.Reading) (m : Model) (enable : Bool) :
    ValidStep m (Model.setPortableProjection r m enable) := by
  unfold Model.setPortableProjection
  cases hs : m.portableTarget? enable with
  | none => exact ValidStep.refl m
  | some target =>
    simp only
    let path := target.path ++ [.key Kinds.projectionProfile]
    let edit : Model.Write := if enable then .set path (.cell Kinds.portableProjectionV1) else .delete path
    cases hw : m.write [edit] with
    | none =>
      simp [edit, path, hw] at *
      exact ValidStep.refl m
    | some made =>
      simp only
      apply write_false_fold_valid hw
      cases hsel : m.selection with
      | none => exact FoldStep.refl made
      | some sel =>
        exact (restDrawn_silent r made sel.path).toFold.trans
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩

theorem perform_valid (r : Model.Reading) (m : Model) (c : Command) (hmenu : m.menu = none) :
    ValidStep m (Model.perform r m c) := by
  cases c with
  | new =>
    unfold Model.perform
    cases hd : m.dirty with
    | true => exact ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun _ => Or.inl hmenu⟩
    | false => exact new_valid m hd
  | open_ | «example» _ =>
    unfold Model.perform
    cases m.dirty with
    | true => exact ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun _ => Or.inl hmenu⟩
    | false => exact ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun _ => Or.inl hmenu⟩
  | sourceWorkspace | import_ =>
    simp only [Model.perform]
    split
    · exact ValidStep.refl m
    · split <;> exact ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun _ => Or.inl hmenu⟩
  | attachLibrary | reloadLibraries =>
    simp only [Model.perform]
    split
    · exact ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun _ => Or.inl hmenu⟩
    · exact ValidStep.refl m
  | browseOutline | checkLean =>
    simp only [Model.perform]
    split
    · exact ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun _ => Or.inl hmenu⟩
    · exact ValidStep.refl m
  | defineKind =>
    simp only [Model.perform]
    split
    · exact ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun _ => Or.inl hmenu⟩
    · exact ValidStep.refl m
  | createProjectionStarter => exact createProjectionStarter_valid r m
  | makePortableProjection => exact setPortableProjection_valid r m true
  | clearPortableProjection => exact setPortableProjection_valid r m false
  | moveEarlier => exact moveList_valid r m false
  | moveLater => exact moveList_valid r m true
  | editKind =>
    simp only [Model.perform]
    split
    · exact (visit_silent r m _ _).toValid
    · exact ValidStep.refl m
  | quit =>
    unfold Model.perform
    cases hd : m.dirty with
    | true => exact ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun _ => Or.inl hmenu⟩
    | false =>
      refine ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, ?_, fun _ => Or.inl hmenu⟩
      intro hdt _ _; rw [hd] at hdt; cases hdt
  | save =>
    unfold Model.perform
    cases m.file with
    | some _ => exact ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun ho => ho⟩
    | none => exact ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun _ => Or.inl hmenu⟩
  | exportLean =>
    simp only [Model.perform]
    split
    · exact ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun _ => Or.inl hmenu⟩
    · exact ValidStep.refl m
  | exportLibrary =>
    simp only [Model.perform]
    split
    · split
      · exact ValidStep.refl m
      · exact ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun _ => Or.inl hmenu⟩
    · exact ValidStep.refl m
  | saveAs =>
    exact ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun _ => Or.inl hmenu⟩
  | undo => exact (undone_valid m).trans_silent (restStepped_silent r m.undone)
  | redo => exact (redone_valid m).trans_silent (restStepped_silent r m.redone)
  | copy => exact ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun ho => ho⟩
  | paste => exact ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun ho => ho⟩
  | selectAll =>
    simp only [Model.perform]
    split
    · exact SilentStep.toValid ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun ht => by cases ht⟩
    · split
      · exact (rest_silent m _).toValid
      · exact ValidStep.refl m
  | selectParent =>
    simp only [Model.perform]
    split
    · exact ValidStep.refl m
    · split
      · exact (restDrawn_silent r m _).toValid
      · exact ValidStep.refl m
  | collapse => exact (setFold_fold m true).toValid
  | expand => exact (setFold_fold m false).toValid
  | toggleProjection =>
    simp only [Model.perform]
    split
    · exact ValidStep.refl m
    · exact (SilentStep.trans (change_silent m (.preset _) rfl (fun _ h => by cases h))
        (restIfHidden_silent r _)).toValid
  | presetAll =>
    exact (SilentStep.trans (change_silent m (.preset .all) rfl (fun _ h => by cases h)) (restIfHidden_silent r _)).toValid
  | presetPlain =>
    exact (SilentStep.trans (change_silent m (.preset .plain) rfl (fun _ h => by cases h)) (restIfHidden_silent r _)).toValid
  | presetRaw =>
    exact (SilentStep.trans (change_silent m (.preset .raw) rfl (fun _ h => by cases h)) (restIfHidden_silent r _)).toValid
  | fieldDefinition =>
    simp only [Model.perform]
    split
    · exact inspectField_valid m _
    · exact ValidStep.refl m
  | goDefinition =>
    simp only [Model.perform, Model.goDefinition]
    split
    · exact (visit_silent r m _ _).toValid
    · split
      · exact ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun _ => Or.inl hmenu⟩
      · exact ValidStep.refl m
  | goBack =>
    simp only [Model.perform, Model.goBack]
    split
    · exact ValidStep.refl m
    · exact (visit_silent r m _ _).toValid
  | browseCells =>
    exact ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun _ => Or.inl hmenu⟩
  | swapEquations | insertEquation | replaceTerm =>
    simp only [Model.perform]
    split
    · split
      · exact ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun _ => Or.inl hmenu⟩
      · exact ValidStep.refl m
    · exact ValidStep.refl m
  | appendNat =>
    simp only [Model.perform]
    split
    · exact ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun _ => Or.inl hmenu⟩
    · exact ValidStep.refl m
  | findUses =>
    unfold Model.perform
    cases m.referenceCell? with
    | none => exact ValidStep.refl m
    | some _ => exact ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun _ => Or.inl hmenu⟩
  | openBeside =>
    unfold Model.perform Model.openFocusBeside
    cases m.focusTarget? <;> cases hs : m.split <;> exact ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun ho => ho⟩
  | editKindBeside =>
    unfold Model.perform Model.openFocusBeside
    cases m.kindBesideTarget? <;> cases hs : m.split <;> exact ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun ho => ho⟩
  | splitPane =>
    unfold Model.perform
    cases m.split <;> exact ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun ho => ho⟩
  | switchPane =>
    unfold Model.perform
    cases hsp : m.split with
    | none => exact ValidStep.refl m
    | some p =>
      exact (SilentStep.trans
        (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩ :
          SilentStep m (m.switched p.1 p.2))
        (restIfHidden_silent r _)).toValid
  | cut =>
    unfold Model.perform
    cases hs : m.selection with
    | none => exact ValidStep.refl m
    | some sel =>
      dsimp only
      cases he : sel.editing with
      | some e =>
        dsimp only
        split
        · exact ValidStep.silent_trans
            (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩ : SilentStep m { m with copied := some (.plain (m.typedIn sel e).selected) })
            (clipboardEdit_valid _ sel _ e.picker)
        · split
          · exact ValidStep.silent_trans
              (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩ : SilentStep m { m with copied := (Model.clipping m).map Clip.gid })
              (delete_valid r { m with copied := (Model.clipping m).map Clip.gid } { sel with editing := none })
          · exact ValidStep.refl m
      | none =>
        dsimp only
        split
        · exact ValidStep.silent_trans
            (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩ : SilentStep m { m with copied := (Model.clipping m).map Clip.gid })
            (delete_valid r { m with copied := (Model.clipping m).map Clip.gid } sel)
        · exact ValidStep.refl m

theorem menuClosed_valid (m : Model) : ValidStep m (Model.menuClosed m) where
  base := rfl
  accounted := .nothing rfl rfl rfl
  runJoins := fun hr ht => hr ht
  askedFirst := fun _ _ hq => hq
  oneOpen := fun _ => Or.inl rfl

theorem menuOpened_valid (m : Model) (menu : Nat) (cursor : Option Nat) (hp : m.prompt = none) :
    ValidStep m (Model.menuOpened m menu cursor) where
  base := rfl
  accounted := .nothing rfl rfl rfl
  runJoins := fun hr ht => hr ht
  askedFirst := fun _ _ hq => hq
  oneOpen := fun _ => Or.inr hp

theorem perform_closed_valid (r : Model.Reading) (m : Model) (c : Command) :
    ValidStep m (Model.perform r (Model.menuClosed m) c) := by
  have h := perform_valid r (Model.menuClosed m) c rfl
  exact ⟨h.base, h.accounted.before ⟨rfl, fun _ => rfl, rfl⟩ rfl rfl id rfl rfl,
    h.runJoins, h.askedFirst, fun _ => h.oneOpen (Or.inl rfl)⟩

theorem menuCommand_valid (r : Model.Reading) (m : Model) (c : Command) :
    ValidStep m (Model.menuCommand r m c) := by
  unfold Model.menuCommand
  split
  · exact (perform_closed_valid r m c).trans_silent ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
  · exact ValidStep.refl m

theorem menuTaken_valid (r : Model.Reading) (m : Model) (menu entry : Nat) :
    ValidStep m (Model.menuTaken r m menu entry) := by
  unfold Model.menuTaken
  cases hc : (m.menuAt? menu).bind fun x => x.commands[entry]? with
  | none => exact ValidStep.refl m
  | some c => exact menuCommand_valid r m c

theorem menuKey_valid (r : Model.Reading) (m made : Model) (code mods : UInt32) (hp : m.prompt = none)
    (h : Model.menuKey r m code mods = some made) : ValidStep m made := by
  unfold Model.menuKey at h
  cases hm : m.menu with
  | none =>
    simp only [hm] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact menuOpened_valid m _ _ hp
    · cases h
  | some mc =>
    simp only [hm, Option.some.injEq] at h
    subst h
    split
    · exact menuClosed_valid m
    · split
      · exact menuCommand_valid r m _
      · split
        · exact menuOpened_valid m _ _ hp
        · split
          · exact menuOpened_valid m _ _ hp
          · split
            · exact menuOpened_valid m _ _ hp
            · split
              · cases mc.2 with
                | some entry => exact menuTaken_valid r m mc.1 entry
                | none => exact ValidStep.refl m
              · exact ValidStep.refl m

theorem menuPressed_valid (r : Model.Reading) (m : Model) (on : Nat) (hp : m.prompt = none) :
    ValidStep m (Model.menuPressed r m on) := by
  unfold Model.menuPressed
  split
  · split
    · exact menuTaken_valid r m _ _
    · exact ValidStep.refl m
  split
  · split
    · exact menuOpened_valid m _ _ hp
    · exact ValidStep.refl m
  split
  · exact menuOpened_valid m _ _ hp
  split
  · split
    · exact menuClosed_valid m
    · exact menuOpened_valid m on none hp
  split
  · split
    · exact menuClosed_valid m
    · split
      · exact menuOpened_valid m on none hp
      · exact ValidStep.refl m
  split
  · exact perform_closed_valid r m .goBack
  split
  · exact ValidStep.refl m
  · exact menuClosed_valid m

theorem menuMoved_valid (m : Model) (on : Option Nat) (hp : m.prompt = none) :
    ValidStep m (Model.menuMoved m on) := by
  unfold Model.menuMoved
  split
  · split
    · split
      · exact menuOpened_valid m _ _ hp
      · exact ValidStep.refl m
    · split
      · exact menuOpened_valid m _ _ hp
      · exact ValidStep.refl m
  · exact ValidStep.refl m

private theorem valid_ite {P : Prop} [Decidable P] {a b c : Model}
    (ht : ValidStep a b) (hf : ValidStep a c) : ValidStep a (if P then b else c) := by
  by_cases h : P
  · simp only [h, ↓reduceIte]; exact ht
  · simp only [h, ↓reduceIte]; exact hf

theorem key_valid (r : Model.Reading) (hr : ReadingSilent r) (m : Model) (code mods : UInt32)
    (hmenu : m.menu = none) : ValidStep m (Model.key r m code mods) := by
  unfold Model.key
  dsimp only
  generalize Model.shortcut? code mods = keyed
  cases keyed with
  | some c => exact perform_valid r m c hmenu
  | none =>
    cases hs : m.selection with
    | none =>
      exact valid_ite (hr.step m _ _ _).toValid (ValidStep.refl m)
    | some sel =>
      dsimp only
      cases he : sel.editing with
      | some e =>
        dsimp only
        cases hfk : Model.fieldKey (m.typedIn sel e) code mods with
        | some fc =>
          dsimp only
          exact valid_ite ((selecting_silent m _).trans (endTyping_silent _)).toValid (retype_valid m sel _ e.picker)
        | none =>
          dsimp only
          apply valid_ite (valid_ite (ValidStep.refl m) ((leaving_silent m sel).trans (hr.step _ false false false)).toValid)
          apply valid_ite (valid_ite (ValidStep.refl m) ((leaving_silent m sel).trans (hr.step _ true false true)).toValid)
          apply valid_ite (delete_valid r m _ (code == Model.keyBackspace))
          apply valid_ite
            (valid_ite (selecting_silent m _).toValid
              (valid_ite (valid_ite (moveToRow_silent r m sel e _ _ _ _ _ _).toValid
                ((leaving_silent m sel).trans (hr.line _ false)).toValid)
                ((leaving_silent m sel).trans (hr.line _ false)).toValid))
          apply valid_ite
            (valid_ite (selecting_silent m _).toValid
              (valid_ite (valid_ite (moveToRow_silent r m sel e _ _ _ _ _ _).toValid
                ((leaving_silent m sel).trans (hr.line _ true)).toValid)
                ((leaving_silent m sel).trans (hr.line _ true)).toValid))
          apply valid_ite
            (valid_ite
              (valid_ite (ValidStep.refl m) (valid_ite (stopTyping_silent m sel).toValid (commit_valid m)))
              (valid_ite (retype_valid m sel _ false)
                (valid_ite (ValidStep.refl m) (valid_ite
                  (placed_valid r (valid_ite (within_fold m sel.path _ 32).toValid (peer_fold m sel.path _).toValid))
                  (stopTyping_silent m sel).toValid))))
          apply valid_ite
            (valid_ite ((commit_valid m).trans_silent (tabAfterCommit_silent r hr _ _))
              ((valid_ite (ValidStep.refl m) (stopTyping_silent m sel).toValid).trans_silent (hr.step _ _ true false)))
          apply valid_ite
            (valid_ite (valid_ite (stopTyping_silent m sel).toValid (selecting_silent m none).toValid)
              (leave_silent r m sel).toValid)
          exact ValidStep.refl m
      | none =>
        dsimp only
        apply valid_ite (hr.step m false false false).toValid
        apply valid_ite (hr.step m true false true).toValid
        apply valid_ite (hr.line m false).toValid
        apply valid_ite (hr.line m true).toValid
        apply valid_ite (hr.step m _ true false).toValid
        apply valid_ite (selecting_silent m none).toValid
        apply valid_ite (valid_ite (delete_valid r m sel (code == Model.keyBackspace)) (ValidStep.refl m))
        apply valid_ite
          (valid_ite (ValidStep.refl m)
            (valid_ite (openAt_silent m sel.path).toValid
              (placed_valid r (valid_ite (within_fold m sel.path _ 32).toValid (peer_fold m sel.path _).toValid))))
        exact ValidStep.refl m

theorem picked_valid (m made : Model) (v : Value) (h : Model.picked m v = some made) :
    ValidStep m made := by
  unfold Model.picked at h
  cases hs : m.selection with
  | none => simp only [hs] at h; cases h
  | some sel =>
    simp only [hs] at h
    split at h
    · split at h
      · simp only [Option.some.injEq] at h; subst h; exact put_valid m sel.path _
      · cases h
    · simp only [Option.some.injEq] at h; subst h
      split
      · exact (rest_silent m _).toValid
      · exact (openAt_silent m _).toValid
    · cases h

theorem pressedText_silent (m made : Model) (along : Path → String → Option (Array Nat × Nat))
    (o : Occ) (clicks mods : UInt32) (h : Model.pressedText m along o clicks mods = some made) :
    SilentStep m made := by
  unfold Model.pressedText at h
  dsimp only at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun ht => by simp at ht⟩
  · split at h
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨_, _, _, _, rfl⟩ := h
      exact (select_silent m o).trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
    · cases h

theorem draggedTo_silent (m made : Model) (carets : Array Nat) (x : Nat)
    (h : Model.draggedTo m carets x = some made) : SilentStep m made := by
  unfold Model.draggedTo at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, _, h⟩ := h
  split at h
  · cases h
  · simp only [Option.some.injEq] at h; subst h; exact selecting_silent m _

theorem scrubStart_info (m made : Model) (o : Occ) (x y : Float) (d : Density)
    (h : Model.scrubStart m o x y d = some made) : SilentStep m made ∧ made.typingRun = false := by
  simp only [Model.scrubStart, Option.map_eq_some_iff] at h
  obtain ⟨_, _, rfl⟩ := h
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun ht => by cases ht⟩, rfl⟩

theorem scrubPreview_silent (m : Model) (sc : Scrub) (motion : ScrubMotion) :
    SilentStep m (m.scrubPreview sc motion) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩

theorem scrubTo_valid (m made : Model) (points : List Deui.App.Motion)
    (h : m.scrubTo points = some made) : ValidStep m made := by
  simp only [Model.scrubTo, Option.bind_eq_some_iff] at h
  obtain ⟨sc, _, h⟩ := h
  unfold Model.scrubCommit at h
  split at h
  · cases h
  split at h
  · injection h with h; subst made
    exact (scrubPreview_silent ..).toValid
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨_, hw, rfl⟩ := h
    exact (write_true_valid hw).trans_silent (scrubPreview_silent ..)

/-- A successful explicit choice is exactly one ordinary edit to the field. -/
theorem cycleAt_write (m made : Model) (path : Path) (expected : Value) (values : List Value)
    (h : m.cycleAt path expected values = some made) :
    ∃ next, Choice.next values expected = some next ∧
      m.doc.at? path = some expected ∧ m.doc.writable m.library path = true ∧
      m.write [.set path next] false = some made := by
  unfold Model.cycleAt at h
  split at h
  · rename_i hg
    obtain ⟨n, hn, hw⟩ := Option.bind_eq_some_iff.mp h
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    exact ⟨n, hn, hg.2, hg.1, hw⟩
  · contradiction

theorem cycleAt_valid (m made : Model) (path : Path) (expected : Value) (values : List Value)
    (h : m.cycleAt path expected values = some made) : ValidStep m made := by
  obtain ⟨_, _, _, _, hw⟩ := cycleAt_write m made path expected values h
  exact write_false_fold_valid hw (FoldStep.refl made)

theorem cyclePress_valid (m made : Model) (page : Page) (p : Point) (mods : UInt32)
    (h : cyclePress m page p mods = some made) : ValidStep m made := by
  unfold cyclePress at h
  split at h
  · obtain ⟨⟨target, _, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases target with
    | choice path expected values => exact cycleAt_valid m made path expected values h
    | _ => contradiction
  · contradiction

theorem pressed_valid (l : Look) (m : Model) (page : Page) (p : Point) (clicks mods : UInt32) :
    ∀ sources device, ValidStep m (pressed l m page p clicks mods sources device) := by
  intro sources device
  have jump (o : Occ) : ValidStep m { m.select o with reveal := true } :=
    ((select_silent m o).trans
      (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩ :
        SilentStep (m.select o) { m.select o with reveal := true })).toValid
  unfold pressed
  dsimp only
  split
  · exact jump _
  · split
    · split
      · rename_i h
        split at h
        · simp only [Option.bind_eq_some_iff] at h
          obtain ⟨v, _, hpk⟩ := h
          exact picked_valid m _ v hpk
        · cases h
      · split
        · rename_i h
          split at h
          · exact (scrubStart_info m _ _ _ _ _ h).1.toValid
          · cases h
        · split
          · exact ((folding_fold m _).trans (select_silent _ _).toFold).toValid
          split
          · exact jump _
          split
          · split
            · exact inspectField_valid m _
            · exact (select_silent m _).toValid
          cases hpt : Model.pressedText m _ _ clicks mods with
          | some made => exact (pressedText_silent m made _ _ clicks mods hpt).toValid
          | none => exact (select_silent m _).toValid
    · cases hc : cyclePress m page p mods with
      | none => exact (selecting_silent m none).toValid
      | some made => exact (cyclePress_valid m made page p mods hc).trans_silent (selecting_silent made none)

theorem dragged_silent (l : Look) (m made : Model) (page : Page) (p : Point)
    (h : dragged l m page p = some made) : SilentStep m made := by
  unfold dragged at h
  cases hs : m.selection with
  | none => simp [hs] at h
  | some sel =>
    simp only [hs, Option.bind_some] at h
    cases he : sel.editing with
    | none => simp [he] at h
    | some e =>
      simp only [he, Option.bind_some] at h
      cases hst : page.selectedText sel.path with
      | none => simp [hst] at h
      | some orig =>
        simp only [hst, Option.bind_some] at h
        exact draggedTo_silent m made _ _ h

theorem promptTyped_valid (m : Model) (t : String) (hp : m.prompt.isSome) :
    ValidStep m (Model.promptTyped m t) := by
  unfold Model.promptTyped
  cases hpr : m.prompt with
  | none => simp [hpr] at hp
  | some p =>
    cases p with
    | browse _ =>
      dsimp only
      split
      · exact ValidStep.refl m
      refine ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun ho => ?_⟩
      rcases ho with hm | hpn
      · exact Or.inl hm
      · rw [hpr] at hpn; cases hpn
    | path _ _ _ =>
      dsimp only
      split
      · exact ValidStep.refl m
      refine ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun ho => ?_⟩
      rcases ho with hm | hpn
      · exact Or.inl hm
      · rw [hpr] at hpn; cases hpn
    | appendNat _ =>
      dsimp only
      split
      · exact ValidStep.refl m
      refine ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun ho => ?_⟩
      rcases ho with hm | hpn
      · exact Or.inl hm
      · rw [hpr] at hpn; cases hpn
    | discard _ _ | file _ _ _ => exact ValidStep.refl m

private theorem renameDefinition_valid (m : Model) (c : CellId) (name : String) :
    ValidStep m (m.renameDefinition c name) := by
  unfold Model.renameDefinition
  split
  · exact ValidStep.refl m
  · let made := ((m.renamed? c name).bind fun d => m.write [.define c d]).getD m
    have hv : ValidStep m made := by
      unfold made
      cases m.renamed? c name with
      | none => exact ValidStep.refl m
      | some d =>
        simp only [Option.bind_some]
        cases hw : m.write [.define c d] false with
        | none => exact ValidStep.refl m
        | some result => exact write_false_fold_valid hw (FoldStep.refl result)
    exact ⟨hv.base, hv.accounted.after ⟨rfl, fun _ => rfl, rfl⟩ rfl rfl, (fun _ ht => by cases ht),
      hv.askedFirst, fun _ => Or.inr rfl⟩

private theorem defineKind_valid (m : Model) (b : Browser) (path : Path) (place : Location) (expected : Value)
    (hp : m.prompt = some (.browse b)) :
    ValidStep m (m.defineKind b path place expected) := by
  have refuse (message : String) :
      ValidStep m {m with prompt := some (.browse {b with problem := some message})} := by
    refine ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun ho => ?_⟩
    rcases ho with hm | hpn
    · exact Or.inl hm
    · rw [hp] at hpn; cases hpn
  unfold Model.defineKind
  dsimp only
  split
  · exact refuse _
  split
  · exact refuse _
  split
  · exact refuse _
  · apply withFresh_valid
    intro id next
    split
    · exact ValidStep.refl next
    split
    · exact ValidStep.refl next
    · rename_i made hw
      let here := if path.getLast? == some .follow &&
          next.selection.map (·.path) == some path.dropLast then path.dropLast else path
      have hv := write_false_fold_valid hw (rest_silent made here).toFold
      exact ⟨hv.base, hv.accounted.after ⟨rfl, fun _ => rfl, rfl⟩ rfl rfl,
        (fun _ ht => by cases ht), hv.askedFirst, fun _ => Or.inr rfl⟩

theorem promptAccepted_valid (m : Model) (p : Prompt) (hp : m.prompt = some p) :
    ValidStep m (Model.promptAccepted m p) := by
  cases p with
  | browse b =>
    simp only [Model.promptAccepted]
    split
    · exact renameDefinition_valid m _ _
    · exact defineKind_valid m b _ _ _ hp
    · exact ValidStep.refl m
  | file _ _ _ => exact ValidStep.refl m
  | path intent typed _ =>
    simp only [Model.promptAccepted]
    split
    · exact ValidStep.refl m
    · cases intent <;> exact ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun ho => ho⟩
  | appendNat draft =>
    simp only [Model.promptAccepted]
    split
    · exact ValidStep.refl m
    · split <;> refine ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun ho => ?_⟩
      all_goals
        rcases ho with hm | hpn
        · exact Or.inl hm
        · rw [hp] at hpn; cases hpn
  | discard then_ _ =>
    have hmenu : (m.menu = none ∨ m.prompt = none) → m.menu = none := fun ho => by
      rcases ho with hm | hpn
      · exact hm
      · rw [hp] at hpn; cases hpn
    show ValidStep m (({ m with prompt := none } : Model).discarding then_)
    cases then_ with
    | new =>
      refine ⟨rfl, .new rfl rfl rfl (Or.inr ⟨_, hp⟩), fun _ ht => by simp [Model.discarding, Model.opened] at ht, ?_, ?_⟩
      · intro _ hpn _; rw [hp] at hpn; cases hpn
      · intro _; exact Or.inr rfl
    | open_ | import_ | «example» _ | sourceWorkspace =>
      refine ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, ?_, ?_⟩
      · intro _ hpn _; rw [hp] at hpn; cases hpn
      · intro ho; exact Or.inl (hmenu ho)
    | quit =>
      refine ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, ?_, ?_⟩
      · intro _ hpn _; rw [hp] at hpn; cases hpn
      · intro _; exact Or.inr rfl
    | save | saveAs | exportLean | exportLibrary | undo | redo | cut | copy | paste | attachLibrary | reloadLibraries
    | goBack | goDefinition | fieldDefinition | findUses | browseCells | appendNat | swapEquations | insertEquation | replaceTerm | browseOutline | checkLean | defineKind | createProjectionStarter | makePortableProjection | clearPortableProjection | editKind | editKindBeside | moveEarlier | moveLater
    | selectParent | selectAll | collapse | expand | toggleProjection | presetAll | presetPlain | presetRaw | openBeside | splitPane | switchPane =>
      refine ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, ?_, ?_⟩
      · intro _ hpn _; rw [hp] at hpn; cases hpn
      · intro _; exact Or.inr rfl

theorem promptClosed_valid (m : Model) : ValidStep m (Model.promptClosed m) where
  base := rfl
  accounted := .nothing rfl rfl rfl
  runJoins := fun hr ht => hr ht
  askedFirst := fun _ _ hq => hq
  oneOpen := fun _ => Or.inr rfl

private theorem promptAppendKey_valid (m : Model) (draft : AppendNatDraft) (code mods : UInt32)
    (hp : m.prompt = some (.appendNat draft)) : ValidStep m (Model.promptAppendKey m draft code mods) := by
  unfold Model.promptAppendKey
  dsimp only
  split
  · exact ValidStep.refl m
  split
  · exact promptAccepted_valid m _ hp
  split
  · refine ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun ho => ?_⟩
    rcases ho with hm | hpn
    · exact Or.inl hm
    · rw [hp] at hpn; cases hpn
  split
  · exact ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun ho => ho⟩
  split
  · refine ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun ho => ?_⟩
    rcases ho with hm | hpn
    · exact Or.inl hm
    · rw [hp] at hpn; cases hpn
  · exact ValidStep.refl m

theorem promptKey_valid (r : Model.Reading) (m : Model) (p : Prompt) (code mods : UInt32) (hp : m.prompt = some p) :
    ValidStep m (Model.promptKey r m p code mods) := by
  unfold Model.promptKey
  dsimp only
  split
  · exact promptClosed_valid m
  · split
    · exact promptAppendKey_valid m _ _ _ hp
    · split
      · split <;> split <;> first | exact promptAccepted_valid m _ hp | exact browseReply_valid r m _
      split
      · exact promptAccepted_valid m p hp
      · cases p with
        | path saving typed _ =>
          dsimp only
          split
          · exact ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun ho => ho⟩
          · split
            · refine ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun ho => ?_⟩
              rcases ho with hm | hpn
              · exact Or.inl hm
              · rw [hp] at hpn; cases hpn
            · exact ValidStep.refl m
        | browse _ | discard _ _ | file _ _ _ | appendNat _ => exact ValidStep.refl m

private theorem promptAppendPressed_valid (m : Model) (draft : AppendNatDraft) (on : Nat)
    (hp : m.prompt = some (.appendNat draft)) : ValidStep m (Model.promptAppendPressed m draft on) := by
  unfold Model.promptAppendPressed
  dsimp only
  split
  · exact ValidStep.refl m
  · split
    · exact ValidStep.refl m
    · refine ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun ho => ?_⟩
      rcases ho with hm | hpn
      · exact Or.inl hm
      · rw [hp] at hpn; cases hpn

theorem promptPressed_valid (r : Model.Reading) (m : Model) (p : Prompt) (on : Nat) (hp : m.prompt = some p) :
    ValidStep m (Model.promptPressed r m p on) := by
  unfold Model.promptPressed
  split
  · exact promptAccepted_valid m p hp
  · split
    · exact promptClosed_valid m
    · split
      · exact browseReply_valid r m _
      · split
        · exact promptAppendPressed_valid m _ _ hp
        · exact ValidStep.refl m

theorem promptFieldPressed_valid (m : Model) (carets : Array Nat) (x : Nat) (clicks mods : UInt32) :
    ValidStep m (Model.promptFieldPressed m carets x clicks mods) := by
  unfold Model.promptFieldPressed
  cases hpr : m.prompt with
  | none => exact ValidStep.refl m
  | some p =>
    cases p with
    | browse _ | path _ _ _ =>
      refine ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun ho => ?_⟩
      rcases ho with hm | hpn
      · exact Or.inl hm
      · rw [hpr] at hpn; cases hpn
    | appendNat _ =>
      dsimp only
      split
      · exact ValidStep.refl m
      refine ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun ho => ?_⟩
      rcases ho with hm | hpn
      · exact Or.inl hm
      · rw [hpr] at hpn; cases hpn
    | discard _ _ | file _ _ _ => exact ValidStep.refl m

theorem promptFieldDragged_valid (m made : Model) (carets : Array Nat) (x : Nat)
    (h : Model.promptFieldDragged m carets x = some made) : ValidStep m made := by
  unfold Model.promptFieldDragged at h
  cases hpr : m.prompt with
  | none => simp [hpr] at h
  | some p =>
    cases p with
    | discard _ _ | file _ _ _ => simp [hpr] at h
    | browse _ | path _ _ _ | appendNat _ =>
      cases hd : m.drag with
      | none => simp [hpr, hd] at h
      | some _ =>
        simp only [hpr, hd] at h
        split at h
        · cases h
        · simp only [Option.some.injEq] at h; subst h
          refine ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun ho => ?_⟩
          rcases ho with hm | hpn
          · exact Or.inl hm
          · rw [hpr] at hpn; cases hpn

private theorem interrupted_valid (w : Window) (made : Model)
    (h : w.interrupted = some made) : ValidStep w.m made := by
  unfold Window.interrupted at h
  split at h
  · injection h with h
    subst made
    refine ⟨rfl, .nothing rfl rfl rfl, ?_, fun _ _ hq => hq, fun ho => ho⟩
    intro hr ht
    cases hsc : w.m.scrub.isSome with
    | true => simp [hsc] at ht
    | false => simp [hsc] at ht; exact hr ht
  · cases h

theorem asked_valid (w : Window) (laid : Unit → Window.Laid) (p : Prompt) (e : App.Event) (made : Model)
    (hp : w.m.prompt = some p) (h : Window.asked w laid p e = some made) : ValidStep w.m made := by
  unfold Window.asked at h
  split at h
  · simp only [Option.some.injEq] at h; subst h
    exact promptTyped_valid w.m _ (by rw [hp]; rfl)
  · simp only [Option.some.injEq] at h; subst h
    exact promptKey_valid w.reading w.m p _ _ hp
  · dsimp only at h
    split at h
    · split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨_, _, rfl⟩ := h
        exact promptFieldPressed_valid w.m _ _ _ _
      · simp only [Option.some.injEq] at h; subst h
        exact promptPressed_valid w.reading w.m _ _ hp
    · simp only [Option.some.injEq] at h; subst h
      exact promptPressed_valid w.reading w.m _ _ hp
    · cases h
  · split at h
    · simp only [Option.some.injEq] at h; subst h
      exact ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun ho => ho⟩
    · cases h
  · split at h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨_, _, hfd⟩ := h
      exact promptFieldDragged_valid w.m made _ _ hfd
    · cases h
  · exact interrupted_valid w made h
  · cases h

theorem pointOffer_silent (w : Window) (laid : Unit → Window.Laid) (p : Point) (made : Model)
    (h : w.pointOffer laid p = some made) : SilentStep w.m made := by
  unfold Window.pointOffer at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  injection h with h
  subst h
  exact selecting_silent _ _

/-- An addressed text jump is precisely the existing silent visit. -/
theorem focusTextLink_silent (r : Model.Reading) (m made : Model) (page : Page) (p : Point)
    (h : focusTextLink r m page p = some made) : SilentStep m made := by
  unfold focusTextLink at h
  obtain ⟨⟨link,_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨loc,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  injection h with h
  subst made
  exact visit_silent r m _ _

/-- An observed source link is either the same silent selection/reveal or
an inert stale/unresolved click. Neither branch changes the graph/history. -/
theorem producerPress_silent (m made : Model) (page : Page) (p : Point)
    (h : producerPress m page p = some made) : SilentStep m made := by
  unfold producerPress at h
  split at h
  · split at h
    · injection h with eq
      subst made
      apply SilentStep.trans (select_silent m _)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
    · injection h with eq
      subst made
      exact SilentStep.refl m
  · contradiction

theorem pressDocument_valid (w : Window) (page : Page) (p : Point) (clicks mods : UInt32)
    (device : App.Motion) : ValidStep w.m (w.pressDocument page p clicks mods device) := by
  unfold Window.pressDocument
  dsimp only
  split
  · cases hp : producerPress w.m page p with
    | some made => exact (producerPress_silent w.m made page p hp).toValid
    | none =>
      cases h : focusTextLink w.reading w.m page p with
      | none => exact pressed_valid w.look w.m page p clicks mods _ _
      | some made => exact (focusTextLink_silent w.reading w.m made page p h).toValid
  · exact pressed_valid w.look w.m page p clicks mods _ _

theorem unasked_valid (w : Window) (laid : Unit → Window.Laid) (e : App.Event) (made : Model)
    (hs : single e) (hp : w.m.prompt = none) (h : Window.unasked w laid e = some made) :
    ValidStep w.m made := by
  have hr : ReadingSilent w.reading := boxed_reading_silent w.pageFor w.look
  unfold Window.unasked at h
  split at h
  · next t =>
    cases hm : w.m.menu with
    | some mc =>
      simp only [hm] at h
      split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨_, _, rfl⟩ := h
        exact menuTaken_valid w.reading w.m mc.1 _
      · cases h
    | none =>
      simp only [hm, Option.some.injEq] at h; subst h
      have hlen : t.toList.length ≤ 1 := by
        simpa [single, String.length] using hs
      have hfold : ValidStep w.m (t.foldl (fun m c => Model.placed w.reading m (m.typed c)) w.m) := by
        rw [show t.foldl (fun m c => Model.placed w.reading m (m.typed c)) w.m =
            t.toList.foldl (fun m c => Model.placed w.reading m (m.typed c)) w.m by simp [String.foldl]]
        cases hl : t.toList with
        | nil => exact ValidStep.refl w.m
        | cons c rest =>
          cases rest with
          | nil => exact placed_valid w.reading (typed_valid w.m c)
          | cons _ _ => rw [hl] at hlen; simp at hlen
      exact hfold.trans_silent ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
  · next code mods =>
    cases hmk : Model.menuKey w.reading w.m code mods with
    | some m' =>
      simp only [hmk, Option.some.injEq] at h; subst h
      exact menuKey_valid w.reading w.m m' code mods hp hmk
    | none =>
      simp only [hmk, Option.some.injEq] at h; subst h
      have hmenu : w.m.menu = none := by
        unfold Model.menuKey at hmk
        cases hm : w.m.menu with
        | none => rfl
        | some _ => simp [hm] at hmk
      exact (key_valid w.reading hr w.m code mods hmenu).trans_silent
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
  · next x y clicks mods =>
    dsimp only at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      exact menuPressed_valid w.reading w.m _ hp
    · simp only [Option.some.injEq] at h; subst h
      split
      · exact menuClosed_valid w.m
      · exact clickedOffer_valid w.m _
    · cases h
    · simp only [Option.some.injEq] at h; subst h
      split
      · exact menuClosed_valid w.m
      · exact pressDocument_valid w _ _ clicks mods _
  · split at h
    · split at h
      · injection h with h; subst made
        exact SilentStep.toValid ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun ht => by cases ht⟩
      · injection h with h; subst made
        exact SilentStep.toValid ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
    · cases h
  · next x y =>
    split at h
    · exact scrubTo_valid w.m made _ h
    · split at h
      · exact (dragged_silent w.look w.m made w.presented _ h).toValid
      · split at h
        · exact (pointOffer_silent w laid _ made h).toValid
        · dsimp only at h
          let on : Option Nat := match (laid ()).targetAt (App.pointAt x y) with | some (.menu on) => some on | _ => none
          change (if ((Model.menuMoved w.m on).menu == w.m.menu) = true then none else some (Model.menuMoved w.m on)) = some made at h
          by_cases hmv : ((Model.menuMoved w.m on).menu == w.m.menu) = true
          · simp only [hmv, ↓reduceIte] at h; cases h
          · simp only [hmv, Bool.false_eq_true, ↓reduceIte] at h
            injection h with h
            subst h
            exact menuMoved_valid w.m on hp
  · injection h with h
    subst made
    exact perform_closed_valid w.reading w.m .quit
  · exact interrupted_valid w made h
  · cases h

/-! ## 3. Window Lifting (`settled`, `respond`, `step`) -/

/-- `Window.grounding` only moves the selection / caret, leaving document,
folds, undo/redo, dirty, quitAsked, menu, prompt, and typingRun unchanged. -/
theorem grounding_silent (w : Window) : SilentStep w.m w.grounding.1 := by
  have hc : SilentStep w.m (Model.caretIn w.m) := caretIn_silent w.m
  unfold Window.grounding
  dsimp only
  split
  · split
    · exact hc
    · dsimp only
      split
      · exact hc.trans (restDrawn_silent w.reading _ _)
      · exact hc.trans (selecting_silent _ none)
  · exact hc

/-- Exact model produced by `Window.settled`. -/
theorem settled_m (w : Window) :
    w.settled.m = ({ w.grounding.1 with reveal := false, toTop := false } : Model).taken := by
  unfold Window.settled
  rw [Window.scrolledTo_m, Window.edited_m]
  exact Editor.emitted_all w.m { w.grounding.1 with reveal := false, toTop := false } (Window.grounding_base w)

/-- `Window.settled` preserves all document/undo/menu/prompt fields. -/
theorem settled_docSame (w : Window) : DocSame w.m w.settled.m := by
  have hg := grounding_silent w
  rw [settled_m]
  exact ⟨hg.doc, hg.folds, hg.undo, hg.redo, hg.dirty, hg.quitAsked, hg.menu, hg.prompt, hg.typingRun⟩

/-- Settling a window never changes the document (Candidate 1.4). -/
theorem settled_doc (w : Window) : w.settled.m.doc = w.m.doc := (settled_docSame w).doc

/-- Whole-event invariant bundle on `(a, b)`. -/
def EventOk (a b : Model) : Prop :=
  Accounted a b ∧
  ((a.typingRun = true → a.undo ≠ []) → b.typingRun = true → b.undo ≠ []) ∧
  (a.dirty = true → a.prompt = none → a.quitAsked = false → b.quitAsked = false) ∧
  ((a.menu = none ∨ a.prompt = none) → (b.menu = none ∨ b.prompt = none))

theorem EventOk.refl (a : Model) : EventOk a a :=
  ⟨.nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, id⟩

theorem EventOk.of_docSame {a b : Model} (h : DocSame a b) : EventOk a b :=
  ⟨.nothing h.doc h.undo h.redo,
   fun hr ht => h.undo ▸ hr (h.typingRun ht),
   fun _ _ hq => h.quitAsked.trans hq,
   fun ho => by rw [h.menu, h.prompt]; exact ho⟩

theorem EventOk.trans_docSame {a b c : Model} (ab : EventOk a b) (bc : DocSame b c) : EventOk a c :=
  ⟨ab.1.trans_docSame bc,
   fun hr ht => bc.undo ▸ ab.2.1 hr (bc.typingRun ht),
   fun hd hp hq => bc.quitAsked.trans (ab.2.2.1 hd hp hq),
   fun ho => by rw [bc.menu, bc.prompt]; exact ab.2.2.2 ho⟩

theorem EventOk.docSame_trans {a b c : Model} (ab : DocSame a b) (bc : EventOk b c) : EventOk a c :=
  ⟨Accounted.docSame_trans ab bc.1,
   fun hr ht => bc.2.1 (fun hbt => ab.undo ▸ hr (ab.typingRun hbt)) ht,
   fun hd hp hq => bc.2.2.1 (ab.dirty.trans hd) (ab.prompt.trans hp) (ab.quitAsked.trans hq),
   fun ho => bc.2.2.2 (by rw [ab.menu, ab.prompt]; exact ho)⟩

/-- Applying a `ValidStep` model through `w.edited m.emitted` followed by
`Window.settled` satisfies `EventOk`. -/
theorem edited_settled_ok (w : Window) (m : Model) (hv : ValidStep w.m m) :
    EventOk w.m (w.edited m.emitted).settled.m := by
  have hbase : m.base = w.m.toRead := hv.base.trans w.takenUp
  have hm : (w.edited m.emitted).m = m.taken := by
    rw [Window.edited_m]
    exact Editor.emitted_all w.m m hbase
  have hds1 : DocSame m (w.edited m.emitted).m := by
    rw [hm]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
  have hds : DocSame m (w.edited m.emitted).settled.m := hds1.trans (settled_docSame _)
  exact EventOk.trans_docSame ⟨hv.accounted, hv.runJoins, hv.askedFirst, hv.oneOpen⟩ hds

/-- `Window.sized` leaves the model unchanged. -/
theorem sized_m (w : Window) (d : Density) (width height : Pixels) : (w.sized d width height).m = w.m := by
  unfold Window.sized
  dsimp only
  split
  · rw [Window.revealing_m]; rfl
  · rw [Window.scrolled_m]; rfl

/-- Helper for the default event branch of `Window.respond`. -/
private theorem step_default_invariants (w w' : Window) (e : App.Event) (hs : single e)
    (hw'm : w'.m = w.m)
    (hres : w.respond e = (w', match w.m.prompt with
      | some p => Window.asked w (fun _ => w.laid) p e
      | none => Window.unasked w (fun _ => w.laid) e)) :
    EventOk w.m (w.step e).m := by
  unfold Window.step
  rw [hres]
  cases hp : w.m.prompt with
  | some pr =>
    dsimp only
    cases ha : Window.asked w (fun _ => w.laid) pr e with
    | none => rw [hw'm]; exact EventOk.refl w.m
    | some made =>
      have valid := asked_valid w _ pr e made hp ha
      rw [← hw'm] at valid
      have hok := edited_settled_ok w' made valid
      simpa [hw'm] using hok
  | none =>
    dsimp only
    cases hu : Window.unasked w (fun _ => w.laid) e with
    | none => rw [hw'm]; exact EventOk.refl w.m
    | some made =>
      have valid := unasked_valid w _ e made hs hp hu
      rw [← hw'm] at valid
      have hok := edited_settled_ok w' made valid
      simpa [hw'm] using hok

theorem respond_press_left (w : Window) (x y : Float) (clicks mods : UInt32) :
    w.respond (.press x y 0 true clicks mods) =
      let p := App.pointAt x y
      let laid (_ : Unit) := w.laid
      match w.m.prompt with
      | some pr => (w, Window.asked w laid pr (.press x y 0 true clicks mods))
      | none =>
        if w.m.menu.isNone && w.inOtherPane p && ((laid ()).targetAt p).isNone then
          let sw := (w.edited (Model.perform w.reading w.m .switchPane).emitted).settled
          (sw, some (sw.pressDocument sw.presented (p - sw.origin) clicks mods ⟨x, y⟩))
        else (w, Window.unasked w laid (.press x y 0 true clicks mods)) := rfl

private theorem perform_switchPane_silent (r : Model.Reading) (m : Model) :
    SilentStep m (Model.perform r m .switchPane) := by
  show SilentStep m (match m.split with
    | some (other, right) => Model.restIfHidden r (m.switched other right)
    | none => m)
  cases m.split with
  | none => exact SilentStep.refl m
  | some p =>
    exact SilentStep.trans
      (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩ :
        SilentStep m (m.switched p.1 p.2))
      (restIfHidden_silent r _)

/-- **Master whole-event theorem**: every atomic `Window.step` event satisfies
`Accounted` (1.1), `run_joins` (1.1b), `asked_first` (1.7), and `one_open` (3.1e). -/
theorem step_invariants (w : Window) (e : App.Event) (hs : single e) :
    EventOk w.m (w.step e).m := by
  cases e with
  | resize width height =>
    unfold Window.step Window.respond
    dsimp only
    rw [← sized_m w w.d (.ofDevice width.toNat) (.ofDevice height.toNat)]
    exact EventOk.of_docSame (settled_docSame _)
  | density d =>
    unfold Window.step Window.respond
    dsimp only
    rw [← sized_m w d w.width w.height]
    exact EventOk.of_docSame (settled_docSame _)
  | leave | preedit _ _ _ => exact EventOk.refl w.m
  | scroll x y dx dy =>
    unfold Window.step Window.respond
    dsimp only [Window.wheel]
    by_cases hpr : w.m.prompt.isSome = true
    · simp only [hpr, ↓reduceIte]
      cases ha : w.wheelAnswer dy with
      | none => exact EventOk.refl w.m
      | some made =>
        unfold Window.wheelAnswer at ha
        split at ha
        · split at ha
          · cases ha
          · injection ha with eq
            subst made
            apply edited_settled_ok
            refine ⟨rfl, .nothing rfl rfl rfl, fun hr ht => hr ht, fun _ _ hq => hq, fun ho => ?_⟩
            rcases ho with hm | hn
            · exact Or.inl hm
            · simp [hn] at hpr
        · cases ha
    · simp only [Window.noWheelAnswer w dy hpr, ite_eq_right hpr]
      split
      · exact EventOk.refl w.m
      split
      · exact EventOk.refl w.m
      by_cases hio : w.inOtherPane (App.pointAt x y) = true
      · simp only [hio, ↓reduceIte]
        cases w.other with
        | some _ => exact EventOk.refl w.m
        | none => rw [Window.scrolled_m]; exact EventOk.refl w.m
      · simp only [hio, Bool.false_eq_true, ↓reduceIte]; rw [Window.scrolled_m]; exact EventOk.refl w.m
  | press x y btn down clicks mods =>
    by_cases hbd : btn = 0 ∧ down = true
    · obtain ⟨rfl, rfl⟩ := hbd
      unfold Window.step
      rw [respond_press_left]
      dsimp only
      cases hp : w.m.prompt with
      | some pr =>
        dsimp only
        cases ha : Window.asked w (fun _ => w.laid) pr (.press x y 0 true clicks mods) with
        | none => exact EventOk.refl w.m
        | some made => exact edited_settled_ok w made (asked_valid w _ pr _ made hp ha)
      | none =>
        dsimp only
        by_cases hcond : (w.m.menu.isNone && w.inOtherPane (App.pointAt x y) && (w.laid.targetAt (App.pointAt x y)).isNone) = true
        · simp only [hcond, ↓reduceIte]
          have hpv := perform_switchPane_silent w.reading w.m
          have hm : (w.edited (Model.perform w.reading w.m .switchPane).emitted).m =
              (Model.perform w.reading w.m .switchPane).taken := by
            rw [Window.edited_m]
            exact Editor.emitted_all w.m _ (hpv.base.trans w.takenUp)
          have hds0 : DocSame w.m (w.edited (Model.perform w.reading w.m .switchPane).emitted).m := by
            rw [hm]
            exact ⟨hpv.doc, hpv.folds, hpv.undo, hpv.redo, hpv.dirty, hpv.quitAsked, hpv.menu, hpv.prompt, hpv.typingRun⟩
          have hds : DocSame w.m (w.edited (Model.perform w.reading w.m .switchPane).emitted).settled.m :=
            hds0.trans (settled_docSame _)
          exact EventOk.docSame_trans hds (edited_settled_ok _ _ (pressDocument_valid _ _ _ clicks mods _))
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          cases hu : Window.unasked w (fun _ => w.laid) (.press x y 0 true clicks mods) with
          | none => exact EventOk.refl w.m
          | some made =>
            exact edited_settled_ok w made (unasked_valid w (fun _ => w.laid) (.press x y 0 true clicks mods) made trivial hp hu)
    · apply step_default_invariants w w (.press x y btn down clicks mods) hs rfl
      unfold Window.respond
      cases down with
      | false =>
        split
        · contradiction
        · contradiction
        · contradiction
        · contradiction
        · contradiction
        · next _ _ _ _ heq => cases heq
        · rfl
      | true =>
        have hbn : btn ≠ 0 := fun h => hbd ⟨h, rfl⟩
        split
        · contradiction
        · contradiction
        · contradiction
        · contradiction
        · contradiction
        · next _ _ _ _ heq => injection heq with _ _ hb; exact absurd hb hbn
        · rfl
  | move x y => exact step_default_invariants w (w.moving (App.pointAt x y)) (.move x y) hs rfl rfl
  | key code down mods => exact step_default_invariants w w (.key code down mods) hs rfl rfl
  | text t => exact step_default_invariants w w (.text t) hs rfl rfl
  | close => exact step_default_invariants w w .close hs rfl rfl
  | focus on => exact step_default_invariants w w (.focus on) hs rfl rfl


end Progred.Laws
