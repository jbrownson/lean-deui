import Progred.Laws

namespace Progred.Laws

open Deui Deui.Boxes Progred Progred.Boxed

/-- An event that only moves the view, pointer, or cursor (arrows, Home, End,
Escape, pointer move/release, scroll, leave, resize, density). -/
def moves : App.Event → Bool
  | .key code true _ =>
    [Model.keyLeft, Model.keyRight, Model.keyUp, Model.keyDown,
     Model.keyHome, Model.keyEnd, Model.keyEscape].contains code
  | .move .. | .scroll .. | .leave | .resize .. | .density .. | .press _ _ _ false _ _ => true
  | _ => false

/-- A window with no menu open and no prompt asking: keys go to the document. -/
def quiet (w : Window) : Prop := w.m.menu = none ∧ w.m.prompt = none

/-- Ctrl and a letter, with Shift or not. -/
def ctrl (c : Char) (shift : Bool := false) : App.Event :=
  .key c.toNat.toUInt32 true (if shift then 3 else 2)

/-- A key pressed with no modifiers held. -/
def plainKey (code : UInt32) : App.Event := .key code true 0

/-! ### 4.1 Moving leaves the document (Candidate 1.2) -/

private theorem moveCode_mem (code : UInt32)
    (h : [Model.keyLeft, Model.keyRight, Model.keyUp, Model.keyDown,
          Model.keyHome, Model.keyEnd, Model.keyEscape].contains code = true) :
    code = Model.keyLeft ∨ code = Model.keyRight ∨ code = Model.keyUp ∨ code = Model.keyDown ∨
    code = Model.keyHome ∨ code = Model.keyEnd ∨ code = Model.keyEscape := by
  have hmem : code ∈ [Model.keyLeft, Model.keyRight, Model.keyUp, Model.keyDown,
      Model.keyHome, Model.keyEnd, Model.keyEscape] := by
    simpa using h
  simpa using hmem

private theorem moved_text (f g r : Deui.Field) (cp : Option String) (ht : g.text = f.text)
    (h : (if g == f then none else some (g, none)) = some (r, cp)) : r.text = f.text := by
  by_cases hgf : (g == f) = true
  · simp only [hgf, ↓reduceIte] at h; cases h
  · simp only [hgf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact ht

private theorem fieldKey_move_text (f : Deui.Field) (code mods : UInt32)
    (hc : [Model.keyLeft, Model.keyRight, Model.keyUp, Model.keyDown,
           Model.keyHome, Model.keyEnd, Model.keyEscape].contains code = true)
    (g : Deui.Field) (cp : Option String) (h : Model.fieldKey f code mods = some (g, cp)) :
    g.text = f.text := by
  rcases moveCode_mem code hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold Model.fieldKey at h
    dsimp only at h
    simp only [beq_self_eq_true, ↓reduceIte] at h
    exact moved_text f _ g cp (by split <;> rfl) h
  · unfold Model.fieldKey at h
    dsimp only at h
    have hne : (Model.keyRight == Model.keyLeft) = false := by decide
    simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at h
    exact moved_text f _ g cp (by split <;> rfl) h
  · have : Model.fieldKey f Model.keyUp mods = none := by
      unfold Model.fieldKey; dsimp only
      have h1 : (Model.keyUp == Model.keyLeft) = false := by decide
      have h2 : (Model.keyUp == Model.keyRight) = false := by decide
      have h3 : (Model.keyUp == Model.keyHome) = false := by decide
      have h4 : (Model.keyUp == Model.keyEnd) = false := by decide
      have h5 : (Model.keyUp == Model.keyBackspace) = false := by decide
      have h6 : (Model.keyUp == Model.keyDelete) = false := by decide
      have h7 : (Model.keyUp == 'a'.toNat.toUInt32) = false := by decide
      have h8 : (Model.keyUp == 'c'.toNat.toUInt32) = false := by decide
      have h9 : (Model.keyUp == 'x'.toNat.toUInt32) = false := by decide
      simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [this] at h; cases h
  · have : Model.fieldKey f Model.keyDown mods = none := by
      unfold Model.fieldKey; dsimp only
      have h1 : (Model.keyDown == Model.keyLeft) = false := by decide
      have h2 : (Model.keyDown == Model.keyRight) = false := by decide
      have h3 : (Model.keyDown == Model.keyHome) = false := by decide
      have h4 : (Model.keyDown == Model.keyEnd) = false := by decide
      have h5 : (Model.keyDown == Model.keyBackspace) = false := by decide
      have h6 : (Model.keyDown == Model.keyDelete) = false := by decide
      have h7 : (Model.keyDown == 'a'.toNat.toUInt32) = false := by decide
      have h8 : (Model.keyDown == 'c'.toNat.toUInt32) = false := by decide
      have h9 : (Model.keyDown == 'x'.toNat.toUInt32) = false := by decide
      simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [this] at h; cases h
  · unfold Model.fieldKey at h
    dsimp only at h
    have h1 : (Model.keyHome == Model.keyLeft) = false := by decide
    have h2 : (Model.keyHome == Model.keyRight) = false := by decide
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  · unfold Model.fieldKey at h
    dsimp only at h
    have h1 : (Model.keyEnd == Model.keyLeft) = false := by decide
    have h2 : (Model.keyEnd == Model.keyRight) = false := by decide
    have h3 : (Model.keyEnd == Model.keyHome) = false := by decide
    simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  · have : Model.fieldKey f Model.keyEscape mods = none := by
      unfold Model.fieldKey; dsimp only
      have h1 : (Model.keyEscape == Model.keyLeft) = false := by decide
      have h2 : (Model.keyEscape == Model.keyRight) = false := by decide
      have h3 : (Model.keyEscape == Model.keyHome) = false := by decide
      have h4 : (Model.keyEscape == Model.keyEnd) = false := by decide
      have h5 : (Model.keyEscape == Model.keyBackspace) = false := by decide
      have h6 : (Model.keyEscape == Model.keyDelete) = false := by decide
      have h7 : (Model.keyEscape == 'a'.toNat.toUInt32) = false := by decide
      have h8 : (Model.keyEscape == 'c'.toNat.toUInt32) = false := by decide
      have h9 : (Model.keyEscape == 'x'.toNat.toUInt32) = false := by decide
      simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [this] at h; cases h

private theorem moveCode_not_menuKeyed (code : UInt32) (shift : Bool)
    (hc : [Model.keyLeft, Model.keyRight, Model.keyUp, Model.keyDown,
           Model.keyHome, Model.keyEnd, Model.keyEscape].contains code = true) :
    Menu.keyed? code shift = none := by
  rcases moveCode_mem code hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases shift <;> decide

private theorem moveCode_not_return (code : UInt32)
    (hc : [Model.keyLeft, Model.keyRight, Model.keyUp, Model.keyDown,
           Model.keyHome, Model.keyEnd, Model.keyEscape].contains code = true) :
    (code == Model.keyReturn) = false := by
  rcases moveCode_mem code hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem moveCode_not_special (code : UInt32)
    (hc : [Model.keyLeft, Model.keyRight, Model.keyUp, Model.keyDown,
           Model.keyHome, Model.keyEnd, Model.keyEscape].contains code = true) :
    (code == 'y'.toNat.toUInt32) = false ∧
    (code == Model.keyBackspace) = false ∧
    (code == Model.keyDelete) = false ∧
    (code == Model.keyReturn) = false ∧
    (code == Model.keyTab) = false := by
  rcases moveCode_mem code hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem promptKey_move_doc (m : Model) (p : Prompt) (code mods : UInt32)
    (hc : [Model.keyLeft, Model.keyRight, Model.keyUp, Model.keyDown,
           Model.keyHome, Model.keyEnd, Model.keyEscape].contains code = true) :
    (Model.promptKey m p code mods).doc = m.doc := by
  unfold Model.promptKey
  dsimp only
  split
  · rfl
  · rw [moveCode_not_return code hc]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases p with
    | discard _ _ | file _ _ _ => rfl
    | path _ _ _ =>
      dsimp only
      split
      · rfl
      · split <;> rfl

private theorem menuKey_move_doc (r : Model.Reading) (m made : Model) (code : UInt32)
    (hc : [Model.keyLeft, Model.keyRight, Model.keyUp, Model.keyDown,
           Model.keyHome, Model.keyEnd, Model.keyEscape].contains code = true)
    (h : Model.menuKey r m code = some made) : made.doc = m.doc := by
  unfold Model.menuKey at h
  cases hm : m.menu with
  | none =>
    simp only [hm] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · cases h
  | some mc =>
    simp only [hm, Option.some.injEq] at h; subst h
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · rw [moveCode_not_return code hc]; rfl

private theorem key_move_doc (r : Model.Reading) (hr : ReadingSilent r) (m : Model) (code mods : UInt32)
    (hc : [Model.keyLeft, Model.keyRight, Model.keyUp, Model.keyDown,
           Model.keyHome, Model.keyEnd, Model.keyEscape].contains code = true) :
    (Model.key r m code mods).doc = m.doc := by
  have ⟨hny, hnb, hnd, hnr, hnt⟩ := moveCode_not_special code hc
  have hmk : (if (Deui.App.Mods.has mods Deui.App.Mods.control || Deui.App.Mods.has mods Deui.App.Mods.super) = true
      then Menu.keyed? code (Deui.App.Mods.has mods Deui.App.Mods.shift) else none) = none := by
    split
    · exact moveCode_not_menuKeyed code _ hc
    · rfl
  unfold Model.key
  dsimp only
  rw [hmk]
  simp only [hny, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  cases hs : m.selection with
  | none =>
    by_cases hstep : (code == Model.keyDown || code == Model.keyRight || code == Model.keyTab) = true
    · simp only [hstep, ↓reduceIte]; exact (hr.step m true (code == Model.keyTab) (code == Model.keyRight)).doc
    · simp only [hstep, Bool.false_eq_true, ↓reduceIte]
  | some sel =>
    dsimp only
    cases he : sel.editing with
    | some e =>
      dsimp only
      cases hfk : Model.fieldKey (m.typedIn sel e) code mods with
      | some fc =>
        have htxt := fieldKey_move_text (m.typedIn sel e) code mods hc fc.1 fc.2 hfk
        simp only [htxt, beq_self_eq_true, ↓reduceIte]
        rfl
      | none =>
        dsimp only
        by_cases hL : code == Model.keyLeft
        · simp only [hL, ↓reduceIte]
          split
          · rfl
          · exact ((leaving_silent m sel).trans (hr.step _ false false false)).doc
        · simp only [hL, Bool.false_eq_true, ↓reduceIte]
          by_cases hR : code == Model.keyRight
          · simp only [hR, ↓reduceIte]
            split
            · rfl
            · exact ((leaving_silent m sel).trans (hr.step _ true false true)).doc
          · simp only [hR, hnb, hnd, Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            by_cases hU : code == Model.keyUp
            · simp only [hU, ↓reduceIte]
              split
              · rfl
              · split
                · split
                  · rfl
                  · exact ((leaving_silent m sel).trans (hr.line _ false)).doc
                · exact ((leaving_silent m sel).trans (hr.line _ false)).doc
            · simp only [hU, Bool.false_eq_true, ↓reduceIte]
              by_cases hD : code == Model.keyDown
              · simp only [hD, ↓reduceIte]
                split
                · rfl
                · split
                  · split
                    · rfl
                    · exact ((leaving_silent m sel).trans (hr.line _ true)).doc
                  · exact ((leaving_silent m sel).trans (hr.line _ true)).doc
              · simp only [hD, hnr, hnt, Bool.false_eq_true, ↓reduceIte]
                split
                · split
                  · split
                    · exact (stopTyping_silent m sel).doc
                    · rfl
                  · exact (leave_silent r m sel).doc
                · rfl
    | none =>
      dsimp only
      by_cases hL : code == Model.keyLeft
      · simp only [hL, ↓reduceIte]; exact (hr.step m false false false).doc
      · simp only [hL, Bool.false_eq_true, ↓reduceIte]
        by_cases hR : code == Model.keyRight
        · simp only [hR, ↓reduceIte]; exact (hr.step m true false true).doc
        · simp only [hR, Bool.false_eq_true, ↓reduceIte]
          by_cases hU : code == Model.keyUp
          · simp only [hU, ↓reduceIte]; exact (hr.line m false).doc
          · simp only [hU, Bool.false_eq_true, ↓reduceIte]
            by_cases hD : code == Model.keyDown
            · simp only [hD, ↓reduceIte]; exact (hr.line m true).doc
            · simp only [hD, hnt, hnb, hnd, hnr, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
              split <;> rfl

/-- **Moving leaves the document** (Candidate 1.2): arrows, Home, End, Escape,
pointer moves/releases, wheel, leave, resize, and density never change `doc`. -/
theorem moving_doc (w : Window) (e : App.Event) (hm : moves e = true) :
    (w.step e).m.doc = w.m.doc := by
  have hr : ReadingSilent w.reading := boxed_reading_silent w.pageFor
  have hedit : ∀ (w' : Window) (made : Model), made.base = w'.m.toRead → made.doc = w'.m.doc →
      ((w'.edited made.emitted).settled).m.doc = w'.m.doc := by
    intro w' made hbase hdoc
    rw [settled_doc, Window.edited_m, Editor.emitted_all w'.m made hbase]
    exact hdoc
  cases e with
  | resize width height =>
    unfold Window.step Window.respond
    dsimp only
    rw [settled_doc, sized_m]
  | density d =>
    unfold Window.step Window.respond
    dsimp only
    rw [settled_doc, sized_m]
  | leave => rfl
  | scroll x y dx dy =>
    unfold Window.step Window.respond
    dsimp only
    by_cases hpr : w.m.prompt.isSome = true
    · simp only [hpr, ↓reduceIte]
    · simp only [hpr, Bool.false_eq_true, ↓reduceIte]
      by_cases hio : w.inOtherPane (App.pointAt x y) = true
      · simp only [hio, ↓reduceIte]
        cases w.other with
        | some _ => rfl
        | none => rw [Window.scrolled_m]
      · simp only [hio, Bool.false_eq_true, ↓reduceIte]; rw [Window.scrolled_m]
  | move x y =>
    let w' := w.pointed (some (App.pointAt x y))
    have hres : w.respond (.move x y) =
        (w', match w'.m.prompt with
          | some p => Window.asked w' (fun _ => w'.laid) p (.move x y)
          | none => Window.unasked w' (fun _ => w'.laid) (.move x y)) := rfl
    unfold Window.step
    rw [hres]
    cases hp : w'.m.prompt with
    | some p =>
      dsimp only
      cases ha : Window.asked w' (fun _ => w'.laid) p (.move x y) with
      | none => rfl
      | some made =>
        have hv := asked_valid w' _ p (.move x y) made hp ha
        have hdoc : made.doc = w'.m.doc := by
          unfold Window.asked at ha
          cases p with
          | discard _ _ | file _ _ _ => simp at ha
          | path _ _ _ =>
            simp only [Option.bind_eq_some_iff] at ha
            obtain ⟨_, _, hfd⟩ := ha
            unfold Model.promptFieldDragged at hfd
            rw [hp] at hfd
            cases hd : w'.m.drag with
            | none => simp [hd] at hfd
            | some _ =>
              simp only [hd] at hfd
              split at hfd
              · cases hfd
              · simp only [Option.some.injEq] at hfd; subst hfd; rfl
        exact hedit w' made (hv.base.trans w'.takenUp) hdoc
    | none =>
      dsimp only
      cases hu : Window.unasked w' (fun _ => w'.laid) (.move x y) with
      | none => rfl
      | some made =>
        have hv := unasked_valid w' _ (.move x y) made trivial hp hu
        have hdoc : made.doc = w'.m.doc := by
          unfold Window.unasked at hu
          dsimp only at hu
          split at hu
          · exact (dragged_silent _ _ made _ _ hu).doc
          · split at hu
            · cases hu
            · let on : Option Nat := match w'.laid.targetAt (App.pointAt x y) with | some (.menu on) => some on | _ => none
              change (if ((Model.menuMoved w'.m on).menu == w'.m.menu) = true then none else some (Model.menuMoved w'.m on)) = some made at hu
              by_cases hmv : ((Model.menuMoved w'.m on).menu == w'.m.menu) = true
              · simp only [hmv, ↓reduceIte] at hu; cases hu
              · simp only [hmv, Bool.false_eq_true, ↓reduceIte] at hu
                injection hu with hu; subst hu
                unfold Model.menuMoved
                split
                · split
                  · split <;> rfl
                  · split <;> rfl
                · rfl
        exact hedit w' made (hv.base.trans w'.takenUp) hdoc
  | press x y btn down clicks mods =>
    cases down with
    | true => simp [moves] at hm
    | false =>
      have hres : w.respond (.press x y btn false clicks mods) =
          (w, match w.m.prompt with
            | some p => Window.asked w (fun _ => w.laid) p (.press x y btn false clicks mods)
            | none => Window.unasked w (fun _ => w.laid) (.press x y btn false clicks mods)) := by
        unfold Window.respond
        split
        · contradiction
        · contradiction
        · contradiction
        · contradiction
        · next _ _ _ _ heq => cases heq
        · rfl
      unfold Window.step
      rw [hres]
      cases hp : w.m.prompt with
      | some p =>
        dsimp only
        cases ha : Window.asked w (fun _ => w.laid) p (.press x y btn false clicks mods) with
        | none => rfl
        | some made =>
          have hv := asked_valid w _ p _ made hp ha
          have hdoc : made.doc = w.m.doc := by
            by_cases hb : btn = 0
            · subst hb
              unfold Window.asked at ha
              by_cases hdr : w.m.drag.isSome = true
              · simp only [hdr, ↓reduceIte, Option.some.injEq] at ha; subst ha; rfl
              · simp only [hdr, Bool.false_eq_true, ↓reduceIte] at ha; cases ha
            · unfold Window.asked at ha
              split at ha
              · contradiction
              · contradiction
              · next _ _ _ _ heq => cases heq
              · next _ _ _ _ heq => injection heq with _ _ h0; exact absurd h0 hb
              · contradiction
              · cases ha
          exact hedit w made (hv.base.trans w.takenUp) hdoc
      | none =>
        dsimp only
        cases hu : Window.unasked w (fun _ => w.laid) (.press x y btn false clicks mods) with
        | none => rfl
        | some made =>
          have hv := unasked_valid w (fun _ => w.laid) (.press x y btn false clicks mods) made trivial hp hu
          have hdoc : made.doc = w.m.doc := by
            by_cases hb : btn = 0
            · subst hb
              unfold Window.unasked at hu
              by_cases hdr : w.m.drag.isSome = true
              · simp only [hdr, ↓reduceIte, Option.some.injEq] at hu; subst hu; rfl
              · simp only [hdr, Bool.false_eq_true, ↓reduceIte] at hu; cases hu
            · unfold Window.unasked at hu
              split at hu
              · contradiction
              · contradiction
              · next _ _ _ _ heq => cases heq
              · next _ _ _ _ heq => injection heq with _ _ h0; exact absurd h0 hb
              · contradiction
              · cases hu
          exact hedit w made (hv.base.trans w.takenUp) hdoc
  | key code down mods =>
    cases down with
    | false => simp [moves] at hm
    | true =>
      have hc : [Model.keyLeft, Model.keyRight, Model.keyUp, Model.keyDown,
          Model.keyHome, Model.keyEnd, Model.keyEscape].contains code = true := hm
      unfold Window.step Window.respond
      dsimp only
      cases hp : w.m.prompt with
      | some p =>
        dsimp only [Window.asked]
        have hv := promptKey_valid w.m p code mods hp
        exact hedit w _ (hv.base.trans w.takenUp) (promptKey_move_doc w.m p code mods hc)
      | none =>
        dsimp only [Window.unasked]
        cases hmk : Model.menuKey w.reading w.m code with
        | some made =>
          have hv := menuKey_valid w.reading w.m made code hp hmk
          exact hedit w made (hv.base.trans w.takenUp) (menuKey_move_doc w.reading w.m made code hc hmk)
        | none =>
          have hmenu : w.m.menu = none := by
            unfold Model.menuKey at hmk
            cases hm' : w.m.menu with
            | none => rfl
            | some _ => simp [hm'] at hmk
          have hv := key_valid w.reading hr w.m code mods hmenu
          exact hedit w _ (hv.base.trans w.takenUp) (key_move_doc w.reading hr w.m code mods hc)
  | text _ => simp [moves] at hm
  | close => simp [moves] at hm
  | focus _ => simp [moves] at hm

/-! ### 4.2 Undo then Redo as keys restores the document (Candidate 1.3) -/

/-- **Undo, then redo, as keys, gives the document back** (Candidate 1.3). -/
theorem undo_redo (w : Window) (hq : quiet w) (hne : w.m.undo ≠ []) :
    ((w.step (ctrl 'z')).step (ctrl 'z' true)).m.sameDoc w.m := by
  obtain ⟨hmenu, hprompt⟩ := hq
  cases hu : w.m.undo with
  | nil => exact absurd hu hne
  | cons step rest =>
    -- Step 1: Ctrl+Z runs Model.perform .undo = restStepped w.reading w.m.undone
    have hmk1 : Model.menuKey w.reading w.m 'z'.toNat.toUInt32 = none := by
      unfold Model.menuKey
      rw [hmenu]
      have : ('z'.toNat.toUInt32 == Model.keyF10) = false := by decide
      simp only [this, Bool.false_eq_true, ↓reduceIte]
    have hkey1 : Model.key w.reading w.m 'z'.toNat.toUInt32 2 = Model.perform w.reading w.m .undo := by
      unfold Model.key
      have hsh : Deui.App.Mods.has 2 Deui.App.Mods.shift = false := by decide
      have hcm : (Deui.App.Mods.has 2 Deui.App.Mods.control || Deui.App.Mods.has 2 Deui.App.Mods.super) = true := by decide
      have hkd : Menu.keyed? 'z'.toNat.toUInt32 false = some .undo := by decide
      simp only [hsh, hcm, ↓reduceIte, hkd]
    let m1 : Model := { Model.restStepped w.reading w.m.undone with reveal := true }
    have hbase1 : m1.base = w.m.toRead :=
      ((restStepped_silent w.reading w.m.undone).base.trans (Model.undone_base w.m)).trans w.takenUp
    let w1 := w.step (ctrl 'z')
    have hw1 : w1 = (w.edited m1.emitted).settled := by
      show w.step (.key 'z'.toNat.toUInt32 true 2) = _
      unfold Window.step Window.respond
      dsimp only
      rw [hprompt]
      dsimp only [Window.unasked]
      rw [hmk1, hkey1]
      rfl
    have hds1 : DocSame w.m.undone w1.m := by
      rw [hw1]
      have hrs := restStepped_silent w.reading w.m.undone
      have h1 : DocSame w.m.undone m1 :=
        ⟨hrs.doc, hrs.folds, hrs.undo, hrs.redo, hrs.dirty, hrs.quitAsked, hrs.menu, hrs.prompt, hrs.typingRun⟩
      have hm1 : (w.edited m1.emitted).m = m1.taken := by
        rw [Window.edited_m]; exact Editor.emitted_all w.m m1 hbase1
      have h2 : DocSame m1 (w.edited m1.emitted).m := by
        rw [hm1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
      exact (h1.trans h2).trans (settled_docSame _)
    have hmenu1 : w1.m.menu = none := hds1.menu.trans ((Model.undone_menu w.m).trans hmenu)
    have hprompt1 : w1.m.prompt = none := hds1.prompt.trans ((Model.undone_prompt w.m).trans hprompt)
    -- Step 2: Ctrl+Shift+Z runs Model.perform .redo = restStepped w1.reading w1.m.redone
    have hmk2 : Model.menuKey w1.reading w1.m 'z'.toNat.toUInt32 = none := by
      unfold Model.menuKey
      rw [hmenu1]
      have : ('z'.toNat.toUInt32 == Model.keyF10) = false := by decide
      simp only [this, Bool.false_eq_true, ↓reduceIte]
    have hkey2 : Model.key w1.reading w1.m 'z'.toNat.toUInt32 3 = Model.perform w1.reading w1.m .redo := by
      unfold Model.key
      have hsh : Deui.App.Mods.has 3 Deui.App.Mods.shift = true := by decide
      have hcm : (Deui.App.Mods.has 3 Deui.App.Mods.control || Deui.App.Mods.has 3 Deui.App.Mods.super) = true := by decide
      have hkd : Menu.keyed? 'z'.toNat.toUInt32 true = some .redo := by decide
      simp only [hsh, hcm, ↓reduceIte, hkd]
    let m2 : Model := { Model.restStepped w1.reading w1.m.redone with reveal := true }
    have hbase2 : m2.base = w1.m.toRead :=
      ((restStepped_silent w1.reading w1.m.redone).base.trans (Model.redone_base w1.m)).trans w1.takenUp
    have hw2 : w1.step (ctrl 'z' true) = (w1.edited m2.emitted).settled := by
      show w1.step (.key 'z'.toNat.toUInt32 true 3) = _
      unfold Window.step Window.respond
      dsimp only
      rw [hprompt1]
      dsimp only [Window.unasked]
      rw [hmk2, hkey2]
      rfl
    have hds2 : DocSame w1.m.redone (w1.step (ctrl 'z' true)).m := by
      rw [hw2]
      have hrs := restStepped_silent w1.reading w1.m.redone
      have h1 : DocSame w1.m.redone m2 :=
        ⟨hrs.doc, hrs.folds, hrs.undo, hrs.redo, hrs.dirty, hrs.quitAsked, hrs.menu, hrs.prompt, hrs.typingRun⟩
      have hm2 : (w1.edited m2.emitted).m = m2.taken := by
        rw [Window.edited_m]; exact Editor.emitted_all w1.m m2 hbase2
      have h2 : DocSame m2 (w1.edited m2.emitted).m := by
        rw [hm2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
      exact (h1.trans h2).trans (settled_docSame _)
    have h1sd : w1.m.sameDoc w.m.undone := hds1.sameDoc
    have h2sd : (w1.step (ctrl 'z' true)).m.sameDoc w1.m.redone := hds2.sameDoc
    exact (h2sd.trans (Model.redone_sameDoc h1sd hds1.redo)).trans (Model.undone_redone w.m step rest hu)

/-! ### 4.3 Scroll stays within the page (Candidate 3.8) -/

theorem within_idem (w : Window) (page : Page) (s : Offset) :
    w.within page (w.within page s) = w.within page s := by
  unfold Window.within Window.withinHeight
  apply Offset.ext
  show max 0 (min (max 0 (min s.count _)) _) = max 0 (min s.count _)
  omega

theorem scrolled_scroll (w : Window) (to : Offset) : (w.scrolled to).scroll = to := by
  unfold Window.scrolled
  split
  · next h => exact h.symm
  · rfl

theorem scrolled_within_eq (w : Window) (to : Offset) (p : Page) (s : Offset) :
    (w.scrolled to).within p s = w.within p s := by
  unfold Window.scrolled
  split <;> rfl

theorem settled_scroll_within (w : Window) :
    w.settled.scroll = w.settled.within w.settled.page w.settled.scroll := by
  unfold Window.settled Window.scrolledTo
  dsimp only
  rw [Window.withinHeight_layout, scrolled_scroll, scrolled_within_eq, Window.scrolled_page]
  exact (within_idem _ _ _).symm

private theorem scroll_within_of_respond (w w' : Window) (e : App.Event) (om : Option Model)
    (hres : w.respond e = (w', om)) (hw' : w'.scroll = w'.within w'.page w'.scroll) :
    (w.step e).scroll = (w.step e).within (w.step e).page (w.step e).scroll := by
  unfold Window.step
  rw [hres]
  cases om with
  | none => exact hw'
  | some _ => exact settled_scroll_within _

/-- **The scroll stays within the page** (Candidate 3.8): if `w.scroll` is
clamped to `[0, maxScroll]` before an event, it remains so after any event. -/
theorem scroll_within (w : Window) (e : App.Event)
    (h : w.scroll = w.within w.page w.scroll) :
    (w.step e).scroll = (w.step e).within (w.step e).page (w.step e).scroll := by
  cases e with
  | resize width height =>
    unfold Window.step Window.respond
    dsimp only
    exact settled_scroll_within _
  | density d =>
    unfold Window.step Window.respond
    dsimp only
    exact settled_scroll_within _
  | leave => exact h
  | scroll x y dx dy =>
    unfold Window.step Window.respond
    dsimp only
    by_cases hpr : w.m.prompt.isSome = true
    · simp only [hpr, ↓reduceIte]; exact h
    · simp only [hpr, Bool.false_eq_true, ↓reduceIte]
      by_cases hio : w.inOtherPane (App.pointAt x y) = true
      · simp only [hio, ↓reduceIte]
        cases w.other with
        | some _ => exact h
        | none =>
          rw [Window.withinHeight_layout, scrolled_scroll, scrolled_within_eq, Window.scrolled_page]
          exact (within_idem w w.page _).symm
      · simp only [hio, Bool.false_eq_true, ↓reduceIte]
        rw [Window.withinHeight_layout, scrolled_scroll, scrolled_within_eq, Window.scrolled_page]
        exact (within_idem w w.page _).symm
  | press x y btn down clicks mods =>
    by_cases hbd : btn = 0 ∧ down = true
    · obtain ⟨rfl, rfl⟩ := hbd
      cases hp : w.m.prompt with
      | some pr =>
        exact scroll_within_of_respond w w (.press x y 0 true clicks mods)
          (Window.asked w (fun _ => w.laid) pr (.press x y 0 true clicks mods))
          (by rw [respond_press_left]; simp [hp]) h
      | none =>
        by_cases hcond : (w.m.menu.isNone && w.inOtherPane (App.pointAt x y) && (w.laid.targetAt (App.pointAt x y)).isNone) = true
        · unfold Window.step
          rw [respond_press_left]
          dsimp only
          rw [hp]
          dsimp only
          simp only [hcond, ↓reduceIte]
          exact settled_scroll_within _
        · exact scroll_within_of_respond w w (.press x y 0 true clicks mods)
            (Window.unasked w (fun _ => w.laid) (.press x y 0 true clicks mods))
            (by rw [respond_press_left]; dsimp only; rw [hp]; simp [hcond]) h
    · have hres : w.respond (.press x y btn down clicks mods) =
          (w, match w.m.prompt with
            | some p => Window.asked w (fun _ => w.laid) p (.press x y btn down clicks mods)
            | none => Window.unasked w (fun _ => w.laid) (.press x y btn down clicks mods)) := by
        unfold Window.respond
        cases down with
        | false =>
          split
          · contradiction
          · contradiction
          · contradiction
          · contradiction
          · next _ _ _ _ heq => cases heq
          · rfl
        | true =>
          have hbn : btn ≠ 0 := fun h' => hbd ⟨h', rfl⟩
          split
          · contradiction
          · contradiction
          · contradiction
          · contradiction
          · next _ _ _ _ heq => injection heq with _ _ hb; exact absurd hb hbn
          · rfl
      exact scroll_within_of_respond w w (.press x y btn down clicks mods) _ hres h
  | move x y => exact scroll_within_of_respond w (w.pointed (some (App.pointAt x y))) (.move x y) _ rfl h
  | key code down mods => exact scroll_within_of_respond w w (.key code down mods) _ rfl h
  | text t => exact scroll_within_of_respond w w (.text t) _ rfl h
  | close => exact scroll_within_of_respond w w .close _ rfl h
  | focus on => exact scroll_within_of_respond w w (.focus on) _ rfl h

/-! ### 4.4 Escape four times leaves everything (Candidate 3.7) -/

private theorem escape_fieldKey_none (f : Deui.Field) : Model.fieldKey f Model.keyEscape 0 = none := by
  unfold Model.fieldKey; dsimp only
  have h1 : (Model.keyEscape == Model.keyLeft) = false := by decide
  have h2 : (Model.keyEscape == Model.keyRight) = false := by decide
  have h3 : (Model.keyEscape == Model.keyHome) = false := by decide
  have h4 : (Model.keyEscape == Model.keyEnd) = false := by decide
  have h5 : (Model.keyEscape == Model.keyBackspace) = false := by decide
  have h6 : (Model.keyEscape == Model.keyDelete) = false := by decide
  have h7 : (Deui.App.Mods.has 0 Deui.App.Mods.control || Deui.App.Mods.has 0 Deui.App.Mods.super) = false := by decide
  simp [h1, h2, h3, h4, h5, h6, h7]

private theorem selecting_selection (m : Model) (s : Option Selection) : (m.selecting s).selection = s := rfl
private theorem rest_selection (m : Model) (path : Path) : (m.rest path).selection = some { path } := rfl

private theorem restDrawn_selection_no_editing (r : Model.Reading) (m : Model) (path : Path) :
    ∀ sel, (Model.restDrawn r m path).selection = some sel → sel.editing = none := by
  induction hlen : path.length using Nat.strongRecOn generalizing path with
  | _ n ih =>
    unfold Model.restDrawn
    dsimp only
    split
    · intro sel hs; rw [rest_selection] at hs; injection hs with hs; subst hs; rfl
    · rename_i more
      cases path with
      | nil => simp at more
      | cons _ _ => exact ih _ (by subst hlen; simp) _ rfl

private theorem leave_selection_no_editing (r : Model.Reading) (m : Model) (sel : Selection) :
    ∀ s, (Model.leave r m sel).selection = some s → s.editing = none := by
  unfold Model.leave
  split
  · split
    · intro s hs; rw [rest_selection] at hs; injection hs with hs; subst hs; rfl
    · split
      · dsimp only
        split
        · intro s hs; rw [rest_selection] at hs; injection hs with hs; subst hs; rfl
        · exact restDrawn_selection_no_editing r m _
      · exact restDrawn_selection_no_editing r m _
  · intro s hs; rw [selecting_selection] at hs; cases hs

/-- Selection ready to be dismissed in one Escape: either nothing is selected,
nothing is being edited, or the caret is directly in an existing line (not a picker). -/
private def EscapeReady (m : Model) : Prop :=
  ∀ sel, m.selection = some sel →
    sel.editing = none ∨ (sel.stage = .edge ∧ (m.at? sel.path).isSome = true ∧ sel.editing.any (·.picker) = false)

private theorem settled_escapeReady_of_no_editing (w : Window)
    (hne : ∀ sel, w.m.selection = some sel → sel.editing = none) :
    EscapeReady w.settled.m := by
  rw [settled_m]
  intro sel hsel
  have hg : w.grounding.1.selection = some sel := hsel
  unfold Window.grounding at hg
  dsimp only at hg
  have hc : ∀ s, (Model.caretIn w.m).selection = some s →
      s.editing = none ∨ (s.stage = .edge ∧ (w.m.at? s.path).isSome = true ∧ s.editing.any (·.picker) = false) := by
    intro s hs
    unfold Model.caretIn at hs
    cases hw : w.m.selection with
    | none => rw [hw] at hs; dsimp only at hs; rw [hw] at hs; cases hs
    | some s0 =>
      rw [hw] at hs
      dsimp only at hs
      have hs0e : s0.editing = none := hne s0 hw
      split at hs
      · rw [selecting_selection] at hs
        injection hs with hs
        subst hs
        unfold Model.withCaret
        by_cases hcond : (s0.editing.isNone && (s0.stage == .edge) && w.m.doc.writable w.m.library s0.path) = true
        · simp only [hcond, ↓reduceIte]
          cases ha : w.m.at? s0.path with
          | none => exact Or.inl hs0e
          | some v =>
            simp only [Option.bind_some]
            cases hl : Model.lineOf v with
            | none => exact Or.inl hs0e
            | some txt =>
              refine Or.inr ⟨?_, ?_, rfl⟩
              · simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.1.2
              · simp [ha]
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact Or.inl hs0e
      · rw [hw] at hs; injection hs with hs; subst hs; exact Or.inl hs0e
  cases hcs : (Model.caretIn w.m).selection with
  | none => rw [hcs] at hg; dsimp only at hg; rw [hcs] at hg; cases hg
  | some s =>
    rw [hcs] at hg
    dsimp only at hg
    split at hg
    · next hdrawn =>
      rw [hcs] at hg; injection hg with hg; subst hg
      have hres := hc s hcs
      rcases hres with h1 | ⟨h1, h2, h3⟩
      · exact Or.inl h1
      · refine Or.inr ⟨h1, ?_, h3⟩
        have hcar_lib : (Model.caretIn w.m).library = w.m.library := by
          unfold Model.caretIn; cases w.m.selection with | none => rfl | some _ => dsimp only; split <;> rfl
        have hgr_doc : w.grounding.1.doc = w.m.doc := (grounding_silent w).doc
        have hgr_lib : w.grounding.1.library = w.m.library := by
          unfold Window.grounding
          dsimp only
          rw [hcs]
          simp only [hdrawn, ↓reduceIte]
          exact hcar_lib
        show (w.grounding.1.doc.find? w.grounding.1.library s.path).isSome = true
        rw [hgr_doc, hgr_lib]; exact h2
    · dsimp only at hg
      split at hg
      · exact Or.inl (restDrawn_selection_no_editing w.reading (Model.caretIn w.m) s.path.dropLast sel hg)
      · rw [selecting_selection] at hg; cases hg

private theorem settled_selection_none (w : Window) (hn : w.m.selection = none) :
    w.settled.m.selection = none := by
  rw [settled_m]
  show w.grounding.1.selection = none
  unfold Window.grounding
  have hc : (Model.caretIn w.m).selection = none := by simp [Model.caretIn, hn]
  simp [hc]

private theorem escape_closes_prompt (w : Window) : (w.step (plainKey Model.keyEscape)).m.prompt = none := by
  show (w.step (.key Model.keyEscape true 0)).m.prompt = none
  unfold Window.step Window.respond
  dsimp only
  cases hp : w.m.prompt with
  | some p =>
    dsimp only [Window.asked, Model.promptKey]
    simp only [beq_self_eq_true, ↓reduceIte]
    have hds := settled_docSame (w.edited (Model.promptClosed w.m).emitted)
    rw [hds.prompt, Window.edited_m, Editor.emitted_all w.m (Model.promptClosed w.m) w.takenUp]
    rfl
  | none =>
    dsimp only [Window.unasked]
    cases hmk : Model.menuKey w.reading w.m Model.keyEscape with
    | some made =>
      have hv := menuKey_valid w.reading w.m made Model.keyEscape hp hmk
      have hds := settled_docSame (w.edited made.emitted)
      rw [hds.prompt, Window.edited_m, Editor.emitted_all w.m made (hv.base.trans w.takenUp)]
      unfold Model.menuKey at hmk
      cases hm : w.m.menu with
      | none =>
        have hnf : (Model.keyEscape == Model.keyF10) = false := by decide
        simp [hm, hnf] at hmk
      | some mc =>
        simp only [hm, beq_self_eq_true, Bool.or_true, Bool.true_or, ↓reduceIte, Option.some.injEq] at hmk
        subst hmk; exact hp
    | none =>
      have hmenu : w.m.menu = none := by
        unfold Model.menuKey at hmk
        cases hm : w.m.menu with
        | none => rfl
        | some _ => simp [hm] at hmk
      let m' : Model := { Model.key w.reading w.m Model.keyEscape 0 with reveal := true }
      have hv := key_valid w.reading (boxed_reading_silent w.pageFor) w.m Model.keyEscape 0 hmenu
      have hds := settled_docSame (w.edited m'.emitted)
      rw [hds.prompt, Window.edited_m, Editor.emitted_all w.m m' (hv.base.trans w.takenUp)]
      have hkc : (Model.key w.reading w.m Model.keyEscape 0).prompt = w.m.prompt := by
        have hsh : Deui.App.Mods.has 0 Deui.App.Mods.shift = false := by decide
        have hcm : (Deui.App.Mods.has 0 Deui.App.Mods.control || Deui.App.Mods.has 0 Deui.App.Mods.super) = false := by decide
        have ⟨hny, hnb, hnd, hnr, hnt⟩ := moveCode_not_special Model.keyEscape (by decide)
        have hnl : (Model.keyEscape == Model.keyLeft) = false := by decide
        have hnr' : (Model.keyEscape == Model.keyRight) = false := by decide
        have hnu : (Model.keyEscape == Model.keyUp) = false := by decide
        have hnd' : (Model.keyEscape == Model.keyDown) = false := by decide
        unfold Model.key
        simp only [hsh, hcm, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        cases w.m.selection with
        | none => simp [hnd', hnr', hnt]
        | some sel =>
          dsimp only
          cases hed : sel.editing with
          | none =>
            simp only [hnl, hnr', hnu, hnd', hnt, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
            rfl
          | some e =>
            dsimp only
            rw [escape_fieldKey_none]
            simp only [hnl, hnr', hnb, hnd, hnu, hnd', hnr, hnt, Bool.or_self, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
            split
            · split
              · exact (stopTyping_silent w.m sel).prompt
              · rfl
            · exact (leave_silent w.reading w.m sel).prompt
      exact hkc.trans hp

private theorem escape_closes_menu (w : Window) (hp : w.m.prompt = none) :
    (w.step (plainKey Model.keyEscape)).m.menu = none ∧
    (w.step (plainKey Model.keyEscape)).m.prompt = none := by
  refine ⟨?_, escape_closes_prompt w⟩
  show (w.step (.key Model.keyEscape true 0)).m.menu = none
  unfold Window.step Window.respond
  dsimp only
  rw [hp]
  dsimp only [Window.unasked]
  cases hm : w.m.menu with
  | some mc =>
    have hmk : Model.menuKey w.reading w.m Model.keyEscape = some (Model.menuClosed w.m) := by
      unfold Model.menuKey; simp [hm]
    rw [hmk]
    have hds := settled_docSame (w.edited (Model.menuClosed w.m).emitted)
    rw [hds.menu, Window.edited_m, Editor.emitted_all w.m (Model.menuClosed w.m) w.takenUp]
    rfl
  | none =>
    have hmk : Model.menuKey w.reading w.m Model.keyEscape = none := by
      unfold Model.menuKey
      have : (Model.keyEscape == Model.keyF10) = false := by decide
      simp [hm, this]
    rw [hmk]
    let m' : Model := { Model.key w.reading w.m Model.keyEscape 0 with reveal := true }
    have hv := key_valid w.reading (boxed_reading_silent w.pageFor) w.m Model.keyEscape 0 hm
    have hds := settled_docSame (w.edited m'.emitted)
    rw [hds.menu, Window.edited_m, Editor.emitted_all w.m m' (hv.base.trans w.takenUp)]
    show (Model.key w.reading w.m Model.keyEscape 0).menu = none
    have hsh : Deui.App.Mods.has 0 Deui.App.Mods.shift = false := by decide
    have hcm : (Deui.App.Mods.has 0 Deui.App.Mods.control || Deui.App.Mods.has 0 Deui.App.Mods.super) = false := by decide
    have ⟨_, hnb, hnd, hnr, hnt⟩ := moveCode_not_special Model.keyEscape (by decide)
    have hnl : (Model.keyEscape == Model.keyLeft) = false := by decide
    have hnr' : (Model.keyEscape == Model.keyRight) = false := by decide
    have hnu : (Model.keyEscape == Model.keyUp) = false := by decide
    have hnd' : (Model.keyEscape == Model.keyDown) = false := by decide
    unfold Model.key
    simp only [hsh, hcm, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    cases w.m.selection with
    | none => simp [hnd', hnr', hnt, hm]
    | some sel =>
      dsimp only
      cases hed : sel.editing with
      | none =>
        simp only [hnl, hnr', hnu, hnd', hnt, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        exact hm
      | some e =>
        dsimp only
        rw [escape_fieldKey_none]
        simp only [hnl, hnr', hnb, hnd, hnu, hnd', hnr, hnt, Bool.or_self, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        split
        · split
          · exact (stopTyping_silent w.m sel).menu.trans hm
          · exact hm
        · exact (leave_silent w.reading w.m sel).menu.trans hm

private theorem escape_readies (w : Window) (hq : quiet w) :
    quiet (w.step (plainKey Model.keyEscape)) ∧ EscapeReady (w.step (plainKey Model.keyEscape)).m := by
  obtain ⟨hm, hp⟩ := hq
  refine ⟨escape_closes_menu w hp, ?_⟩
  show EscapeReady (w.step (.key Model.keyEscape true 0)).m
  unfold Window.step Window.respond
  dsimp only
  rw [hp]
  dsimp only [Window.unasked]
  have hmk : Model.menuKey w.reading w.m Model.keyEscape = none := by
    unfold Model.menuKey
    have : (Model.keyEscape == Model.keyF10) = false := by decide
    simp [hm, this]
  rw [hmk]
  let m' : Model := { Model.key w.reading w.m Model.keyEscape 0 with reveal := true }
  have hv := key_valid w.reading (boxed_reading_silent w.pageFor) w.m Model.keyEscape 0 hm
  have hm' : (w.edited m'.emitted).m = m'.taken := by
    rw [Window.edited_m]; exact Editor.emitted_all w.m m' (hv.base.trans w.takenUp)
  apply settled_escapeReady_of_no_editing
  rw [hm']
  intro s hs
  change (Model.key w.reading w.m Model.keyEscape 0).selection = some s at hs
  have hsh : Deui.App.Mods.has 0 Deui.App.Mods.shift = false := by decide
  have hcm : (Deui.App.Mods.has 0 Deui.App.Mods.control || Deui.App.Mods.has 0 Deui.App.Mods.super) = false := by decide
  have ⟨_, hnb, hnd, hnr, hnt⟩ := moveCode_not_special Model.keyEscape (by decide)
  have hnl : (Model.keyEscape == Model.keyLeft) = false := by decide
  have hnr' : (Model.keyEscape == Model.keyRight) = false := by decide
  have hnu : (Model.keyEscape == Model.keyUp) = false := by decide
  have hnd' : (Model.keyEscape == Model.keyDown) = false := by decide
  unfold Model.key at hs
  simp only [hsh, hcm, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at hs
  cases hsel : w.m.selection with
  | none =>
    simp [hsel, hnd', hnr', hnt] at hs
  | some sel =>
    rw [hsel] at hs
    dsimp only at hs
    cases hed : sel.editing with
    | none =>
      simp only [hed, hnl, hnr', hnu, hnd', hnt, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hs
      rw [selecting_selection] at hs; cases hs
    | some e =>
      rw [hed] at hs
      dsimp only at hs
      rw [escape_fieldKey_none] at hs
      simp only [hnl, hnr', hnb, hnd, hnu, hnd', hnr, hnt, Bool.or_self, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hs
      split at hs
      · split at hs
        · unfold Model.stopTyping at hs
          split at hs
          · rw [rest_selection] at hs; injection hs with hs; subst hs; rfl
          · rw [selecting_selection] at hs; injection hs with hs; subst hs; rfl
        · rw [selecting_selection] at hs; cases hs
      · exact leave_selection_no_editing w.reading w.m sel s hs

private theorem escape_clears (w : Window) (hq : quiet w) (hr : EscapeReady w.m) :
    (w.step (plainKey Model.keyEscape)).m.selection = none ∧
    (w.step (plainKey Model.keyEscape)).m.menu = none ∧
    (w.step (plainKey Model.keyEscape)).m.prompt = none := by
  obtain ⟨hm, hp⟩ := hq
  have ⟨hm', hp'⟩ := escape_closes_menu w hp
  refine ⟨?_, hm', hp'⟩
  show (w.step (.key Model.keyEscape true 0)).m.selection = none
  unfold Window.step Window.respond
  dsimp only
  rw [hp]
  dsimp only [Window.unasked]
  have hmk : Model.menuKey w.reading w.m Model.keyEscape = none := by
    unfold Model.menuKey
    have : (Model.keyEscape == Model.keyF10) = false := by decide
    simp [hm, this]
  rw [hmk]
  let m' : Model := { Model.key w.reading w.m Model.keyEscape 0 with reveal := true }
  have hv := key_valid w.reading (boxed_reading_silent w.pageFor) w.m Model.keyEscape 0 hm
  apply settled_selection_none
  rw [Window.edited_m, Editor.emitted_all w.m m' (hv.base.trans w.takenUp)]
  show (Model.key w.reading w.m Model.keyEscape 0).selection = none
  have hsh : Deui.App.Mods.has 0 Deui.App.Mods.shift = false := by decide
  have hcm : (Deui.App.Mods.has 0 Deui.App.Mods.control || Deui.App.Mods.has 0 Deui.App.Mods.super) = false := by decide
  have ⟨_, hnb, hnd, hnr, hnt⟩ := moveCode_not_special Model.keyEscape (by decide)
  have hnl : (Model.keyEscape == Model.keyLeft) = false := by decide
  have hnr' : (Model.keyEscape == Model.keyRight) = false := by decide
  have hnu : (Model.keyEscape == Model.keyUp) = false := by decide
  have hnd' : (Model.keyEscape == Model.keyDown) = false := by decide
  unfold Model.key
  simp only [hsh, hcm, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
  cases hsel : w.m.selection with
  | none => simp [hnd', hnr', hnt, hsel]
  | some sel =>
    dsimp only
    rcases hr sel hsel with henone | ⟨hst, hat, hnp⟩
    · rw [henone]
      simp only [hnl, hnr', hnu, hnd', hnt, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      exact selecting_selection w.m none
    · cases hed : sel.editing with
      | none =>
        simp only [hnl, hnr', hnu, hnd', hnt, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        exact selecting_selection w.m none
      | some e =>
        rw [hed] at hnp
        have henp : e.picker = false := by simpa using hnp
        dsimp only
        rw [escape_fieldKey_none]
        simp only [hnl, hnr', hnb, hnd, hnu, hnd', hnr, hnt, hst, hat, henp,
          Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self]
        exact selecting_selection w.m none

/-- **Escape, four times, leaves everything** (Candidate 3.7): from any window
state, four Escape presses leave nothing selected, no menu open, and no prompt
asking. -/
theorem escape_leaves (w : Window) :
    let left := (List.replicate 4 (plainKey Model.keyEscape)).foldl Window.step w
    left.m.selection = none ∧ left.m.menu = none ∧ left.m.prompt = none := by
  have hp1 : (w.step (plainKey Model.keyEscape)).m.prompt = none := escape_closes_prompt w
  have hq2 : quiet ((w.step (plainKey Model.keyEscape)).step (plainKey Model.keyEscape)) :=
    escape_closes_menu _ hp1
  have ⟨hq3, hr3⟩ := escape_readies _ hq2
  exact escape_clears _ hq3 hr3

/-! ### 4.5 A press on nothing selects nothing (Candidate 3.6b) -/

private theorem unasked_press_left (w : Window) (laid : Unit → Window.Laid) (x y : Float) (clicks mods : UInt32) :
    Window.unasked w laid (.press x y 0 true clicks mods) =
      let laid := laid ()
      match laid.targetAt (App.pointAt x y) with
      | some (.menu on) => some (Model.menuPressed w.reading w.m on)
      | some (.offer index) => some (if w.m.menu.isSome then Model.menuClosed w.m else Model.clickedOffer w.m index)
      | some (.prompt _) => none
      | none =>
        some (if w.m.menu.isSome then Model.menuClosed w.m
          else pressed w.look w.m laid.page (App.pointAt x y - laid.origin) clicks mods) := rfl

/-- **A press on nothing selects nothing** (Candidate 3.6b): with no menu or
prompt open, pressing outside the overlay cards, in the active pane, and off
every occurrence clears the selection. -/
theorem press_nothing (w : Window) (x y : Float)
    (hq : quiet w)
    (hactive : w.inOtherPane (App.pointAt x y) = false)
    (hcard : w.laid.targetAt (App.pointAt x y) = none)
    (hoff : ((w.page.pieceAt (App.pointAt x y - w.origin)).bind fun (at_, piece) =>
      occAt piece (App.pointAt x y - w.origin - at_)) = none) :
    (w.step (.press x y 0 true 1 0)).m.selection = none := by
  obtain ⟨hm, hp⟩ := hq
  unfold Window.step
  rw [respond_press_left]
  dsimp only
  rw [hp, hactive]
  simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hun : Window.unasked w (fun _ => w.laid) (.press x y 0 true 1 0) =
      some (w.m.change (.select none)) := by
    rw [unasked_press_left]
    dsimp only
    rw [hcard]
    dsimp only
    rw [hm]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    congr 1
    have hnone : ((w.page.pieceAt (App.pointAt x y - w.origin)).bind fun (at_, piece) =>
        (occAt piece (App.pointAt x y - w.origin - at_)).map fun o => (at_, piece, o)) = none := by
      cases hpa : w.page.pieceAt (App.pointAt x y - w.origin) with
      | none => rfl
      | some ap =>
        rw [hpa] at hoff
        simp only [Option.bind_some] at hoff ⊢
        rw [hoff]; rfl
    unfold pressed
    have hlp : w.laid.page = w.page := rfl
    have hlo : w.laid.origin = w.origin := rfl
    rw [hlp, hlo, hnone]
  rw [hun]
  apply settled_selection_none
  rw [Window.edited_m, Editor.emitted_all w.m (w.m.change (.select none)) w.takenUp]
  rfl

/-! ### 4.6 Text written as typed (Candidate 2.2) -/

private theorem byteArray_toList_eq (b : ByteArray) : b.toList = b.data.toList := by
  have hsz : b.size = b.data.toList.length := rfl
  have go : ∀ (i : Nat) (acc : List UInt8),
      ByteArray.toList.loop b i acc = acc.reverse ++ b.data.toList.drop i := by
    intro i
    induction hn : b.size - i generalizing i with
    | zero =>
      intro acc
      unfold ByteArray.toList.loop
      have hge : ¬ (i < b.size) := by omega
      simp only [hge, ↓reduceIte]
      have hle : b.data.toList.length ≤ i := by omega
      simp [List.drop_eq_nil_of_le hle]
    | succ k ih =>
      intro acc
      unfold ByteArray.toList.loop
      have hlt : i < b.size := by omega
      simp only [hlt, ↓reduceIte]
      rw [ih (i + 1) (by omega)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      congr 1
      have hlt' : i < b.data.toList.length := by omega
      have hget : b.get! i = b.data.toList[i] := by
        simp [ByteArray.get!, hlt]
      rw [hget, ← List.drop_eq_getElem_cons hlt']
  simpa [ByteArray.toList] using go 0 []

theorem utf8_roundtrip (s : String) :
    String.fromUTF8? (ByteArray.mk s.toUTF8.toList.toArray) = some s := by
  have hb : ByteArray.mk s.toUTF8.toList.toArray = s.toByteArray := by
    rw [byteArray_toList_eq]
    cases h : s.toByteArray with
    | mk data => simp [String.toUTF8, h]
  rw [hb, String.fromUTF8?]
  simp [s.isValidUTF8, String.fromUTF8]

theorem Document.find?_of_at? (d : Document) (lib : Library) (path : Path) (v : Value)
    (h : d.at? path = some v) : d.find? lib path = some v := by
  have go : ∀ (path : Path) (cur : Option Value),
      Document.at?.go d cur path = some v → Document.find?.go d lib cur path = some v := by
    intro path
    induction path with
    | nil => intro cur h; exact h
    | cons s rest ih =>
      intro cur h
      cases cur with
      | none => simp [Document.at?.go] at h
      | some u =>
        cases u with
        | cell c =>
          cases s with
          | follow =>
            simp only [Document.at?.go] at h
            cases hd : d.definition? c with
            | none => rw [hd, Document.at_none] at h; cases h
            | some def_ =>
              rw [hd] at h
              simp only [Document.find?.go, Document.lookup?, hd, Option.orElse]
              exact ih (some def_) h
          | key _ | element _ =>
            simp only [Document.at?.go] at h
            exact ih _ h
        | blob _ | list _ | record _ =>
          cases s <;> (simp only [Document.at?.go] at h; exact ih _ h)
  exact go path d.root h

private theorem value_at?_set (v : Value) (steps : TreePath) (new v' : Value)
    (h : v.set steps new = some v') : v'.at? steps = some new := by
  induction steps generalizing v v' with
  | nil => simp [Value.set] at h; subst h; rfl
  | cons s rest ih =>
    cases rest with
    | nil =>
      simp only [Value.set] at h
      simp [Value.at?, Value.step_setStep_same v s new v' h]
    | cons s2 rest2 =>
      simp only [Value.set, Bind.bind, Option.bind_eq_some_iff] at h
      obtain ⟨c, _, inner, hi, hset⟩ := h
      simp only [Value.at?, Value.step_setStep_same v s inner v' hset, Option.bind_some]
      exact ih c inner hi

private theorem value_set_key_record (v : Value) (steps : TreePath) (fields : Record) (k : CellId) (new : Value)
    (h : v.at? steps = some (.record fields)) :
    ∃ v', v.set (steps ++ [.key k]) new = some v' ∧
      v'.at? steps = some (.record (fields.set k trivial new)) := by
  induction steps generalizing v with
  | nil =>
    simp only [Value.at?, Option.some.injEq] at h; subst h
    exact ⟨.record (fields.set k trivial new), rfl, rfl⟩
  | cons s rest ih =>
    simp only [Value.at?, Option.bind_eq_some_iff] at h
    obtain ⟨c, hstep, hc⟩ := h
    obtain ⟨c', hset', hat'⟩ := ih c hc
    have hsome := Value.setStep_some v s c hstep c'
    cases hv' : v.setStep s c' with
    | none => rw [hv'] at hsome; cases hsome
    | some v' =>
      refine ⟨v', ?_, ?_⟩
      · cases rest with
        | nil =>
          simp only [List.nil_append, Value.set] at hset'
          simp only [List.cons_append, List.nil_append, Value.set, Bind.bind, hstep, hset', hv', Option.bind_some]
        | cons _ _ =>
          simp only [List.cons_append] at hset'
          simp only [List.cons_append, Value.set, Bind.bind, hstep, hset', hv', Option.bind_some]
      · simp [Value.at?, Value.step_setStep_same v s c' v' hv', hat']

private theorem value_set_blob_preserves_cells (v v' : Value) (steps : TreePath) (fields : Record)
    (k : CellId) (old b : List UInt8)
    (hat : v.at? steps = some (.record fields))
    (hblob : fields.get? k = some (.blob old))
    (hset : v.set (steps ++ [.key k]) (.blob b) = some v') :
    ∀ (p : TreePath) (c : CellId), v.at? p = some (.cell c) → v'.at? p = some (.cell c) := by
  induction steps generalizing v v' with
  | nil =>
    simp only [Value.at?, Option.some.injEq] at hat; subst hat
    simp only [List.nil_append, Value.set, Value.setStep, Option.some.injEq] at hset; subst hset
    intro p c hp
    cases p with
    | nil => simp [Value.at?] at hp
    | cons s prest =>
      simp only [Value.at?, Option.bind_eq_some_iff] at hp ⊢
      obtain ⟨u, hstep, hu⟩ := hp
      cases s with
      | element _ => simp [Value.step?] at hstep
      | key l =>
        by_cases hlk : l = k
        · subst hlk
          simp only [Value.step?, Value.field?, hblob, Option.some.injEq] at hstep
          subst hstep
          cases prest with
          | nil => simp [Value.at?] at hu
          | cons s' _ => cases s' <;> simp [Value.at?, Value.step?, Value.field?] at hu
        · have hoth := Value.step_setStep_other (.record fields) (.key k) (.blob b)
            (.record (fields.set k trivial (.blob b))) rfl (.key l) (by intro he; cases he; exact hlk rfl)
          exact ⟨u, hoth.trans hstep, hu⟩
  | cons s srest ih =>
    simp only [Value.at?, Option.bind_eq_some_iff] at hat
    obtain ⟨inner, hstep, hinner⟩ := hat
    have hset' : ∃ inner', inner.set (srest ++ [.key k]) (.blob b) = some inner' ∧ v.setStep s inner' = some v' := by
      cases srest with
      | nil =>
        simp only [List.cons_append, List.nil_append, Value.set, Bind.bind, Option.bind_eq_some_iff] at hset
        obtain ⟨u, hu, inner', hi, hv'⟩ := hset
        rw [hstep] at hu; injection hu with hu; subst hu
        exact ⟨inner', hi, hv'⟩
      | cons _ _ =>
        simp only [List.cons_append, Value.set, Bind.bind, Option.bind_eq_some_iff] at hset
        obtain ⟨u, hu, inner', hi, hv'⟩ := hset
        rw [hstep] at hu; injection hu with hu; subst hu
        exact ⟨inner', hi, hv'⟩
    obtain ⟨inner', hinner', hv'⟩ := hset'
    intro p c hp
    cases p with
    | nil =>
      simp only [Value.at?, Option.some.injEq] at hp; subst hp
      cases s <;> simp [Value.setStep] at hv'
    | cons s' prest =>
      simp only [Value.at?, Option.bind_eq_some_iff] at hp ⊢
      obtain ⟨u, hu, hup⟩ := hp
      by_cases hss : s' = s
      · subst s'
        rw [hstep] at hu; injection hu with hu; subst hu
        exact ⟨inner', Value.step_setStep_same v s inner' v' hv', ih inner inner' hinner hinner' prest c hup⟩
      · exact ⟨u, (Value.step_setStep_other v s inner' v' hv' s' hss).trans hu, hup⟩

private theorem document_split_append_key (path : Path) (k : CellId) :
    Document.split (path ++ [.key k]) = ((Document.split path).1, (Document.split path).2 ++ [.key k]) := by
  induction path with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.cons_append, Document.split, ih]
    rcases h : Document.split rest with ⟨_ | toCell, steps⟩ <;> cases s <;> rfl

private theorem document_split_prefix_lt (path toCell : Path) (steps : TreePath)
    (h : Document.split path = (some toCell, steps)) : toCell.length < path.length := by
  have hp := Document.split_path path
  rw [h] at hp
  have hlen := congrArg List.length hp
  simp at hlen
  omega

private theorem document_sameCells_at? (d d' : Document)
    (hroot : ∀ (steps : TreePath) (c : CellId), d.root.bind (·.at? steps) = some (.cell c) →
      d'.root.bind (·.at? steps) = some (.cell c))
    (hcells : ∀ (id : CellId) (steps : TreePath) (c : CellId),
      (d.definition? id).bind (·.at? steps) = some (.cell c) →
      (d'.definition? id).bind (·.at? steps) = some (.cell c)) :
    ∀ (path : Path) (c : CellId), d.at? path = some (.cell c) → d'.at? path = some (.cell c) := by
  intro path
  induction hlen : path.length using Nat.strongRecOn generalizing path with
  | _ n ih =>
    intro c hp
    have hsp := Document.split_path path
    rcases hs : Document.split path with ⟨_ | toCell, steps⟩
    · rw [hs] at hsp
      simp only at hsp
      rw [hsp] at hp ⊢
      show Document.at?.go d' d'.root (steps.map TreeStep.step) = some (.cell c)
      rw [Document.at_inner]
      exact hroot steps c (by simpa [Document.at?, Document.at_inner] using hp)
    · rw [hs] at hsp
      simp only at hsp
      have hlt : toCell.length < n := hlen ▸ document_split_prefix_lt path toCell steps hs
      rw [hsp] at hp ⊢
      show Document.at?.go d' d'.root (toCell ++ .follow :: steps.map TreeStep.step) = some (.cell c)
      simp only [Document.at?, Document.at_append] at hp ⊢
      cases htc : Document.at?.go d d.root toCell with
      | none => rw [htc, Document.at_none] at hp; cases hp
      | some u =>
        rw [htc] at hp
        cases u with
        | blob _ | list _ | record _ =>
          simp [Document.at?.go, Value.pathStep?, Step.tree?, Document.at_none] at hp
        | cell id =>
          have htc' : Document.at?.go d' d'.root toCell = some (.cell id) := ih _ hlt toCell rfl id htc
          rw [htc']
          simp only [Document.at?.go, Document.at_inner] at hp ⊢
          exact hcells id steps c hp

/-- **A text is written as typed** (Candidate 2.2): retyping a text literal
in the document writes its exact UTF-8 bytes so reading `text?` back recovers
the typed string. -/
theorem text_written (m : Model) (sel : Selection) (f : Deui.Field)
    (htext : ((m.doc.at? sel.path).bind (·.text?)).isSome = true) :
    ((Model.retype m sel f).at? sel.path).bind (·.text?) = some f.text := by
  cases hat : m.doc.at? sel.path with
  | none => simp [hat] at htext
  | some v =>
    rw [hat] at htext
    simp only [Option.bind_some] at htext
    cases hv : v with
    | cell _ | blob _ | list _ =>
      rw [hv] at htext; simp [Value.text?, Value.literal?, Value.kind?, Value.field?] at htext
    | record fields =>
      subst hv
      have hkind : (Value.record fields).kind? = some Kinds.text := by
        unfold Value.text? Value.literal? at htext
        split at htext
        · next hk => exact eq_of_beq hk
        · simp at htext
      have hblob : ∃ old, fields.get? Kinds.bytes = some (.blob old) := by
        unfold Value.text? Value.literal? at htext
        simp only [hkind, beq_self_eq_true, ↓reduceIte] at htext
        cases hb : fields.get? Kinds.bytes with
        | none => simp [Value.field?, hb] at htext
        | some u =>
          cases u with
          | blob old => exact ⟨old, rfl⟩
          | cell _ | list _ | record _ => simp [Value.field?, hb] at htext
      obtain ⟨old, hblob⟩ := hblob
      have hfind : m.at? sel.path = some (.record fields) := Document.find?_of_at? m.doc m.library sel.path _ hat
      have hretype : (Model.retype m sel f).doc = (Model.writeLine m sel.path f.text).doc := by
        unfold Model.retype
        simp only [Bool.false_eq_true, ↓reduceIte]
        rfl
      have hretype_lib : (Model.retype m sel f).library = (Model.writeLine m sel.path f.text).library := by
        unfold Model.retype
        simp only [Bool.false_eq_true, ↓reduceIte]
        rfl
      have hwl_eq : Model.writeLine m sel.path f.text =
          (m.write [.set (sel.path ++ [.key Kinds.bytes]) (.blob f.text.toUTF8.toList)] (typing := true)).getD m := by
        unfold Model.writeLine
        simp [hfind, htext]
      -- Show m.doc.set (sel.path ++ [.key Kinds.bytes]) (.blob f.text.toUTF8.toList) succeeds
      have hset_res : ∃ d', m.doc.set (sel.path ++ [.key Kinds.bytes]) (.blob f.text.toUTF8.toList) = some d' ∧
          d'.at? sel.path = some (.record (fields.set Kinds.bytes trivial (.blob f.text.toUTF8.toList))) := by
        have hsp := Document.split_path sel.path
        have hsp_k := document_split_append_key sel.path Kinds.bytes
        rcases hs : Document.split sel.path with ⟨_ | toCell, steps⟩
        · rw [hs] at hsp hsp_k
          simp only at hsp hsp_k
          cases hroot : m.doc.root with
          | none =>
            rw [hsp] at hat
            simp [Document.at?, Document.at_inner, hroot] at hat
          | some r =>
            have hrat : r.at? steps = some (.record fields) := by
              rw [hsp] at hat
              simpa [Document.at?, Document.at_inner, hroot] using hat
            obtain ⟨r', hr'set, hr'at⟩ := value_set_key_record r steps fields Kinds.bytes (.blob f.text.toUTF8.toList) hrat
            refine ⟨{ m.doc with root := some r' }, ?_, ?_⟩
            · unfold Document.set Document.location?
              rw [hsp_k]
              simp only [Option.bind_some]
              cases steps with
              | nil =>
                simp only [List.nil_append] at hr'set
                simp only [List.nil_append, Document.setAt, Document.startValue?, hroot,
                  Bind.bind, Pure.pure, Option.bind_some, hr'set, Document.setStart]
              | cons _ _ =>
                simp only [List.cons_append] at hr'set
                simp only [List.cons_append, Document.setAt, Document.startValue?, hroot,
                  Bind.bind, Pure.pure, Option.bind_some, hr'set, Document.setStart]
            · rw [hsp]
              simp [Document.at?, Document.at_inner, hr'at]
        · rw [hs] at hsp hsp_k
          simp only at hsp hsp_k
          have hat_tc : ∃ c r, m.doc.at? toCell = some (.cell c) ∧ m.doc.definition? c = some r ∧
              r.at? steps = some (.record fields) := by
            rw [hsp] at hat
            simp only [Document.at?, Document.at_append] at hat
            cases htc : Document.at?.go m.doc m.doc.root toCell with
            | none => rw [htc, Document.at_none] at hat; cases hat
            | some u =>
              rw [htc] at hat
              cases u with
              | cell c =>
                simp only [Document.at?.go, Document.at_inner] at hat
                cases hd : m.doc.definition? c with
                | none => rw [hd] at hat; cases hat
                | some r => rw [hd] at hat; exact ⟨c, r, htc, hd, hat⟩
              | blob _ | list _ | record _ =>
                simp [Document.at?.go, Value.pathStep?, Step.tree?, Document.at_none] at hat
          obtain ⟨c, r, htc, hdef, hrat⟩ := hat_tc
          obtain ⟨r', hr'set, hr'at⟩ := value_set_key_record r steps fields Kinds.bytes (.blob f.text.toUTF8.toList) hrat
          let d' : Document := { m.doc with cells := m.doc.cells.insert c r' }
          have hpres := value_set_blob_preserves_cells r r' steps fields Kinds.bytes old f.text.toUTF8.toList hrat hblob hr'set
          have htc' : d'.at? toCell = some (.cell c) := by
            apply document_sameCells_at? m.doc d' (fun _ _ h => h)
            · intro id st x hid
              by_cases hidc : id = c
              · subst hidc
                rw [hdef] at hid
                simp only [Option.bind_some] at hid
                have hdef' : d'.definition? id = some r' := by
                  simp [d', Document.definition?, Std.ExtTreeMap.get?_eq_getElem?]
                rw [hdef']
                exact hpres st x hid
              · have hdef' : d'.definition? id = m.doc.definition? id := by
                  have hne_cmp : compare c id ≠ .eq := fun h => hidc (Std.LawfulEqCmp.eq_of_compare h).symm
                  simp [d', Document.definition?, Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert, hne_cmp]
                rw [hdef']; exact hid
            · exact htc
          refine ⟨d', ?_, ?_⟩
          · unfold Document.set Document.location?
            rw [hsp_k]
            simp only [htc, Option.bind_some]
            cases steps with
            | nil =>
              simp only [List.nil_append] at hr'set
              simp only [List.nil_append, Document.setAt, Document.startValue?, hdef,
                Bind.bind, Pure.pure, Option.bind_some, hr'set, Document.setStart, d']
            | cons _ _ =>
              simp only [List.cons_append] at hr'set
              simp only [List.cons_append, Document.setAt, Document.startValue?, hdef,
                Bind.bind, Pure.pure, Option.bind_some, hr'set, Document.setStart, d']
          · rw [hsp]
            simp only [Document.at?, Document.at_append]
            have htc'' : Document.at?.go d' d'.root toCell = some (.cell c) := htc'
            rw [htc'']
            have hdef' : d'.definition? c = some r' := by
              simp [d', Document.definition?, Std.ExtTreeMap.get?_eq_getElem?]
            simp [Document.at?.go, hdef', Document.at_inner, hr'at]
      obtain ⟨d', hd'set, hd'at⟩ := hset_res
      have hwd := Model.write_doc m [.set (sel.path ++ [.key Kinds.bytes]) (.blob f.text.toUTF8.toList)] true
      simp only [Model.Write.madeAll, Model.Write.made, hd'set, Option.bind_some] at hwd
      cases hw : m.write [.set (sel.path ++ [.key Kinds.bytes]) (.blob f.text.toUTF8.toList)] true with
      | none => rw [hw] at hwd; cases hwd
      | some made =>
        rw [hw] at hwd
        simp only [Option.map_some, Option.some.injEq] at hwd
        have hm_doc : (Model.retype m sel f).doc = d' := by
          rw [hretype, hwl_eq, hw]; exact hwd
        have hm_lib : (Model.retype m sel f).library = m.library := by
          rw [hretype_lib, hwl_eq, hw]
          simp only [Model.write, Option.map_eq_some_iff] at hw
          obtain ⟨_, _, rfl⟩ := hw
          exact Model.changing_library _ m
        have hres_at : (Model.retype m sel f).at? sel.path =
            some (.record (fields.set Kinds.bytes trivial (.blob f.text.toUTF8.toList))) := by
          show (Model.retype m sel f).doc.find? (Model.retype m sel f).library sel.path = _
          rw [hm_doc, hm_lib]
          exact Document.find?_of_at? d' m.library sel.path _ hd'at
        rw [hres_at]
        simp only [Option.bind_some]
        have hne_ib : Kinds.isa ≠ Kinds.bytes := by decide
        have hkind' : (Value.record (fields.set Kinds.bytes trivial (.blob f.text.toUTF8.toList))).kind? = some Kinds.text := by
          unfold Value.kind? Value.field?
          dsimp only
          have hget : (fields.set Kinds.bytes trivial (.blob f.text.toUTF8.toList)).get? Kinds.isa = fields.get? Kinds.isa :=
            Ordered.get?_set_other fields Kinds.bytes trivial (.blob f.text.toUTF8.toList) Kinds.isa hne_ib
          rw [hget]
          exact hkind
        have hbytes' : (Value.record (fields.set Kinds.bytes trivial (.blob f.text.toUTF8.toList))).field? Kinds.bytes =
            some (.blob f.text.toUTF8.toList) := by
          show (fields.set Kinds.bytes trivial (.blob f.text.toUTF8.toList)).get? Kinds.bytes = _
          exact Ordered.get?_set_same fields Kinds.bytes trivial (.blob f.text.toUTF8.toList)
        unfold Value.text? Value.literal?
        simp only [hkind', beq_self_eq_true, ↓reduceIte, hbytes', Option.bind_some]
        exact utf8_roundtrip f.text

/-! ### 4.7 Clipboard laws (Candidates 4.1, 4.4, 4.2) -/

/-- **What's copied reads back** (Candidate 4.1): copying a selected value
produces GID text that parses back to a document with that exact root value. -/
theorem copied_reads (m : Model) (sel : Selection) (v : Value) (others : List (String × CellId))
    (hs : m.selection = some sel) (ha : m.at? sel.path = some v) :
    ∃ text, Model.clipping m = some text ∧ (GidText.load others text).map (·.root) = .ok (some v) := by
  refine ⟨GidText.write { root := some v, cells := Model.reach m.doc (GidText.mentions v) } m.library, ?_, ?_⟩
  · simp [Model.clipping, hs, ha]
  · rw [GidText.load_write _ m.library others]; rfl

private theorem list_takeWhile_eq_self {α : Type} (p : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, p x = true) → l.takeWhile p = l
  | [], _ => rfl
  | x :: xs, h => by
    have hx : p x = true := h x (by simp)
    simp [List.takeWhile, hx, list_takeWhile_eq_self p xs (fun y hy => h y (by simp [hy]))]

/-- **A copied line, pasted in a line, puts its text there** (Candidate 4.4):
pasting a copied text, number, or name (without line breaks) while editing a
line inserts its text at the caret. -/
theorem pasted_line (m : Model) (sel : Selection) (caret : Nat) (rested : Bool)
    (text : String) (clip : Document) (v : Value) (s : String)
    (hs : m.selection = some sel)
    (he : sel.editing = some (.line caret caret rested))
    (hroot : clip.root = some v)
    (hline : Model.lineOf v = some s)
    (hnolf : ∀ c ∈ s.toList, c ≠ '\n' ∧ c ≠ '\r') :
    let made := Model.pasted m text (some clip)
    (made.selection.bind fun now => now.editing.map (made.typedIn now)) =
      some ((m.typedIn sel (.line caret caret rested)).put s) := by
  have htw : String.ofList (s.toList.takeWhile fun c => c != '\n' && c != '\r') = s := by
    have hpred : ∀ c ∈ s.toList, (c != '\n' && c != '\r') = true := by
      intro c hc
      obtain ⟨h1, h2⟩ := hnolf c hc
      simp [bne_iff_ne, h1, h2]
    rw [list_takeWhile_eq_self _ s.toList hpred, String.ofList_toList]
  have hbuilt : (Option.bind (some clip) (·.root)).any (fun v => (Model.lineOf v).isNone) = false := by
    simp [hroot, hline]
  have hp : Model.pasted m text (some clip) =
      Model.retype m sel ((m.typedIn sel (.line caret caret rested)).put s) false := by
    unfold Model.pasted
    simp [hs, he, hroot, hline, htw, Editing.picker]
  dsimp only
  rw [hp]
  exact Model.retype_typed m sel _ false (Deui.Field.put_ok _ s (Model.typedIn_line_ok m sel caret caret rested))

/-- Whether writing at `path` does not alter the prefix leading to its target
cell: automatically true for any path with no `.follow` (under the root), and
for any non-cyclic path through cell definitions. -/
def AcyclicAt (d : Document) (path : Path) : Prop :=
  ∀ (toCell : Path) (steps : TreePath) (c : CellId) (d' : Document),
    Document.split path = (some toCell, steps) →
    d.at? toCell = some (.cell c) →
    (∀ (x : CellId), d'.cells[x]? = d.cells[x]? ∨ x = c) →
    d'.root = d.root →
    d'.at? toCell = some (.cell c)

/-- Any path with no `.follow` (directly under the root) is trivially `AcyclicAt`. -/
theorem AcyclicAt.of_root (d : Document) (path : Path) (h : (Document.split path).1 = none) :
    AcyclicAt d path := by
  intro toCell steps _ _ hsp; rw [hsp] at h; cases h

private theorem document_extend_at? (d d' : Document) (hroot : d'.root = d.root)
    (hcells : ∀ (c : CellId) (v : Value), d.cells[c]? = some v → d'.cells[c]? = some v) :
    ∀ (path : Path) (u : Value), d.at? path = some u → d'.at? path = some u := by
  have go : ∀ (path : Path) (cur : Option Value) (u : Value),
      Document.at?.go d cur path = some u → Document.at?.go d' cur path = some u := by
    intro path
    induction path with
    | nil => intro cur u h; exact h
    | cons s rest ih =>
      intro cur u h
      cases cur with
      | none => simp [Document.at?.go] at h
      | some w =>
        cases w with
        | cell c =>
          cases s with
          | follow =>
            simp only [Document.at?.go] at h ⊢
            cases hd : d.definition? c with
            | none => rw [hd, Document.at_none] at h; cases h
            | some def_ =>
              rw [hd] at h
              have hd' : d'.definition? c = some def_ := by
                simp only [Document.definition?, Std.ExtTreeMap.get?_eq_getElem?] at hd ⊢
                exact hcells c def_ hd
              rw [hd']
              exact ih (some def_) u h
          | key _ | element _ =>
            simp only [Document.at?.go] at h ⊢
            exact ih _ u h
        | blob _ | list _ | record _ =>
          simp only [Document.at?.go] at h ⊢
          exact ih _ u h
  intro path u h
  show Document.at?.go d' d'.root path = some u
  rw [hroot]
  exact go path d.root u h

private theorem madeAll_append (d : Document) (xs ys : List Model.Write) :
    Model.Write.madeAll d (xs ++ ys) = (Model.Write.madeAll d xs).bind (Model.Write.madeAll · ys) := by
  induction xs generalizing d with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.cons_append, Model.Write.madeAll]
    cases w.made d with
    | none => rfl
    | some d1 => exact ih d1

private theorem madeAll_defines_extends (d0 : Document) (ws : List Model.Write)
    (hall : ∀ w ∈ ws, ∃ (c : CellId) (v : Value), w = .define c v ∧ d0.cells[c]? = none) :
    ∀ d : Document, (∀ (c : CellId) (v : Value), d0.cells[c]? = some v → d.cells[c]? = some v) →
      ∃ d', Model.Write.madeAll d ws = some d' ∧ d'.root = d.root ∧
        ∀ (c : CellId) (v : Value), d0.cells[c]? = some v → d'.cells[c]? = some v := by
  induction ws with
  | nil => intro d hd; exact ⟨d, rfl, rfl, hd⟩
  | cons w rest ih =>
    intro d hd
    obtain ⟨c, v, rfl, hnone⟩ := hall w (by simp)
    have hstep : ∀ (k : CellId) (u : Value), d0.cells[k]? = some u → ({ d with cells := d.cells.insert c v } : Document).cells[k]? = some u := by
      intro k u hk
      have hne_cmp : compare c k ≠ .eq := by
        intro hcmp; have heq := Std.LawfulEqCmp.eq_of_compare hcmp; subst heq; rw [hnone] at hk; cases hk
      simp [Std.ExtTreeMap.getElem?_insert, hne_cmp, hd k u hk]
    obtain ⟨d', hm, hr, hc⟩ := ih (fun x hx => hall x (by simp [hx])) _ hstep
    exact ⟨d', by simpa [Model.Write.madeAll, Model.Write.made] using hm, hr, hc⟩

/-- **A value pasted in an empty place is there** (Candidate 4.2): pasting a
parsed document at a writable, non-cyclic pending hole places its root value
at the selected path. -/
theorem pasted_value (m : Model) (sel : Selection) (text : String) (clip : Document) (v : Value)
    (hs : m.selection = some sel)
    (hed : sel.editing = none)
    (hstage : sel.stage = .pending)
    (hroot : clip.root = some v)
    (hwr : m.doc.writable m.library sel.path = true)
    (hset : (m.doc.set sel.path v).isSome = true)
    (hacyc : AcyclicAt m.doc sel.path) :
    (Model.pasted m text (some clip)).at? sel.path = some v := by
  let brought : List Model.Write := clip.cells.foldr (init := []) fun c d (acc : List Model.Write) =>
    if m.doc.cells.contains c then acc else .define c d :: acc
  have hall : ∀ w ∈ brought, ∃ c d, w = .define c d ∧ m.doc.cells[c]? = none := by
    have hfold : ∀ (entries : List (CellId × Value)) (acc : List Model.Write),
        (∀ w ∈ acc, ∃ c d, w = .define c d ∧ m.doc.cells[c]? = none) →
        ∀ w ∈ entries.foldr (fun kv acc => if m.doc.cells.contains kv.1 then acc else .define kv.1 kv.2 :: acc) acc,
          ∃ c d, w = .define c d ∧ m.doc.cells[c]? = none := by
      intro entries
      induction entries with
      | nil => intro acc hacc; exact hacc
      | cons kv rest ih =>
        intro acc hacc w hw
        dsimp only [List.foldr] at hw
        split at hw
        · exact ih acc hacc w hw
        · next hnc =>
          simp only [List.mem_cons] at hw
          rcases hw with rfl | hmem
          · refine ⟨kv.1, kv.2, rfl, ?_⟩
            have hfalse : m.doc.cells.contains kv.1 = false := by
              cases hc : m.doc.cells.contains kv.1
              · rfl
              · exact absurd hc hnc
            exact Std.ExtTreeMap.getElem?_eq_none (by simp [Std.ExtTreeMap.mem_iff_contains, hfalse])
          · exact ih acc hacc w hmem
    intro w hw
    have heq : brought = clip.cells.toList.foldr
        (fun kv acc => if m.doc.cells.contains kv.1 then acc else .define kv.1 kv.2 :: acc) [] := by
      simp [brought, Std.ExtTreeMap.foldr_eq_foldr_toList]
    rw [heq] at hw
    exact hfold clip.cells.toList [] (fun _ h => by cases h) w hw
  obtain ⟨db, hdb_made, hdb_root, hdb_cells⟩ := madeAll_defines_extends m.doc brought hall m.doc (fun _ _ h => h)
  -- Since m.doc.set sel.path v = some _, db.set sel.path v = some d2 and d2.at? sel.path = some v
  have hdb_set : ∃ d2, db.set sel.path v = some d2 ∧ d2.at? sel.path = some v := by
    have hsp := Document.split_path sel.path
    rcases hsp_eq : Document.split sel.path with ⟨_ | toCell, steps⟩
    · rw [hsp_eq] at hsp
      simp only at hsp
      unfold Document.set Document.location? at hset ⊢
      rw [hsp_eq] at hset ⊢
      simp only [Option.bind_some] at hset ⊢
      unfold Document.setAt at hset ⊢
      cases steps with
      | nil =>
        refine ⟨db.setStart .root (some v), rfl, ?_⟩
        rw [hsp]; rfl
      | cons s srest =>
        simp only [Document.startValue?, hdb_root, Bind.bind, Pure.pure] at hset ⊢
        cases hr : m.doc.root with
        | none => simp [hr] at hset
        | some r =>
          rw [hr] at hset
          simp only [Option.bind_some] at hset ⊢
          cases hvs : r.set (s :: srest) v with
          | none => simp [hvs] at hset
          | some inner =>
            refine ⟨db.setStart .root (some inner), by simp, ?_⟩
            rw [hsp]
            show Document.at?.go _ (some inner) ((s :: srest).map TreeStep.step) = some v
            rw [Document.at_inner]
            exact value_at?_set r (s :: srest) v inner hvs
    · rw [hsp_eq] at hsp
      simp only at hsp
      unfold Document.set Document.location? at hset ⊢
      rw [hsp_eq] at hset ⊢
      cases htc : m.doc.at? toCell with
      | none => simp [htc] at hset
      | some u =>
        simp only [htc] at hset
        cases u with
        | blob _ | list _ | record _ => simp at hset
        | cell c =>
          have htc_db : db.at? toCell = some (.cell c) :=
            document_extend_at? m.doc db hdb_root hdb_cells toCell (.cell c) htc
          dsimp only
          rw [htc_db]
          simp only [Option.bind_some] at hset ⊢
          unfold Document.setAt at hset ⊢
          cases steps with
          | nil =>
            let d2 := db.setStart (.cell c) (some v)
            refine ⟨d2, rfl, ?_⟩
            have htc2 : d2.at? toCell = some (.cell c) := by
              have htc_orig : ({ m.doc with cells := m.doc.cells.insert c v } : Document).at? toCell = some (.cell c) :=
                hacyc toCell [] c { m.doc with cells := m.doc.cells.insert c v } hsp_eq htc
                  (fun x => by
                    by_cases hxc : x = c
                    · exact Or.inr hxc
                    · have hne_cmp : compare c x ≠ .eq := fun h => hxc (Std.LawfulEqCmp.eq_of_compare h).symm
                      exact Or.inl (by simp [Std.ExtTreeMap.getElem?_insert, hne_cmp]))
                  rfl
              apply document_extend_at? { m.doc with cells := m.doc.cells.insert c v } d2 hdb_root
              · intro x w hx
                by_cases hxc : x = c
                · subst hxc
                  simp only [Std.ExtTreeMap.getElem?_insert, Std.ReflCmp.compare_self, ↓reduceIte, Option.some.injEq] at hx
                  subst hx
                  simp [d2, Document.setStart, Std.ReflCmp.compare_self]
                · have hne_cmp : compare c x ≠ .eq := fun h => hxc (Std.LawfulEqCmp.eq_of_compare h).symm
                  simp only [Std.ExtTreeMap.getElem?_insert, hne_cmp, ↓reduceIte] at hx
                  simp [d2, Document.setStart, Std.ExtTreeMap.getElem?_insert, hne_cmp, hdb_cells x w hx]
              · exact htc_orig
            rw [hsp]
            simp only [Document.at?, Document.at_append]
            have htc2' : Document.at?.go d2 d2.root toCell = some (.cell c) := htc2
            rw [htc2']
            simp [Document.at?.go, d2, Document.setStart, Document.definition?, Std.ExtTreeMap.get?_eq_getElem?]
          | cons s srest =>
            simp only [Document.startValue?, Bind.bind, Pure.pure] at hset ⊢
            cases hdef : m.doc.definition? c with
            | none => simp [hdef] at hset
            | some r =>
              rw [hdef] at hset
              have hdef_db : db.definition? c = some r := by
                simp only [Document.definition?, Std.ExtTreeMap.get?_eq_getElem?] at hdef ⊢
                exact hdb_cells c r hdef
              rw [hdef_db]
              simp only [Option.bind_some] at hset ⊢
              cases hvs : r.set (s :: srest) v with
              | none => simp [hvs] at hset
              | some inner =>
                let d2 := db.setStart (.cell c) (some inner)
                refine ⟨d2, by simp [d2], ?_⟩
                have htc2 : d2.at? toCell = some (.cell c) := by
                  have htc_orig : ({ m.doc with cells := m.doc.cells.insert c inner } : Document).at? toCell = some (.cell c) :=
                    hacyc toCell (s :: srest) c { m.doc with cells := m.doc.cells.insert c inner } hsp_eq htc
                      (fun x => by
                        by_cases hxc : x = c
                        · exact Or.inr hxc
                        · have hne_cmp : compare c x ≠ .eq := fun h => hxc (Std.LawfulEqCmp.eq_of_compare h).symm
                          exact Or.inl (by simp [Std.ExtTreeMap.getElem?_insert, hne_cmp]))
                      rfl
                  apply document_extend_at? { m.doc with cells := m.doc.cells.insert c inner } d2 hdb_root
                  · intro x w hx
                    by_cases hxc : x = c
                    · subst hxc
                      simp only [Std.ExtTreeMap.getElem?_insert, Std.ReflCmp.compare_self, ↓reduceIte, Option.some.injEq] at hx
                      subst hx
                      simp [d2, Document.setStart, Std.ReflCmp.compare_self]
                    · have hne_cmp : compare c x ≠ .eq := fun h => hxc (Std.LawfulEqCmp.eq_of_compare h).symm
                      simp only [Std.ExtTreeMap.getElem?_insert, hne_cmp, ↓reduceIte] at hx
                      simp [d2, Document.setStart, Std.ExtTreeMap.getElem?_insert, hne_cmp, hdb_cells x w hx]
                  · exact htc_orig
                rw [hsp]
                simp only [Document.at?, Document.at_append]
                have htc2' : Document.at?.go d2 d2.root toCell = some (.cell c) := htc2
                rw [htc2']
                have hdef2 : d2.definition? c = some inner := by
                  simp [d2, Document.setStart, Document.definition?, Std.ExtTreeMap.get?_eq_getElem?]
                simp only [Document.at?.go, hdef2]
                rw [Document.at_inner]
                exact value_at?_set r (s :: srest) v inner hvs
  obtain ⟨d2, hd2_set, hd2_at⟩ := hdb_set
  have hwd := Model.write_doc m (brought ++ [.set sel.path v]) false
  rw [madeAll_append, hdb_made] at hwd
  simp only [Option.bind_some, Model.Write.madeAll, Model.Write.made, hd2_set] at hwd
  cases hw : m.write (brought ++ [.set sel.path v]) false with
  | none => rw [hw] at hwd; cases hwd
  | some made =>
    rw [hw] at hwd
    simp only [Option.map_some, Option.some.injEq] at hwd
    have hp_eq : Model.pasted m text (some clip) = (made.unfolded sel.path).rest sel.path := by
      unfold Model.pasted
      simp only [hs, hed, hstage, hroot, hwr, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Bool.not_true, Option.bind_some, Option.map_some]
      change (match m.write (brought ++ [.set sel.path v]) false with
        | some made => (made.unfolded sel.path).rest sel.path
        | none => m) = _
      rw [hw]
    rw [hp_eq]
    have hdoc : ((made.unfolded sel.path).rest sel.path).doc = d2 :=
      ((unfolded_fold made sel.path).doc).trans hwd
    have hlib : ((made.unfolded sel.path).rest sel.path).library = m.library := by
      have hu_lib : (made.unfolded sel.path).library = made.library := by
        unfold Model.unfolded; split <;> rfl
      have hm_lib : made.library = m.library := by
        simp only [Model.write, Option.map_eq_some_iff] at hw
        obtain ⟨_, _, rfl⟩ := hw
        exact Model.changing_library _ m
      exact hu_lib.trans hm_lib
    show ((made.unfolded sel.path).rest sel.path).doc.find? ((made.unfolded sel.path).rest sel.path).library sel.path = some v
    rw [hdoc, hlib]
    exact Document.find?_of_at? d2 m.library sel.path v hd2_at

end Progred.Laws


