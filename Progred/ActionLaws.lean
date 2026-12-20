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

private theorem promptKey_move_doc (r : Model.Reading) (m : Model) (p : Prompt) (code mods : UInt32)
    (hc : [Model.keyLeft, Model.keyRight, Model.keyUp, Model.keyDown,
           Model.keyHome, Model.keyEnd, Model.keyEscape].contains code = true) :
    (Model.promptKey r m p code mods).doc = m.doc := by
  unfold Model.promptKey
  dsimp only
  split
  · rfl
  · split
    · rw [moveCode_not_return code hc]
      exact browseReply_doc r m _
    rw [moveCode_not_return code hc]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases p with
    | browse _ | discard _ _ | file _ _ _ => rfl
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
    dsimp only
    split
    · exact (hr.step m _ _ _).doc
    · rfl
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
pointer moves (when not scrubbing a number), releases, wheel, leave, resize,
and density never change `doc`. -/
theorem moving_doc (w : Window) (e : App.Event) (hm : moves e = true) (hns : w.m.scrub = none) :
    (w.step e).m.doc = w.m.doc := by
  have hr : ReadingSilent w.reading := boxed_reading_silent w.pageFor w.look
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
    dsimp only [Window.wheel]
    by_cases hpr : w.m.prompt.isSome = true
    · simp only [hpr, ↓reduceIte]
      cases ha : w.wheelAnswer dy with
      | none => rfl
      | some made =>
        unfold Window.wheelAnswer at ha
        split at ha
        · split at ha
          · cases ha
          · injection ha with eq
            subst made
            exact hedit w _ w.takenUp rfl
        · cases ha
    · simp only [Window.noWheelAnswer w dy hpr, ite_eq_right hpr]
      split
      · rfl
      split
      · rfl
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
          | discard _ _ | file _ _ _ => simp [Prompt.field?] at ha
          | browse _ | path _ _ _ =>
            simp only [Prompt.field?, Option.bind_eq_some_iff] at ha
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
          have hns' : w'.m.scrub = none := hns
          simp only [hns', Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hu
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
              by_cases hdr : (w.m.drag.isSome || w.m.scrub.isSome) = true
              · simp only [hdr, ↓reduceIte, Option.some.injEq] at hu; subst hu; rfl
              · simp only [hdr, Bool.false_eq_true, ↓reduceIte] at hu; cases hu
            · unfold Window.unasked at hu
              split at hu
              · contradiction
              · contradiction
              · next _ _ _ _ heq => cases heq
              · next _ _ _ _ heq => injection heq with _ _ h0; exact absurd h0 hb
              · contradiction
              · contradiction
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
        have hv := promptKey_valid w.reading w.m p code mods hp
        exact hedit w _ (hv.base.trans w.takenUp) (promptKey_move_doc w.reading w.m p code mods hc)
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
  | focus _ | preedit _ _ _ => simp [moves] at hm

/-- A close request goes through Quit. With changes outstanding it
leaves the document open and asks before losing them. -/
theorem close_dirty (w : Window) (hd : w.m.dirty = true) (hp : w.m.prompt = none)
    (hq : w.m.quitAsked = false) :
    let m := (w.step .close).m
    m.doc = w.m.doc ∧ m.dirty = true ∧ m.quitAsked = false ∧ m.prompt = some (.discard .quit false) := by
  let made := Model.perform w.reading w.m.menuClosed .quit
  have step : w.step .close = (w.edited made.emitted).settled := by
    simp only [Window.step, Window.respond, hp, Window.unasked, made]
  have hm : (w.edited made.emitted).m = made.taken := by
    rw [Window.edited_m]
    exact Editor.emitted_all _ _ ((perform_closed_valid w.reading w.m .quit).base.trans w.takenUp)
  have hs := settled_docSame (w.edited made.emitted)
  dsimp only
  rw [step, hs.doc, hs.dirty, hs.quitAsked, hs.prompt, hm]
  unfold Model.dirty at hd
  simp only [made, Model.menuClosed, Model.perform, Model.dirty, hd, ite_true, Model.taken, hq, and_self]

/-! ### 4.2 Undo then Redo as keys restores the document (Candidate 1.3) -/

private theorem undo_key (w : Window) (hq : quiet w) :
    DocSame w.m.undone (w.step (ctrl 'z')).m := by
  obtain ⟨hmenu, hprompt⟩ := hq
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
  exact hds1

private theorem redo_key (w : Window) (hq : quiet w) :
    DocSame w.m.redone (w.step (ctrl 'z' true)).m := by
  obtain ⟨hmenu, hprompt⟩ := hq
  have hmk2 : Model.menuKey w.reading w.m 'z'.toNat.toUInt32 = none := by
    unfold Model.menuKey
    rw [hmenu]
    have : ('z'.toNat.toUInt32 == Model.keyF10) = false := by decide
    simp only [this, Bool.false_eq_true, ↓reduceIte]
  have hkey2 : Model.key w.reading w.m 'z'.toNat.toUInt32 3 = Model.perform w.reading w.m .redo := by
    unfold Model.key
    have hsh : Deui.App.Mods.has 3 Deui.App.Mods.shift = true := by decide
    have hcm : (Deui.App.Mods.has 3 Deui.App.Mods.control || Deui.App.Mods.has 3 Deui.App.Mods.super) = true := by decide
    have hkd : Menu.keyed? 'z'.toNat.toUInt32 true = some .redo := by decide
    simp only [hsh, hcm, ↓reduceIte, hkd]
  let m2 : Model := { Model.restStepped w.reading w.m.redone with reveal := true }
  have hbase2 : m2.base = w.m.toRead :=
    ((restStepped_silent w.reading w.m.redone).base.trans (Model.redone_base w.m)).trans w.takenUp
  have hw2 : w.step (ctrl 'z' true) = (w.edited m2.emitted).settled := by
    show w.step (.key 'z'.toNat.toUInt32 true 3) = _
    unfold Window.step Window.respond
    dsimp only
    rw [hprompt]
    dsimp only [Window.unasked]
    rw [hmk2, hkey2]
    rfl
  have hds2 : DocSame w.m.redone (w.step (ctrl 'z' true)).m := by
    rw [hw2]
    have hrs := restStepped_silent w.reading w.m.redone
    have h1 : DocSame w.m.redone m2 :=
      ⟨hrs.doc, hrs.folds, hrs.undo, hrs.redo, hrs.dirty, hrs.quitAsked, hrs.menu, hrs.prompt, hrs.typingRun⟩
    have hm2 : (w.edited m2.emitted).m = m2.taken := by
      rw [Window.edited_m]; exact Editor.emitted_all w.m m2 hbase2
    have h2 : DocSame m2 (w.edited m2.emitted).m := by
      rw [hm2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
    exact (h1.trans h2).trans (settled_docSame _)
  exact hds2

/-- Ctrl+Z visits the previous document and puts this one on redo. -/
theorem undo_history (w : Window) (hq : quiet w) (hne : w.m.undo ≠ []) :
    let next := (w.step (ctrl 'z')).m
    w.m.past = next.doc :: next.past ∧ next.future = w.m.doc :: w.m.future := by
  have h := undo_key w hq
  simpa only [Model.past, Model.future, h.doc, h.undo, h.redo] using
    And.intro (Model.past_undo w.m hne) (Model.future_undo w.m hne)

/-- Ctrl+Shift+Z visits the next document and puts this one on undo. -/
theorem redo_history (w : Window) (hq : quiet w) (hne : w.m.redo ≠ []) :
    let next := (w.step (ctrl 'z' true)).m
    w.m.future = next.doc :: next.future ∧ next.past = w.m.doc :: w.m.past := by
  have h := redo_key w hq
  simpa only [Model.past, Model.future, h.doc, h.undo, h.redo] using
    And.intro (Model.future_redo w.m hne) (Model.past_redo w.m hne)

/-- Undo, then redo, as keys, gives the document back. -/
theorem undo_redo (w : Window) (hq : quiet w) (hne : w.m.undo ≠ []) :
    ((w.step (ctrl 'z')).step (ctrl 'z' true)).m.sameDoc w.m := by
  obtain ⟨step, rest, hu⟩ := List.exists_cons_of_ne_nil hne
  have h := undo_key w hq
  have quiet' : quiet (w.step (ctrl 'z')) :=
    ⟨h.menu.trans ((Model.undone_menu w.m).trans hq.1),
     h.prompt.trans ((Model.undone_prompt w.m).trans hq.2)⟩
  have back := (redo_key _ quiet').sameDoc
  exact (back.trans (Model.redone_sameDoc h.sameDoc h.redo)).trans (Model.undone_redone w.m step rest hu)

/-! ### 4.3 Scroll stays within the page (Candidate 3.8) -/

theorem within_idem (w : Window) (page : Page) (s : Offset) :
    w.within page (w.within page s) = w.within page s := by
  unfold Window.within Window.withinHeight
  apply Offset.ext
  show max 0 (min (max 0 (min s.count _)) _) = max 0 (min s.count _)
  omega

theorem scrolled_scroll (w : Window) (to across : Offset) : (w.scrolled to across).scroll = to := by
  unfold Window.scrolled
  split
  · next h => exact h.1.symm
  · rfl

theorem scrolled_within_eq (w : Window) (to across : Offset) (p : Page) (s : Offset) :
    (w.scrolled to across).within p s = w.within p s := by
  unfold Window.scrolled
  split <;> rfl

theorem settled_scroll_within (w : Window) :
    w.settled.scroll = w.settled.within w.settled.page w.settled.scroll := by
  unfold Window.settled Window.scrolledTo
  have same (a : Window) (top : Bool) :
      (a.fitOther top).scroll = (a.fitOther top).within (a.fitOther top).page (a.fitOther top).scroll ↔
      a.scroll = a.within a.page a.scroll := Iff.rfl
  rw [same, Window.withinHeight_layout, scrolled_scroll, scrolled_within_eq, Window.scrolled_page]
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
  | leave | preedit _ _ _ => exact h
  | scroll x y dx dy =>
    unfold Window.step Window.respond
    dsimp only [Window.wheel]
    by_cases hpr : w.m.prompt.isSome = true
    · simp only [hpr, ↓reduceIte]
      cases w.wheelAnswer dy
      · exact h
      · exact settled_scroll_within _
    · simp only [Window.noWheelAnswer w dy hpr, ite_eq_right hpr]
      split
      · exact h
      split
      · exact h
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
    split
    · intro sel hs; cases hs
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
        split <;> exact restDrawn_selection_no_editing r m _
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
        by_cases hcond : (w.m.allowsLine s0.path && s0.editing.isNone && (s0.stage == .edge) && w.m.doc.writable w.m.library s0.path) = true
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
      have hv := key_valid w.reading (boxed_reading_silent w.pageFor w.look) w.m Model.keyEscape 0 hmenu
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
        | none => simp [hnl, hnu, hnd', hnr', hnr, hnt]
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
    have hv := key_valid w.reading (boxed_reading_silent w.pageFor w.look) w.m Model.keyEscape 0 hm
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
    | none => simp [hnl, hnu, hnd', hnr', hnr, hnt, hm]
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
  have hv := key_valid w.reading (boxed_reading_silent w.pageFor w.look) w.m Model.keyEscape 0 hm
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
    simp [hsel, hnl, hnu, hnd', hnr', hnr, hnt] at hs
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
  have hv := key_valid w.reading (boxed_reading_silent w.pageFor w.look) w.m Model.keyEscape 0 hm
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
  | none => simp [hnl, hnu, hnd', hnr', hnr, hnt, hsel]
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
          else pressed w.look w.m laid.page (App.pointAt x y - laid.origin) clicks mods w.linkSources) := rfl

/-- **A press on nothing selects nothing** (Candidate 3.6b): with no menu or
prompt open, pressing outside the overlay cards, in the active pane, and off
every occurrence clears the selection. -/
theorem press_nothing (w : Window) (x y : Float)
    (hq : quiet w)
    (hactive : w.inOtherPane (App.pointAt x y) = false)
    (hcard : w.laid.targetAt (App.pointAt x y) = none)
    (hoff : ((w.presented.pieceAt (App.pointAt x y - w.origin)).bind fun (at_, piece) =>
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
    have hnone : ((w.presented.pieceAt (App.pointAt x y - w.origin)).bind fun (at_, piece) =>
        (hitAt piece (App.pointAt x y - w.origin - at_)).map fun hit => (at_, piece, hit)) = none := by
      cases hpa : w.presented.pieceAt (App.pointAt x y - w.origin) with
      | none => rfl
      | some ap =>
        rw [hpa] at hoff
        simp only [Option.bind_some, occAt, Option.map_eq_none_iff] at hoff ⊢
        exact hoff
    unfold pressed
    have hcmd : (App.Mods.has 0 App.Mods.super || App.Mods.has 0 App.Mods.control) = false := by decide
    have hlp : w.laid.page = w.presented := rfl
    have hlo : w.laid.origin = w.origin := rfl
    simp only [hcmd, Bool.false_eq_true, ↓reduceIte, hlp, hlo, hnone]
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

/-- A rename changes only the UTF-8 payload of the name in the selected
definition. Every reference along a path from the root still reaches the
same cell, even when the path goes through the renamed definition. -/
theorem rename_preserves_references (m : Model) (c : CellId) (old name : String)
    (editable : Graph.editableName? m c = some old) (different : name ≠ old)
    (nonempty : name.trimAscii.isEmpty = false) :
    let after := (m.renameDefinition c name).doc
    (∃ v changed, m.doc.definition? c = some v ∧
      v.set [.key Kinds.name, .key Kinds.bytes] (.blob name.toUTF8.toList) = some changed ∧
      after = { m.doc with cells := m.doc.cells.insert c changed }) ∧
    ∀ path id, m.doc.at? path = some (.cell id) → after.at? path = some (.cell id) := by
  have found := editable
  simp only [Graph.editableName?, Bind.bind, Option.bind_eq_some_iff] at found
  obtain ⟨_, _, v, hv, label, hlabel, ht⟩ := found
  cases v with
  | blob _ | list _ | cell _ => cases hlabel
  | record fields =>
    cases label with
    | blob _ | list _ | cell _ => simp [Value.text?, Value.literal?, Value.kind?, Value.field?] at ht
    | record text =>
      have payload : ∃ bytes, text.get? Kinds.bytes = some (.blob bytes) := by
        unfold Value.text? Value.literal? at ht
        split at ht
        · simp only [Value.field?] at ht
          cases hb : text.get? Kinds.bytes with
          | none => simp [hb] at ht
          | some u => cases u <;> first | exact ⟨_, rfl⟩ | simp [hb] at ht
        · cases ht
      obtain ⟨bytes, hb⟩ := payload
      let changed := Value.record (fields.set Kinds.name trivial
        (.record (text.set Kinds.bytes trivial (.blob name.toUTF8.toList))))
      have hs : (Value.record fields).set [.key Kinds.name, .key Kinds.bytes]
          (.blob name.toUTF8.toList) = some changed := by
        simp [Value.set, Value.step?, hlabel, Value.setStep, changed]
      have rename : m.renamed? c name = some changed := by
        simp [Model.renamed?, editable, different, nonempty, hv, guard]
        exact hs
      have written := Model.write_doc m [.define c changed] false
      simp only [Model.Write.madeAll, Model.Write.made, Option.bind_some] at written
      have result : (m.renameDefinition c name).doc = { m.doc with cells := m.doc.cells.insert c changed } := by
        simp only [Model.renameDefinition, nonempty, Bool.false_eq_true, ↓reduceIte, rename, Option.bind_some]
        cases hw : m.write [.define c changed] false <;> rw [hw] at written
        · cases written
        · exact Option.some.inj written
      refine ⟨⟨_, _, hv, hs, result⟩, ?_⟩
      rw [result]
      apply document_sameCells_at? m.doc { m.doc with cells := m.doc.cells.insert c changed } (fun _ _ h => h)
      intro id steps ref h
      by_cases same : id = c
      · subst id
        simp only [hv, Option.bind_some] at h
        simp only [Document.definition?, Std.ExtTreeMap.get?_eq_getElem?,
          Std.ExtTreeMap.getElem?_insert, Std.ReflCmp.compare_self, ↓reduceIte, Option.bind_some]
        exact value_set_blob_preserves_cells _ _ [.key Kinds.name] text _ _ _
          (by simp [Value.at?, Value.step?, hlabel]) hb hs steps ref h
      · have ne : compare c id ≠ .eq := fun eq => same (Std.LawfulEqCmp.eq_of_compare eq).symm
        simpa [Document.definition?, Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert, ne] using h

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
      by_cases same : (Value.record fields).text? = some f.text
      · have noWrite : Model.writeLine m sel.path f.text = m := by
          simp [Model.writeLine, Model.lineWrites, hfind, same]
        unfold Model.at?
        rw [hretype, hretype_lib, noWrite]
        exact (congrArg (fun v => v.bind Value.text?) hfind).trans same
      have hwl_eq : Model.writeLine m sel.path f.text =
          (m.write [.set (sel.path ++ [.key Kinds.bytes]) (.blob f.text.toUTF8.toList)] (typing := true)).getD m := by
        unfold Model.writeLine
        simp [Model.lineWrites, hfind, htext, same]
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

/-- Single-line plain text edits the query, even when it was blank.
Choosing an offer is a separate action. -/
theorem paste_query (m : Model) (sel : Selection) (typed : Deui.Field) (choice : Nat)
    (text : String) (hs : m.selection = some sel) (he : sel.editing = some (.query typed choice))
    (single : ∀ c ∈ text.toList, c ≠ '\n' ∧ c ≠ '\r') :
    let next := Model.pasted m text none
    next.selection = some { sel with editing := some (.query (typed.put text)) } ∧
      next.doc = m.doc ∧ next.undo = m.undo ∧ next.redo = m.redo :=
  by
    have newline : '\n' ∉ text.toList := fun h => (single _ h).1 rfl
    have carriage : '\r' ∉ text.toList := fun h => (single _ h).2 rfl
    have first : String.ofList (text.toList.takeWhile fun c => c != '\n' && c != '\r') = text := by
      rw [list_takeWhile_eq_self, String.ofList_toList]
      intro c hc
      simp [(single c hc).1, (single c hc).2]
    have paste : Model.pasted m text none = Model.clipboardEdit m sel (typed.put text) true := by
      simp [Model.pasted, hs, he, Editing.picker, Model.typedIn, first, String.contains_char_eq,
        newline, carriage]
    dsimp only
    rw [paste]
    exact ⟨rfl, rfl, rfl, rfl⟩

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
      Model.clipboardEdit m sel ((m.typedIn sel (.line caret caret rested)).put s) false := by
    unfold Model.pasted
    simp [hs, he, hroot, hline, htw, Editing.picker]
  dsimp only
  rw [hp]
  exact Model.retype_typed { m with typingRun := false } sel _ false
    (Deui.Field.put_ok _ s (Model.typedIn_line_ok m sel caret caret rested))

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
  let brought : List Model.Write := clip.cells.foldr (init := m.labelWrites sel.path) fun c d (acc : List Model.Write) =>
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
        (fun kv acc => if m.doc.cells.contains kv.1 then acc else .define kv.1 kv.2 :: acc) (m.labelWrites sel.path) := by
      simp [brought, Std.ExtTreeMap.foldr_eq_foldr_toList]
    rw [heq] at hw
    refine hfold clip.cells.toList _ ?_ w hw
    intro write mem
    unfold Model.labelWrites at mem
    split at mem <;> try contradiction
    split at mem <;> try contradiction
    split at mem <;> try contradiction
    next absent =>
      simp only [List.mem_singleton] at mem
      exact ⟨_, _, mem, Std.ExtTreeMap.getElem?_eq_none (by
        simp [Std.ExtTreeMap.mem_iff_contains, absent])⟩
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

/-! ### 4.8 After a key or text event, the selection shows (Candidate 3.9) -/

def visibleWhenItFits (w : Window) (r : Option (Point × Extent)) : Prop :=
  ∀ at_ room, r = some (at_, room) →
  let top : Offset := (w.margin : Offset) + at_.y - room.ascent
  let bottom : Offset := (w.margin : Offset) + at_.y + room.descent
  let view : Offset := ((w.height - w.bar : Pixels) : Offset)
  (bottom - top).count + 2 * ((w.d.px 8 : Pixels) : Offset).count ≤ view.count →
    w.scroll.count ≤ top.count ∧ bottom.count ≤ w.scroll.count + view.count

/-- The selection, where it is drawn after pinning, lies between the
visible edges whenever there is room for it and a little space around it. -/
def shows (w : Window) : Prop := visibleWhenItFits w w.presented.selectedRoom

private theorem selection_motion (w : Window) :
    RoomMotion (w.scroll.count + (w.height - w.bar).count - w.margin.count)
      w.page.selectedRoom w.presented.selectedRoom := by
  unfold Window.presented Window.page
  rw [Kept.pieces_eq]
  apply Page.presented_room
  simp [Window.view, Window.viewAt, Window.origin, Pixels.count_sub]
  omega

private theorem shows_of_page (w : Window) (h : visibleWhenItFits w w.page.selectedRoom) :
    shows w := by
  unfold shows Window.presented at *
  have move := selection_motion w
  unfold Window.presented at move
  generalize w.page.selectedRoom = x at *
  generalize (w.page.presented w.view).selectedRoom = y at *
  cases move with
  | same => exact h
  | down a b r lower fits =>
    intro at_ room found
    cases found
    have bounds := h a r rfl
    simp at bounds fits ⊢
    omega

private theorem shows_of_none (w : Window) (h : w.page.selectedRoom = none) : shows w :=
  shows_of_page w (by intro a r found; rw [h] at found; cases found)

private theorem shows_across (w : Window) (across : Offset) (h : shows w) :
    shows (w.scrolled w.scroll across) := by
  unfold Window.scrolled
  split <;> exact h

/-- A window's selected room lies vertically within `[0, w.page.height]`. -/
theorem window_selectedRoom_bounds (w : Window) (at_ : Point) (room : Extent)
    (h : w.page.selectedRoom = some (at_, room)) :
    0 ≤ at_.y.count - room.ascent.count ∧
      at_.y.count + room.descent.count ≤ (w.page.height.count : Int) := by
  have hpeq : w.page = ⟨Boxed.pieces w.setting w.m.doc w.m.seen w.m.selection⟩ := by
    show (⟨w.layout.pieces⟩ : Page) = _
    rw [Kept.pieces_eq]
    rfl
  rw [hpeq] at h ⊢
  exact Page.pieces_selectedRoom_bounds w.setting w.m.doc w.m.seen w.m.selection at_ room h

private theorem scrolled_fields (w : Window) (to across : Offset) :
    (w.scrolled to across).scroll = to ∧ (w.scrolled to across).page = w.page ∧
      (w.scrolled to across).d = w.d ∧ (w.scrolled to across).height = w.height := by
  unfold Window.scrolled
  split
  · next h => exact ⟨h.1.symm, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-- Revealing a pinned selection that's already fully visible preserves
the vertical scroll, provided the scroll is still within the page. -/
theorem reveal_stays (w : Window) (at_ here : Point) (room : Extent)
    (selected : w.page.selectedRoom = some (at_, room))
    (drawn : w.presented.selectedRoom = some (here, room)) (moved : at_.y ≠ here.y)
    (inside : w.scroll.count ≤ ((w.margin : Offset) + here.y - room.ascent).count ∧
      ((w.margin : Offset) + here.y + room.descent).count ≤ w.scroll.count + (w.height - w.bar).count)
    (within : w.scroll = w.within w.page w.scroll) : w.revealing.scroll = w.scroll := by
  simp only [Window.revealing, selected]
  rw [(scrolled_fields _ _ _).1]
  have pin : w.pinnedVisible at_ = true := by
    simpa [Window.pinnedVisible, Window.withinHeight_layout, ← within, drawn, moved] using inside
  rw [Window.withinHeight_layout]
  unfold Window.revealTarget
  dsimp only
  by_cases same : w.revealDown at_ room = w.scroll <;> simp [same, pin, ← within]

/-- `Window.revealing` always shows the selection when it fits the viewport. -/
theorem revealing_shows (w : Window) : shows w.revealing := by
  unfold Window.revealing
  dsimp only
  cases hwr : w.page.selectedRoom with
  | none => exact shows_of_none _ hwr
  | some pr =>
    dsimp only
    unfold Window.revealTarget
    dsimp only
    split
    · next hit =>
      have pin := (Bool.and_eq_true_iff.mp hit).2
      simp only [Window.pinnedVisible, Bool.and_eq_true, beq_iff_eq] at pin
      rw [pin.1]
      apply shows_across
      intro at_ room hsr
      dsimp only
      intro _
      simp only [hsr, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at pin
      exact ⟨pin.2.1.2, pin.2.2⟩
    apply shows_of_page
    intro at_ room hsr
    dsimp only
    intro hfits
    let spare : Offset := w.d.px 8
    let baseline : Offset := (w.margin : Offset) + pr.1.y
    let shown := w.revealDown pr.1 pr.2
    obtain ⟨hscroll, hpage, hd, hh⟩ := scrolled_fields w (w.withinHeight w.layout.height shown) (w.revealAcross pr.1 pr.2)
    rw [hpage, hwr] at hsr
    injection hsr with hpr
    have hat : pr.1 = at_ := congrArg Prod.fst hpr
    have hrm : pr.2 = room := congrArg Prod.snd hpr
    subst hat hrm
    have hbounds := window_selectedRoom_bounds w pr.1 pr.2 hwr
    have hhl : w.layout.height = w.page.height := Kept.height_eq_page w.layout
    have hmargin : (w.scrolled (w.withinHeight w.layout.height shown) (w.revealAcross pr.1 pr.2)).margin = w.margin := by
      unfold Window.margin; rw [hd]
    have hbar : (w.scrolled (w.withinHeight w.layout.height shown) (w.revealAcross pr.1 pr.2)).bar = w.bar := by
      unfold Window.bar; rw [hd]
    rw [hmargin, hbar, hh] at hfits ⊢
    rw [hd] at hfits
    rw [hscroll]
    let top : Offset := (w.margin : Offset) + pr.1.y - pr.2.ascent
    let bottom : Offset := (w.margin : Offset) + pr.1.y + pr.2.descent
    let view : Pixels := w.height - w.bar
    have hfit_spare : (baseline + pr.2.descent + spare).count - (baseline - pr.2.ascent - spare).count ≤ view.count := by
      change ((baseline.count + (pr.2.descent.count : Int) + spare.count) -
        (baseline.count - (pr.2.ascent.count : Int) - spare.count)) ≤ (view.count : Int)
      have hf : (bottom.count - top.count) + 2 * spare.count ≤ (view.count : Int) := hfits
      have htop_c : top.count = baseline.count - (pr.2.ascent.count : Int) := rfl
      have hbot_c : bottom.count = baseline.count + (pr.2.descent.count : Int) := rfl
      omega
    have hrev := Deui.Boxes.revealed_shows w.scroll view (baseline - pr.2.ascent - spare)
      (baseline + pr.2.descent + spare) hfit_spare
    have hshown : shown = revealed w.scroll view (baseline - pr.2.ascent - spare)
        (baseline + pr.2.descent + spare) := ite_eq_left hfit_spare
    rw [← hshown] at hrev
    have hrev1 : shown.count ≤ (baseline - pr.2.ascent - spare).count := hrev.1
    have hrev2 : (baseline + pr.2.descent + spare).count ≤ shown.count + (view.count : Int) := hrev.2
    have htop_nonneg : 0 ≤ top.count := by
      change 0 ≤ ((w.margin.count : Int) + pr.1.y.count) - (pr.2.ascent.count : Int)
      omega
    have hbot_le : bottom.count ≤ (w.layout.height + w.margin + w.margin).count := by
      rw [hhl]
      change ((w.margin.count : Int) + pr.1.y.count) + (pr.2.descent.count : Int) ≤
        ((w.page.height.count + w.margin.count + w.margin.count : Nat) : Int)
      omega
    have hspare_nonneg : 0 ≤ spare.count := by
      change 0 ≤ ((w.d.px 8).count : Int); omega
    show (w.withinHeight w.layout.height shown).count ≤ top.count ∧
      bottom.count ≤ (w.withinHeight w.layout.height shown).count + (view.count : Int)
    unfold Window.withinHeight
    change max 0 (min shown.count (((w.layout.height + w.margin + w.margin).count : Int) - (view.count : Int))) ≤ top.count ∧
      bottom.count ≤ max 0 (min shown.count (((w.layout.height + w.margin + w.margin).count : Int) - (view.count : Int))) + (view.count : Int)
    have htop_c : (baseline - pr.2.ascent - spare).count = top.count - spare.count := rfl
    have hbot_c : (baseline + pr.2.descent + spare).count = bottom.count + spare.count := rfl
    omega

/-- `scrolledTo top true` always shows the selection when it fits. -/
theorem scrolledTo_reveal_shows (w : Window) (top : Bool) : shows (w.scrolledTo top true) := by
  let w1 := if top then w.scrolled 0 0 else w
  let w2 := w1.revealing
  have hshow2 : shows w2 := revealing_shows w1
  show shows (w2.scrolled (w2.withinHeight w2.layout.height w2.scroll) (w2.withinWidth w2.across))
  cases hwr : w1.page.selectedRoom
  · apply shows_of_none
    rw [Window.scrolled_page, Window.revealing_page, hwr]
  rename_i pair
  obtain ⟨at_, room⟩ := pair
  have hwithin : w2.withinHeight w2.layout.height w2.scroll = w2.scroll := by
    let target := w1.withinHeight w1.layout.height (w1.revealTarget at_ room)
    have hw2_eq : w2 = w1.scrolled target (w1.revealAcross at_ room) := by
      show w1.revealing = w1.scrolled target (w1.revealAcross at_ room)
      unfold Window.revealing
      dsimp only
      rw [hwr]
    obtain ⟨hs2, _, hd2, hh2⟩ := scrolled_fields w1 target (w1.revealAcross at_ room)
    rw [Window.withinHeight_layout]
    have hsame : w2.within w2.page = w1.within w1.page := by
      funext s
      rw [Window.revealing_page]
      unfold Window.within Window.withinHeight Window.margin Window.bar
      have hd' : w2.d = w1.d := by rw [hw2_eq]; exact hd2
      have hh' : w2.height = w1.height := by rw [hw2_eq]; exact hh2
      rw [hd', hh']
    have hs2' : w2.scroll = target := by rw [hw2_eq]; exact hs2
    rw [hsame, hs2']
    change w1.within w1.page (w1.withinHeight w1.layout.height _) = w1.withinHeight w1.layout.height _
    rw [Window.withinHeight_layout]
    exact within_idem w1 w1.page _
  rw [hwithin]
  exact shows_across _ _ hshow2

/-- When nothing is selected, `selectedRoom` is `none`. -/
private theorem selectedRoom_none_of_selection_none (w : Window) (h : w.m.selection = none) :
    w.page.selectedRoom = none := by
  have hpeq : w.page = ⟨Boxed.pieces w.setting w.m.doc w.m.seen w.m.selection⟩ := by
    show (⟨w.layout.pieces⟩ : Page) = _
    rw [Kept.pieces_eq]
    rfl
  rw [hpeq, h]
  have go : ∀ (cur : Offset) (es : List Display.Entry),
      Page.selectedRoomFrom cur
        (es.map fun e => Piece.of (Fitted.of w.setting (partForms w.m.seen w.m.doc.cells e))
          ((none : Option Selection).filter (Derived.within e))) = none := by
    intro cur es
    induction es generalizing cur with
    | nil => rfl
    | cons e rest ih =>
      simp only [List.map_cons, Page.selectedRoomFrom, Option.filter_none, Piece.of, Option.bind_none]
      exact ih _
  exact go 0 w.m.viewEntries

private theorem caretIn_reveal (m : Model) : (Model.caretIn m).reveal = m.reveal := by
  unfold Model.caretIn
  cases m.selection with
  | none => rfl
  | some sel =>
    dsimp only
    split <;> rfl

/-- Any window with `w.m.reveal = true` shows its selection after settling. -/
theorem settled_shows (w : Window) (hr : w.m.reveal = true) : shows w.settled := by
  unfold Window.settled
  dsimp only
  cases hgr : w.grounding.2 with
  | true =>
    exact scrolledTo_reveal_shows _ _
  | false =>
    have hsel_none : w.grounding.1.selection = none := by
      unfold Window.grounding at hgr ⊢
      dsimp only at hgr ⊢
      cases hs : (Model.caretIn w.m).selection with
      | none => exact hs
      | some sel =>
        simp only [hs] at hgr ⊢
        by_cases hd : w.reading.drawn (Model.caretIn w.m) = true
        · simp only [hd, ↓reduceIte] at hgr
          rw [caretIn_reveal, hr] at hgr
          cases hgr
        · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hgr
          cases hgr
    have hm_none : ((w.edited ({ w.grounding.1 with reveal := false, toTop := false } : Model).emitted).scrolledTo
        w.grounding.1.toTop false).m.selection = none := by
      rw [Window.scrolledTo_m, Window.edited_m,
        Editor.emitted_all w.m { w.grounding.1 with reveal := false, toTop := false } (Window.grounding_base w)]
      exact hsel_none
    exact shows_of_none _ (selectedRoom_none_of_selection_none _ hm_none)

private theorem grounding_menu (w : Window) : w.grounding.1.menu = w.m.menu := by
  have hc : (Model.caretIn w.m).menu = w.m.menu := by
    unfold Model.caretIn
    cases w.m.selection with
    | none => rfl
    | some _ => dsimp only; split <;> rfl
  have hr : ∀ (m : Model) (path : Path), (Model.restDrawn w.reading m path).menu = m.menu := by
    intro m path
    induction h : path.length using Nat.strongRecOn generalizing path with
    | _ n ih =>
      unfold Model.restDrawn
      dsimp only
      split
      · rfl
      split
      · rfl
      · next more =>
        cases path with
        | nil => simp at more
        | cons _ _ => exact ih _ (by subst h; simp) _ rfl
  unfold Window.grounding
  dsimp only
  split
  · split
    · exact hc
    · dsimp only
      split
      · exact (hr _ _).trans hc
      · exact hc
  · exact hc

/-- **After a key, the selection shows** (Candidate 3.9): with no menu or
prompt open before or after the key, the selection is visible inside the
viewport whenever it fits. -/
theorem key_shows (w : Window) (code mods : UInt32)
    (hq : quiet w) (hq' : quiet (w.step (.key code true mods))) :
    shows (w.step (.key code true mods)) := by
  obtain ⟨hm, hp⟩ := hq
  have hnotF10 : (code == Model.keyF10) = false := by
    cases hf : (code == Model.keyF10) with
    | false => rfl
    | true =>
      have hmk : Model.menuKey w.reading w.m code =
          some (Model.menuOpened w.m 0 (Menu.step (Model.menuEnabled w.m 0) none true)) := by
        unfold Model.menuKey
        rw [hm]
        simp [hf]
      have hstep : w.step (.key code true mods) =
          (w.edited (Model.menuOpened w.m 0 (Menu.step (Model.menuEnabled w.m 0) none true)).emitted).settled := by
        unfold Window.step Window.respond
        dsimp only
        rw [hp]
        dsimp only [Window.unasked]
        rw [hmk]
      have hmenu' : (w.step (.key code true mods)).m.menu =
          some (0, Menu.step (Model.menuEnabled w.m 0) none true) := by
        rw [hstep, settled_m]
        have he : (w.edited (Model.menuOpened w.m 0 (Menu.step (Model.menuEnabled w.m 0) none true)).emitted).m =
            (Model.menuOpened w.m 0 (Menu.step (Model.menuEnabled w.m 0) none true)).taken := by
          rw [Window.edited_m]
          exact Editor.emitted_all w.m _ w.takenUp
        show (w.edited _).grounding.1.menu = _
        rw [grounding_menu, he]
        rfl
      have hq1 := hq'.1
      rw [hmenu'] at hq1
      cases hq1
  have hmk : Model.menuKey w.reading w.m code = none := by
    unfold Model.menuKey
    rw [hm]
    simp [hnotF10]
  have hstep : w.step (.key code true mods) =
      (w.edited ({ Model.key w.reading w.m code mods with reveal := true } : Model).emitted).settled := by
    unfold Window.step Window.respond
    dsimp only
    rw [hp]
    dsimp only [Window.unasked]
    rw [hmk]
  rw [hstep]
  apply settled_shows
  rw [Window.edited_m]
  have hbase : ({ Model.key w.reading w.m code mods with reveal := true } : Model).base = w.m.toRead :=
    (key_valid w.reading (boxed_reading_silent w.pageFor w.look) w.m code mods hm).base.trans w.takenUp
  rw [Editor.emitted_all w.m _ hbase]
  rfl

/-- **After text input, the selection shows**: with no menu or prompt open,
typing text keeps the selection visible inside the viewport whenever it fits. -/
theorem text_shows (w : Window) (t : String) (hq : quiet w) :
    shows (w.step (.text t)) := by
  obtain ⟨hm, hp⟩ := hq
  let folded := t.foldl (fun m c => Model.placed w.reading m (m.typed c)) w.m
  have hstep : w.step (.text t) = (w.edited ({ folded with reveal := true } : Model).emitted).settled := by
    unfold Window.step Window.respond
    dsimp only
    rw [hp]
    dsimp only [Window.unasked]
    rw [hm]
  rw [hstep]
  apply settled_shows
  rw [Window.edited_m]
  have hfold_base : ∀ (cs : List Char) (m : Model),
      (cs.foldl (fun m c => Model.placed w.reading m (m.typed c)) m).base = m.base := by
    intro cs
    induction cs with
    | nil => intro m; rfl
    | cons c rest ih =>
      intro m
      simp only [List.foldl_cons]
      rw [ih]
      exact (placed_valid w.reading (typed_valid m c)).base
  have hbase : ({ folded with reveal := true } : Model).base = w.m.toRead := by
    change folded.base = w.m.toRead
    have hf : folded = t.toList.foldl (fun m c => Model.placed w.reading m (m.typed c)) w.m := by
      simp [folded]
    rw [hf, hfold_base]
    exact w.takenUp
  rw [Editor.emitted_all w.m _ hbase]
  rfl

/-! ### 4.9 A press selects what's under it (Candidate 3.6) -/

private theorem selectionOf_path (o : Occ) (sel : Selection) (h : Model.selectionOf o = some sel) :
    sel.path = o.path := by
  unfold Model.selectionOf at h
  cases hk : o.kind <;> rw [hk] at h <;> cases h <;> rfl

private theorem withCaret_path (m : Model) (sel : Selection) (start : Bool) :
    (m.withCaret sel start).path = sel.path := by
  unfold Model.withCaret
  split
  · split <;> rfl
  · rfl

private theorem withCaret_idem (m : Model) (sel : Selection) (start : Bool) :
    ((m.withCaret (m.withCaret sel start) false).editing.isSome && (m.withCaret sel start).editing.isNone) = false := by
  unfold Model.withCaret
  by_cases h1 : (m.allowsLine sel.path && sel.editing.isNone && sel.stage == .edge && m.doc.writable m.library sel.path) = true
  · simp only [h1, ↓reduceIte]
    cases hline : (m.at? sel.path).bind Model.lineOf with
    | some text => simp
    | none =>
      simp only [h1, ↓reduceIte, hline]
      cases he : sel.editing <;> simp
  · have h1f : (m.allowsLine sel.path && sel.editing.isNone && sel.stage == .edge && m.doc.writable m.library sel.path) = false :=
      Bool.eq_false_iff.mpr h1
    simp only [h1f, Bool.false_eq_true, ↓reduceIte]
    cases he : sel.editing <;> simp

private theorem pressed_selection_and_caretIn (l : Look) (m : Model) (page : Page) (p : Point)
    (at_ : Point) (piece : Piece) (o : Occ) (sel : Selection)
    (hpiece : page.pieceAt p = some (at_, piece))
    (hocc : occAt piece (p - at_) = some o)
    (hne : o.kind ≠ .entryPoint)
    (hsel : Model.selectionOf o = some sel) :
    let made := pressed l m page p 1 0
    made.selection.map (·.path) = some sel.path ∧
      (∀ m' : Model, m'.toRead = made.toRead → Model.caretIn m' = m') ∧
      made.base = m.base ∧
      made.split = m.split := by
  have hcmd : (App.Mods.has 0 App.Mods.super || App.Mods.has 0 App.Mods.control) = false := by decide
  obtain ⟨hit, found, rfl⟩ := Option.map_eq_some_iff.mp hocc
  let o := hit.target
  have hbind : ((page.pieceAt p).bind fun (at_, piece) => (hitAt piece (p - at_)).map fun hit => (at_, piece, hit)) =
      some (at_, piece, hit) := by
    rw [hpiece]; simp [found]
  let along (path : Path) (text : String) : Option (Array Nat × Nat) :=
    (Page.textIn piece path).map fun (origin, _) => textAlong l text origin (p - at_)
  have hp_eq : pressed l m page p 1 0 =
      (if hit.disclosure then (m.toggleSection o.path).select o
       else if hit.source.kind == .label then m.select o else (Model.pressedText m along o 1 0).getD (m.select o)) := by
    unfold pressed
    rw [hbind]
    simp only [hcmd, Bool.false_eq_true, ↓reduceIte, along, o]
  change o.kind ≠ .entryPoint at hne
  change Model.selectionOf o = some sel at hsel
  have hms (m : Model) : m.select o = { m.change (.select (some (m.withCaret sel false))) with typingRun := false } := by
    unfold Model.select
    cases hk : o.kind with
    | entryPoint => exact absurd hk hne
    | _ => simp [hsel]
  have hselect_props (m : Model) : (m.select o).selection = some (m.withCaret sel false) ∧
      (∀ m' : Model, m'.toRead = (m.select o).toRead → Model.caretIn m' = m') ∧
      (m.select o).base = m.base ∧
      (m.select o).split = m.split := by
    rw [hms]
    refine ⟨rfl, ?_, rfl, rfl⟩
    intro m' htr
    unfold Model.caretIn
    have hsel' : m'.selection = some (m.withCaret sel false) := congrArg Read.selection htr
    have hdoc' : m'.doc = m.doc := by
      have h := congrArg Read.doc htr; exact h
    have hlib' : m'.library = m.library := by
      have h := congrArg Read.library htr; exact h
    rw [hsel']
    dsimp only
    have hwc_eq : (m'.withCaret (m.withCaret sel false)).editing =
        (m.withCaret (m.withCaret sel false)).editing := by
      have hpre' : m'.preset = m.preset := (congrArg Read.preset htr).trans rfl
      generalize m.withCaret sel false = current
      unfold Model.withCaret Model.allowsLine Model.at?
      rw [hdoc', hlib', hpre']
      split <;> rfl
    rw [hwc_eq, withCaret_idem m sel false]
    rfl
  rw [hp_eq]
  split
  · have props := hselect_props (m.toggleSection o.path)
    refine ⟨?_, props.2.1, props.2.2.1, props.2.2.2⟩
    rw [props.1]
    simp [withCaret_path]
  have hselect_props := hselect_props m
  split
  · refine ⟨?_, hselect_props.2.1, hselect_props.2.2.1, hselect_props.2.2.2⟩
    rw [hselect_props.1]
    simp [withCaret_path]
  cases hpt : Model.pressedText m along o 1 0 with
  | none =>
    simp only [Option.getD_none]
    refine ⟨?_, hselect_props.2.1, hselect_props.2.2.1, hselect_props.2.2.2⟩
    rw [hselect_props.1]
    simp [withCaret_path]
  | some m1 =>
    simp only [Option.getD_some]
    unfold Model.pressedText at hpt
    dsimp only at hpt
    cases hty : (m.selection.bind fun s => s.editing.bind fun e => if s.path == o.path then some (s, e) else none) with
    | some se =>
      rw [hty] at hpt
      simp only [Option.map_eq_some_iff] at hpt
      obtain ⟨⟨carets, x⟩, _, rfl⟩ := hpt
      have hpath : se.1.path = o.path := by
        cases hms0 : m.selection with
        | none => rw [hms0] at hty; cases hty
        | some s0 =>
          rw [hms0] at hty; simp only [Option.bind_some] at hty
          cases he0 : s0.editing with
          | none => rw [he0] at hty; cases hty
          | some e0 =>
            rw [he0] at hty; simp only [Option.bind_some] at hty
            split at hty
            · next heq => injection hty with hse; subst hse; exact eq_of_beq heq
            · cases hty
      refine ⟨?_, ?_, rfl, rfl⟩
      · have hsel_eq : ({ m.selecting (some { se.1 with editing := some (se.2.moved
            (Model.fieldPressed (m.typedIn se.1 se.2) carets x 1 0).1.caret
            (Model.fieldPressed (m.typedIn se.1 se.2) carets x 1 0).1.anchor) }) with
            drag := some (Model.fieldPressed (m.typedIn se.1 se.2) carets x 1 0).2, typingRun := false } : Model).selection =
          some { se.1 with editing := some (se.2.moved
            (Model.fieldPressed (m.typedIn se.1 se.2) carets x 1 0).1.caret
            (Model.fieldPressed (m.typedIn se.1 se.2) carets x 1 0).1.anchor) } := rfl
        rw [hsel_eq]
        simp [hpath, selectionOf_path o sel hsel]
      · intro m' htr
        have hs' : m'.selection = some { se.1 with editing := some (se.2.moved
            (Model.fieldPressed (m.typedIn se.1 se.2) carets x 1 0).1.caret
            (Model.fieldPressed (m.typedIn se.1 se.2) carets x 1 0).1.anchor) } :=
          congrArg Read.selection htr
        unfold Model.caretIn
        rw [hs']
        simp
    | none =>
      rw [hty] at hpt
      by_cases hcond : o.kind == .value && m.allowsLine o.path && m.doc.writable m.library o.path
      · simp only [hcond, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hpt
        obtain ⟨text, _, sel0, hsel0, rfl⟩ := hpt
        rw [hselect_props.1, Option.some.injEq] at hsel0
        subst hsel0
        refine ⟨?_, ?_, hselect_props.2.2.1, hselect_props.2.2.2⟩
        · let res := match along o.path text with
            | some (carets, x) => Model.fieldPressed ((Deui.Field.of text).to 0) carets x 1 0
            | none => (Deui.Field.of text, (text.length, 1))
          show Option.map (·.path) (some { m.withCaret sel false with editing := some (.line res.1.caret res.1.anchor) }) = some sel.path
          simp [withCaret_path]
        · intro m' htr
          have hs' : m'.selection = some { m.withCaret sel false with editing := some (.line
              (match along o.path text with
                | some (carets, x) => Model.fieldPressed ((Deui.Field.of text).to 0) carets x 1 0
                | none => (Deui.Field.of text, (text.length, 1))).1.caret
              (match along o.path text with
                | some (carets, x) => Model.fieldPressed ((Deui.Field.of text).to 0) carets x 1 0
                | none => (Deui.Field.of text, (text.length, 1))).1.anchor) } :=
            congrArg Read.selection htr
          unfold Model.caretIn
          rw [hs']
          simp
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hpt
        cases hpt

/-- **A press selects what's under it** (Candidate 3.6): with no menu or
prompt open, pressing on a non-entryPoint occurrence in the active pane
outside overlays selects its path whenever that selection is drawn. -/
theorem press_selects (w : Window) (x y : Float) (at_ : Point) (piece : Piece) (o : Occ) (sel : Selection)
    (hq : quiet w)
    (hactive : w.inOtherPane (App.pointAt x y) = false)
    (hcard : w.laid.targetAt (App.pointAt x y) = none)
    (hpiece : w.presented.pieceAt (App.pointAt x y - w.origin) = some (at_, piece))
    (hocc : occAt piece (App.pointAt x y - w.origin - at_) = some o)
    (hne : o.kind ≠ .entryPoint)
    (hsel : Model.selectionOf o = some sel)
    (hdrawn : w.reading.drawn (pressed w.look w.m w.presented (App.pointAt x y - w.origin) 1 0) = true) :
    (w.step (.press x y 0 true 1 0)).m.selection.map (·.path) = some sel.path := by
  obtain ⟨hm, hp⟩ := hq
  let made := pressed w.look w.m w.presented (App.pointAt x y - w.origin) 1 0
  obtain ⟨hpath, hcaret, hbase_m, hsplit_m⟩ :=
    pressed_selection_and_caretIn w.look w.m w.presented (App.pointAt x y - w.origin) at_ piece o sel hpiece hocc hne hsel
  have hbase : made.base = w.m.toRead := hbase_m.trans w.takenUp
  have hstep : w.step (.press x y 0 true 1 0) = (w.edited made.emitted).settled := by
    unfold Window.step
    rw [respond_press_left]
    dsimp only
    rw [hp, hactive]
    simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [unasked_press_left]
    dsimp only
    rw [hcard]
    dsimp only
    rw [hm]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hstep, settled_m]
  let w1 := w.edited made.emitted
  have hw1_m : w1.m = made.taken := by
    rw [Window.edited_m]
    exact Editor.emitted_all w.m made hbase
  have hw1_tr : w1.m.toRead = made.toRead := by rw [hw1_m]; rfl
  have hci : Model.caretIn w1.m = w1.m := hcaret w1.m hw1_tr
  have hw1_setting : w1.setting = w.setting := by
    have hs1 : w1.m.split = w.m.split := by rw [hw1_m]; exact hsplit_m
    show Boxed.paneSetting w1.d w1.width w1.m.split.isSome = Boxed.paneSetting w.d w.width w.m.split.isSome
    rw [Window.edited_d, Window.edited_width, hs1]
  have hdrawn1 : w1.reading.drawn w1.m = true := by
    show (w1.pageFor w1.m).drawn = true
    rw [Window.pageFor_eq w1 w1.m w1.takenUp, hw1_setting]
    have hpage_eq : w.pageFor made = ⟨Boxed.pieces w.setting made.doc made.seen made.selection⟩ :=
      Window.pageFor_eq w made hbase
    have htr_doc : w1.m.doc = made.doc := congrArg Read.doc hw1_tr
    have htr_sel : w1.m.selection = made.selection := congrArg Read.selection hw1_tr
    have htr_seen : w1.m.seen = made.seen := by
      rw [hw1_m]; rfl
    rw [htr_doc, htr_sel, htr_seen, ← hpage_eq]
    exact hdrawn
  have hgr : w1.grounding.1 = w1.m := by
    unfold Window.grounding
    dsimp only
    rw [hci]
    cases hs1 : w1.m.selection with
    | none => rfl
    | some _ => simp [hdrawn1]
  show w1.grounding.1.selection.map (·.path) = some sel.path
  rw [hgr, congrArg Read.selection hw1_tr]
  exact hpath

/-- A plain press at the resting pointer selects the path previewed
by the hover, provided the new selection is drawn. -/
theorem hover_selects (w : Window) (x y : Float) (o : Occ) (origin : Point) (room : Extent)
    (sel : Selection) (selectable : Model.selectionOf o = some sel)
    (pointer : w.pointer = some (App.pointAt x y))
    (hover : w.hovered w.laid = some (.occurrence o origin room))
    (drawn : w.reading.drawn (pressed w.look w.m w.presented (App.pointAt x y - w.origin) 1 0) = true) :
    (w.step (.press x y 0 true 1 0)).m.selection.map (·.path) = some o.path := by
  unfold Window.hovered at hover
  simp only [pointer, Option.bind_some, Option.bind_eq_bind, Option.pure_def] at hover
  split at hover
  · contradiction
  next ready =>
    simp at ready
    split at hover
    · contradiction
    next clear =>
      simp at clear
      simp only [Option.bind_eq_some_iff] at hover
      obtain ⟨⟨at_, piece⟩, hp, hover⟩ := hover
      dsimp only at hover
      split at hover
      · simp [Option.bind_eq_some_iff] at hover
      next outside =>
        simp only [Option.bind_eq_some_iff] at hover
        obtain ⟨hit, hitAtPoint, preview⟩ := hover
        split at preview
        · contradiction
        next =>
          cases preview
          have notEntry : hit.target.kind ≠ .entryPoint := by
            intro h
            simp [Model.selectionOf, h] at selectable
          have target : occAt piece (App.pointAt x y - w.origin - at_) = some hit.target := by
            change hitAt piece (App.pointAt x y - w.origin - at_) = some hit at hitAtPoint
            simp [occAt, hitAtPoint]
          rw [← selectionOf_path _ _ selectable]
          exact press_selects w x y at_ piece hit.target sel ready.1.1 clear.2 clear.1 hp target
            notEntry selectable drawn

/-- Inside any number of enclosing values, a gap with no pointer target
has no occurrence. This includes space outside the text of a token and
inside an empty border. Explicit insertion strips are targets. -/
theorem whitespace (piece : Piece) (p : Point) (sound : piece.fitted.placed.sound = true)
    (gap : ∀ area origin room, (Mark.target area, origin, room) ∈ piece.fitted.placed.rooms →
      room.holds (p - origin) = true → accepts area room (p - origin) = false) :
    occAt piece p = none := by
  have empty : ∀ rooms : List (Mark × Point × Extent),
      (∀ area origin room, (Mark.target area, origin, room) ∈ rooms →
        accepts area room (p - origin) = false) → pointerTarget piece p rooms = none := by
    intro rooms
    induction rooms with
    | nil => intro _; rfl
    | cons head rest ih =>
      obtain ⟨mark, origin, room⟩ := head
      intro h
      have tail := ih (fun a o r mem => h a o r (List.mem_cons_of_mem _ mem))
      cases mark with
      | target area => simp [pointerTarget, h area origin room (by simp)]
      | _ => exact tail
  unfold occAt hitAt
  rw [Placed.roomsAt_rooms _ _ sound, empty]
  · rfl
  · intro area origin room mem
    obtain ⟨inRooms, holds⟩ := List.mem_filter.mp (List.mem_reverse.mp mem)
    exact gap area origin room inRooms holds

/-! ### 4.10 Library write protection (Candidate 1.5 core law) -/

/-- A writable path never resolves to a library cell's start location. -/
theorem writable_location_not_library (d : Document) (lib : Library) (path : Path) (l : Location) (c : CellId)
    (hwr : d.writable lib path = true)
    (hloc : d.location? path = some l)
    (hlib : lib.any (·.1 == c) = true) :
    l.start ≠ .cell c := by
  unfold Document.writable at hwr
  unfold Document.location? at hloc
  cases hsp : Document.split path with
  | mk mto steps =>
    simp only [hsp] at hwr hloc
    cases mto with
    | none =>
      injection hloc with hl
      rw [← hl]
      intro h; cases h
    | some toCell =>
      dsimp only at hwr hloc
      cases hat : d.at? toCell with
      | none => rw [hat] at hloc; cases hloc
      | some v =>
        rw [hat] at hloc
        cases v with
        | cell c' =>
          injection hloc with hl
          rw [← hl]
          have hfind : d.find? lib toCell = some (.cell c') := Document.find?_of_at? d lib toCell (.cell c') hat
          rw [hfind] at hwr
          intro heq
          injection heq with hc
          subst hc
          simp [hlib] at hwr
        | _ => cases hloc

/-- Writing at a writable path's location leaves every library cell's definition
in `d.cells` untouched. -/
theorem writable_written_library (d : Document) (lib : Library) (path : Path) (l : Location)
    (w : Option Value) (c : CellId)
    (hwr : d.writable lib path = true)
    (hloc : d.location? path = some l)
    (hlib : lib.any (·.1 == c) = true) :
    (d.written l w).cells[c]? = d.cells[c]? := by
  have hne := writable_location_not_library d lib path l c hwr hloc hlib
  unfold Document.written
  cases hs : l.start with
  | root => cases l.steps <;> rfl
  | cell c' =>
    have hne' : c ≠ c' := fun h => hne (by rw [hs, h])
    cases l.steps with
    | nil => exact Model.defined_other d.cells c' w c hne'
    | cons _ _ => exact Model.definedWithin_other d.cells c' _ w c hne'

/-- `Document.set` at a writable path leaves every library cell in `d.cells` untouched. -/
theorem writable_set_library (d d' : Document) (lib : Library) (path : Path) (v : Value) (c : CellId)
    (hwr : d.writable lib path = true)
    (hset : d.set path v = some d')
    (hlib : lib.any (·.1 == c) = true) :
    d'.cells[c]? = d.cells[c]? := by
  unfold Document.set at hset
  cases hloc : d.location? path with
  | none => rw [hloc] at hset; cases hset
  | some l =>
    rw [hloc] at hset
    simp only [Option.bind_some] at hset
    have hne := writable_location_not_library d lib path l c hwr hloc hlib
    unfold Document.setAt at hset
    cases hst : l.steps with
    | nil =>
      rw [hst] at hset; simp only [Option.some.injEq] at hset; subst hset
      cases hs : l.start with
      | root => rfl
      | cell c' =>
        have hne' : c ≠ c' := fun h => hne (by rw [hs, h])
        exact Model.defined_other d.cells c' (some v) c hne'
    | cons s rest =>
      rw [hst] at hset
      dsimp only [Bind.bind, Option.bind, Pure.pure] at hset
      cases hsv : d.startValue? l.start with
      | none => rw [hsv] at hset; cases hset
      | some sv =>
        rw [hsv] at hset
        dsimp only at hset
        cases hin : sv.set (s :: rest) v with
        | none => rw [hin] at hset; cases hset
        | some inner =>
          rw [hin] at hset
          dsimp only at hset
          injection hset with hd'; subst hd'
          cases hs : l.start with
          | root => rfl
          | cell c' =>
            have hne' : c ≠ c' := fun h => hne (by rw [hs, h])
            exact Model.defined_other d.cells c' (some inner) c hne'

/-- `Document.delete` at a writable path leaves every library cell in `d.cells` untouched. -/
theorem writable_delete_library (d d' : Document) (lib : Library) (path : Path) (c : CellId)
    (hwr : d.writable lib path = true)
    (hdel : d.delete path = some d')
    (hlib : lib.any (·.1 == c) = true) :
    d'.cells[c]? = d.cells[c]? := by
  unfold Document.delete at hdel
  cases hloc : d.location? path with
  | none => rw [hloc] at hdel; cases hdel
  | some l =>
    rw [hloc] at hdel
    simp only [Option.bind_some] at hdel
    have hne := writable_location_not_library d lib path l c hwr hloc hlib
    unfold Document.deleteAt at hdel
    cases hst : l.steps with
    | nil =>
      rw [hst] at hdel; simp only [Option.some.injEq] at hdel; subst hdel
      cases hs : l.start with
      | root => rfl
      | cell c' =>
        have hne' : c ≠ c' := fun h => hne (by rw [hs, h])
        exact Model.defined_other d.cells c' none c hne'
    | cons s rest =>
      rw [hst] at hdel
      dsimp only [Bind.bind, Option.bind, Pure.pure] at hdel
      cases hsv : d.startValue? l.start with
      | none => rw [hsv] at hdel; cases hdel
      | some sv =>
        rw [hsv] at hdel
        dsimp only at hdel
        cases hin : sv.without (s :: rest) with
        | none => rw [hin] at hdel; cases hdel
        | some inner =>
          rw [hin] at hdel
          dsimp only at hdel
          injection hdel with hd'; subst hd'
          cases hs : l.start with
          | root => rfl
          | cell c' =>
            have hne' : c ≠ c' := fun h => hne (by rw [hs, h])
            exact Model.defined_other d.cells c' (some inner) c hne'

/-! ### 4.11 2D Number Scrubbing & Drawing Source-Link Laws -/

/-- A first `Model.scrubTo` right after `Model.scrubStart` pushes exactly one
undo step, whose undo restores the exact pre-scrub document, and arms
`typingRun = true` and `started = true` for subsequent drag moves. -/
theorem scrubStart_scrubTo_step (m m0 m1 : Model) (o : Occ) (x0 y0 x1 y1 : Int) (stepPx : Nat)
    (hstart : Model.scrubStart m o x0 y0 = some m0)
    (hstep : Model.scrubTo m0 x1 y1 stepPx = some m1) :
    m1.undo.length = m.undo.length + 1 ∧
      m1.undone.sameDoc m ∧
      m1.typingRun = true ∧
      ∃ sc, m1.scrub = some sc ∧ sc.started = true := by
  have hs0 := scrubStart_silent m m0 o x0 y0 hstart
  have htr0 : m0.typingRun = false := by
    unfold Model.scrubStart at hstart
    split at hstart
    · cases ha : m.at? o.path with
      | none => simp [ha] at hstart
      | some v =>
        simp only [ha] at hstart
        cases hf : v.f64? with
        | some f => simp only [hf, Option.some.injEq] at hstart; subst hstart; rfl
        | none =>
          simp only [hf] at hstart
          cases hu : v.u64? with
          | some n => simp only [hu, Option.some.injEq] at hstart; subst hstart; rfl
          | none => simp [hu] at hstart
    · cases hstart
  unfold Model.scrubTo at hstep
  cases hsc0 : m0.scrub with
  | none => rw [hsc0] at hstep; cases hstep
  | some sc =>
    rw [hsc0] at hstep
    simp only [Option.bind_some] at hstep
    split at hstep
    · cases hstep
    · have hjoin : (sc.started && m0.typingRun) = false := by rw [htr0]; simp
      rw [hjoin] at hstep
      cases hw : m0.write [.set (sc.path ++ [.key Kinds.bytes]) (.blob (Model.scrubBytes sc x1 y1 stepPx))] false with
      | none => rw [hw] at hstep; cases hstep
      | some made =>
        rw [hw] at hstep
        simp only [Option.some.injEq] at hstep; subst hstep
        simp only [Model.write, Option.map_eq_some_iff] at hw
        obtain ⟨places, _, rfl⟩ := hw
        let cs := places.map fun (l, v) => Change.write l v
        have hlen : (m0.enact cs false).undo.length = m0.undo.length + 1 :=
          Model.enact_undo_len_step m0 cs false (Or.inl rfl)
        have hund : ({ m0.enact cs false with typingRun := true, scrub := some { sc with started := true } } : Model).undone.sameDoc m0 :=
          Model.enact_undone_of_doc m0 _ cs false (Or.inl rfl) rfl rfl
        refine ⟨by rw [← hs0.undo]; exact hlen, ?_, rfl, { sc with started := true }, rfl, rfl⟩
        exact hund.trans ⟨congrArg Document.root hs0.doc, fun k => by rw [hs0.doc], hs0.folds⟩

/-- Any subsequent `Model.scrubTo` during an active scrub (`started = true` and
`typingRun = true`) joins the existing undo step without growing the undo stack
and keeps `undone.sameDoc` pointed at the original pre-scrub document. -/
theorem scrubTo_joins (m m' : Model) (sc : Scrub) (x y : Int) (stepPx : Nat)
    (hsc : m.scrub = some sc) (hst : sc.started = true) (htr : m.typingRun = true)
    (hne : m.undo ≠ [])
    (hstep : Model.scrubTo m x y stepPx = some m') :
    m'.undo.length = m.undo.length ∧
      m'.undone.sameDoc m.undone ∧
      m'.typingRun = true ∧
      ∃ sc', m'.scrub = some sc' ∧ sc'.started = true := by
  unfold Model.scrubTo at hstep
  rw [hsc] at hstep
  simp only [Option.bind_some] at hstep
  split at hstep
  · cases hstep
  · have hjoin : (sc.started && m.typingRun) = true := by rw [hst, htr]; rfl
    rw [hjoin] at hstep
    cases hw : m.write [.set (sc.path ++ [.key Kinds.bytes]) (.blob (Model.scrubBytes sc x y stepPx))] true with
    | none => rw [hw] at hstep; cases hstep
    | some made =>
      rw [hw] at hstep
      simp only [Option.some.injEq] at hstep; subst hstep
      simp only [Model.write, Option.map_eq_some_iff] at hw
      obtain ⟨places, _, rfl⟩ := hw
      let cs := places.map fun (l, v) => Change.write l v
      cases hu : m.undo with
      | nil => exact absurd hu hne
      | cons step rest =>
        have hlen := Model.enact_undo_len_joined m cs step rest htr hu
        have hj := Model.enact_joined m cs step rest htr hu
        have hsame : ({ m.enact cs true with typingRun := true, scrub := some { sc with started := true } } : Model).sameDoc (m.enact cs true) :=
          ⟨rfl, fun _ => rfl, rfl⟩
        have hund : ({ m.enact cs true with typingRun := true, scrub := some { sc with started := true } } : Model).undone.sameDoc m.undone :=
          (Model.undone_sameDoc hsame rfl).trans hj.1
        exact ⟨by simpa [hu] using hlen, hund, rfl, { sc with started := true }, rfl, rfl⟩

/-- **A full 2D scrub drag collapses into a single undo step**: starting a
scrub and advancing through any sequence of pointer positions produces exactly
one undo step whose undo restores the exact original document. -/
theorem scrub_drag_single_undo (m m0 m1 : Model) (o : Occ) (x0 y0 x1 y1 : Int) (stepPx : Nat)
    (more : List (Int × Int))
    (hstart : Model.scrubStart m o x0 y0 = some m0)
    (hfirst : Model.scrubTo m0 x1 y1 stepPx = some m1) :
    let final := more.foldl (fun cur pt => (Model.scrubTo cur pt.1 pt.2 stepPx).getD cur) m1
    final.undo.length = m.undo.length + 1 ∧ final.undone.sameDoc m := by
  obtain ⟨hlen1, hund1, htr1, sc1, hsc1, hst1⟩ := scrubStart_scrubTo_step m m0 m1 o x0 y0 x1 y1 stepPx hstart hfirst
  have go : ∀ (pts : List (Int × Int)) (cur : Model),
      cur.undo.length = m.undo.length + 1 →
      cur.undone.sameDoc m →
      cur.typingRun = true →
      (∃ sc, cur.scrub = some sc ∧ sc.started = true) →
      let out := pts.foldl (fun c pt => (Model.scrubTo c pt.1 pt.2 stepPx).getD c) cur
      out.undo.length = m.undo.length + 1 ∧ out.undone.sameDoc m := by
    intro pts
    induction pts with
    | nil => intro cur hl hu _ _; exact ⟨hl, hu⟩
    | cons pt rest ih =>
      intro cur hl hu htr ⟨sc, hsc, hst⟩
      simp only [List.foldl_cons]
      cases hnext : Model.scrubTo cur pt.1 pt.2 stepPx with
      | none => exact ih cur hl hu htr ⟨sc, hsc, hst⟩
      | some nxt =>
        have hne : cur.undo ≠ [] := by intro hn; rw [hn] at hl; simp at hl
        obtain ⟨hl', hu', htr', sc', hsc', hst'⟩ := scrubTo_joins cur nxt sc pt.1 pt.2 stepPx hsc hst htr hne hnext
        exact ih nxt (hl'.trans hl) (hu'.trans hu) htr' ⟨sc', hsc', hst'⟩
  exact go more m1 hlen1 hund1 htr1 ⟨sc1, hsc1, hst1⟩

/-- **Command-clicking a linked drawing graphic jumps to its source**: pressing
with Ctrl/Cmd on a linked shape whose source occurrence is on the page selects
that source occurrence, sets `reveal = true`, and leaves `doc` untouched. -/
theorem link_press_selects (l : Look) (m : Model) (page : Page) (p : Point) (clicks mods : UInt32)
    (sources : Unit → Page) (target : LinkTarget) (at_ : Point) (room : Extent) (linkedOcc : Occ)
    (hcmd : (App.Mods.has mods App.Mods.super || App.Mods.has mods App.Mods.control) = true)
    (hlink : linkUnder page p = some (target, at_, room))
    (hfind : findLinkOcc m.doc (sources ()) target = some linkedOcc) :
    let made := pressed l m page p clicks mods sources
    made = { m.select linkedOcc with reveal := true } ∧ made.doc = m.doc := by
  unfold pressed
  simp only [hcmd, ↓reduceIte, hlink, Option.bind_some, hfind]
  exact ⟨trivial, (select_silent m linkedOcc).doc⟩

end Progred.Laws


