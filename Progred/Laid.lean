import Progred.Page
import Progred.Editor
import Deui.Under

/-!
The page, kept: an incremental function of what it's laid out for and the
model, whose derivative lays out again what an edit changes and nothing
else, and is proved to give the page that laying everything out from
nothing gives (`paged_ok`, `paged_pieces`).

What's kept is in pieces the size of what can change alone. For each
value drawn, its form (`Boxed.forms`), its own boxes with a place where
each value in it goes, what it chose for the room it was asked to fit
and where it was put (`fit`, from `Deui/Nested.lean`): an edit works out
again the forms of the values it touches, and the boxes, choices and
places of those whose form came out different and of the values they're
in. A value in them that's asked what it was asked before answers with
what it kept. For each part of the document, what's read of its layout
for the selection (`laid`): a part is fitted again when its forms
change, or what the page is laid out for does, and read again when that
or what of the selection is its own changes; its edit says which
(`Piece.Edit`), for what's made of the page's parts (`Progred/Shown.lean`).
A part an edit doesn't touch is asked nothing but whether what it's
drawn with is as it was.

`Kept` is the page with what its layout keeps, of a type that says which
model and setting it's of: there's no making one that's of another.
-/

namespace Progred.Boxed

open Deui Deui.Boxes

/-! ## A part -/

/-- When only a descendant changes, replace the slots in the parent's
boxes. In particular, changing a program in one pane leaves the other
pane's drawing shapes and hit regions intact. -/
def resizeSlots (l : Look) : Tree.Refold (Sized.of (boxed l)) where
  update form previous before after :=
    if before.length == after.length then
      let slots := (slotsOf after).toArray
      let box := previous.box.fill (fun i => slots[i]?)
      ⟨box, box.natural, box.least, box.margin⟩
    else Sized.of (boxed l) form after
  ok form before after := by
    dsimp only
    split
    · next same =>
      have len := beq_iff_eq.mp same
      have refill : (boxed l form (slotsOf before)).fill (fun i => (slotsOf after).toArray[i]?) =
          boxed l form (slotsOf after) := by
        refine Form.box_fill l _ _ _ (fun i => ?_) form
        simp only [List.getElem?_toArray, slotsOf, List.getElem?_mapIdx]
        by_cases h : i < before.length
        · simp [List.getElem?_eq_getElem h, List.getElem?_eq_getElem (len ▸ h : i < after.length), Box.fill]
        · simp [List.getElem?_eq_none (Nat.le_of_not_gt h),
            List.getElem?_eq_none (len ▸ Nat.le_of_not_gt h : after.length ≤ i), Look.line, Box.fill]
      simp only [Sized.of, refill]
    · rfl

/-- A part's boxes fitted to a room and a ribbon, value by value, kept:
each value's own boxes, what it chose and where it was put
(`Deui/Nested.lean`). A form that comes out as it was changes nothing. -/
def fit (l : Look) : Cached (prod (latest (Pixels × Pixels)) (runs (Tree.edits Form))) (runs (latest (Fitted))) :=
  fitted (boxed l) Form.same give (resizeSlots l)

theorem fit_ok (l : Look) : (fit l).ok := fitted_ok _ _ _ Form.same_sound (resizeSlots l)

/-- What `fit` gives from nothing is the forms' boxes, whole, chosen and
placed. -/
theorem fit_of (l : Look) (room ribbon : Pixels) (t : Tree Form) :
    ((fit l).f ((room, ribbon), t)).1 = Laid.of give (boxed l) t room ribbon :=
  fitted_of (boxed_plain l) Form.same give room ribbon t (resizeSlots l)

/-- A part's forms, with what of the selection is the part's own. -/
abbrev Drawn : EditStructure := prod (latest (Option Selection)) (runs (Tree.edits Form))

/-- What `fit` keeps: the room and the ribbon, the forms, each value's
own boxes, what each chose and where each was put. -/
abbrev KeptFit : Type := (Pixels × Pixels) × Tree Form × Tree (Sized Mark) × Chose Mark Scope × Put Mark

/-- What `laid` keeps: the setting, the selection, the part fitted, and
what `fit` keeps. -/
abbrev KeptPart : Type := Setting × Option Selection × Fitted × KeptFit

/-- A part laid out from nothing. -/
def laidOf (s : Setting) (selection : Option Selection) (t : Tree Form) : Piece × KeptPart :=
  let made := (fit s.look).f ((s.room, s.ribbon), t)
  (Piece.of (made.1) selection, (s, selection, made.1, made.2))

/-- A part laid out is laid out by its setting's look. -/
theorem laidOf_look (l : Look) (s : Setting) (h : s.look = l) (selection : Option Selection) (t : Tree Form) :
    laidOf s selection t =
      (Piece.of ((fit l).f ((s.room, s.ribbon), t)).1 selection,
        (s, selection, ((fit l).f ((s.room, s.ribbon), t)).1, ((fit l).f ((s.room, s.ribbon), t)).2)) := by
  subst h
  rfl

/-- A part after `fit`'s derivative: fitted as it was where that gave
nothing, and read again if the selection changed; else as it gave,
read. -/
def laidNext (now : Setting) (selected selection : Option Selection) (fitted : Fitted)
    (made : List (Fitted) × KeptFit) : List Piece.Edit × KeptPart :=
  match made.1.getLast? with
  | none => (if selection = selected then [] else [.read selection], (now, selection, fitted, made.2))
  | some x => ([.laid (Piece.of (x) selection)], (now, selection, x, made.2))

/-- What `laidNext` gives takes the part as it was to the part fitted as
`fit`'s derivative says, read for the selection. -/
theorem laidNext_run (now : Setting) (selected selection : Option Selection) (before : Fitted)
    (made : List (Fitted) × KeptFit) :
    (run Piece.edits (laidNext now selected selection before made).1 (Piece.of before selected),
        (laidNext now selected selection before made).2) =
      (Piece.of (made.1.getLast?.getD before) selection,
        (now, selection, made.1.getLast?.getD before, made.2)) := by
  simp only [laidNext]
  cases made.1.getLast? with
  | none =>
    by_cases hs : selection = selected
    · rw [ite_eq_left hs, hs]
      rfl
    · rw [ite_eq_right hs]
      rfl
  | some x => rfl

/-- A part laid out, as an incremental function of what the page is laid
out for, what of the selection is the part's, and its forms. Its edit is
the part laid out again, or read again for the selection, or none. Each
value of the part is asked again
only if it changed or is asked for other room (`fit`); where no form
changed and the room is as it was, the part is read again for the
selection if that changed, and else nothing's done. At another density or when the page crosses the pane
breakpoint every box is made again. -/
def laid : Cached (prod (latest Setting) Drawn) (runs Piece.edits) where
  Cache := KeptPart
  f a := laidOf a.1 a.2.1 a.2.2
  df k d :=
    let was : Setting := k.1
    let now : Setting := d.1
    let selection : Option Selection := d.2.1
    if now.density = was.density ∧ now.sideBySide = was.sideBySide then
      laidNext now k.2.1 selection k.2.2.1 ((fit was.look).df k.2.2.2 ((now.room, now.ribbon), d.2.2))
    else
      let made := laidOf now selection (run (Tree.edits Form) d.2.2 k.2.2.2.2.1)
      ([.laid made.1], made.2)

theorem laid_ok : laid.ok := by
  rintro ⟨(s : Setting), (sel : Option Selection), t⟩ ⟨(s' : Setting), (sel' : Option Selection), es⟩
  show (run Piece.edits (laid.df (laidOf s sel t).2 (s', sel', es)).1 (laidOf s sel t).1,
      (laid.df (laidOf s sel t).2 (s', sel', es)).2) = laidOf s' sel' (run (Tree.edits Form) es t)
  by_cases hd : s'.density = s.density ∧ s'.sideBySide = s.sideBySide
  · have look : s'.look = s.look := by simp only [Setting.look, hd.1, hd.2]
    have law := fit_ok s.look ((s.room, s.ribbon), t) ((s'.room, s'.ribbon), es)
    have top : ((fit s.look).df ((fit s.look).f ((s.room, s.ribbon), t)).2
        ((s'.room, s'.ribbon), es)).1.getLast?.getD ((fit s.look).f ((s.room, s.ribbon), t)).1 =
          ((fit s.look).f ((s'.room, s'.ribbon), run (Tree.edits Form) es t)).1 :=
      (run_latest _ _).symm.trans (congrArg Prod.fst law)
    have kept : ((fit s.look).df ((fit s.look).f ((s.room, s.ribbon), t)).2 ((s'.room, s'.ribbon), es)).2 =
        ((fit s.look).f ((s'.room, s'.ribbon), run (Tree.edits Form) es t)).2 := congrArg Prod.snd law
    have unfolded : laid.df (laidOf s sel t).2 (s', sel', es) =
        laidNext s' sel sel' ((fit s.look).f ((s.room, s.ribbon), t)).1
          ((fit s.look).df ((fit s.look).f ((s.room, s.ribbon), t)).2 ((s'.room, s'.ribbon), es)) := by
      exact ite_eq_left hd
    rw [unfolded, laidOf_look s.look s' look, ← kept, ← top]
    exact laidNext_run s' sel sel' _ _
  · have unfolded : laid.df (laidOf s sel t).2 (s', sel', es) =
        ([.laid (laidOf s' sel' (run (Tree.edits Form) es t)).1], (laidOf s' sel' (run (Tree.edits Form) es t)).2) := by
      exact ite_eq_right hd
    rw [unfolded]
    rfl

/-- What a part is read under and drawn under: the selection, and what
every part is drawn under. -/
abbrev Read : EditStructure := prod (latest (Option Selection)) Derived.Under

/-- A part's forms, by `Boxed.forms`, with what of the selection is the
part's: the selection, if it's in the part. -/
def formed : Cached (prod Read (runs Display.Entry.edits)) Drawn where
  Cache := (Derived.partOf forms).Cache
  f a :=
    let made := (Derived.partOf forms).f (a.1.2, a.2)
    ((Option.filter (Derived.within a.2) a.1.1, made.1), made.2)
  df k d :=
    let made := (Derived.partOf forms).df k (d.1.2, d.2)
    ((Option.filter (Derived.within made.2.2.1) d.1.1, made.1), made.2)

theorem formed_ok : formed.ok := by
  intro a d
  have law := Derived.partOf_ok forms forms_ok (a.1.2, a.2) (d.1.2, d.2)
  have made := congrArg Prod.fst law
  have kept := congrArg Prod.snd law
  simp only at made kept
  show ((Option.filter (Derived.within ((Derived.partOf forms).df ((Derived.partOf forms).f (a.1.2, a.2)).2
        (d.1.2, d.2)).2.2.1) d.1.1,
      run (Tree.edits Form) ((Derived.partOf forms).df ((Derived.partOf forms).f (a.1.2, a.2)).2 (d.1.2, d.2)).1
        ((Derived.partOf forms).f (a.1.2, a.2)).1),
      ((Derived.partOf forms).df ((Derived.partOf forms).f (a.1.2, a.2)).2 (d.1.2, d.2)).2) =
    ((Option.filter (Derived.within (run Display.Entry.edits d.2 a.2)) d.1.1,
      ((Derived.partOf forms).f (Derived.Under.apply d.1.2 a.1.2, run Display.Entry.edits d.2 a.2)).1),
      ((Derived.partOf forms).f (Derived.Under.apply d.1.2 a.1.2, run Display.Entry.edits d.2 a.2)).2)
  rw [kept, made]
  rfl

/-- Context-passed counterpart of `formed`: omits `Cells` from per-part cache. -/
def formedU : Lists.UnderCached Read (runs Display.Entry.edits) Drawn where
  Cache := (Derived.partOfU formsU).Cache
  f a :=
    let made := (Derived.partOfU formsU).f (a.1.2, a.2)
    ((Option.filter (Derived.within a.2) a.1.1, made.1), made.2)
  df c k d :=
    let made := (Derived.partOfU formsU).df c.2 k (d.1.2, d.2)
    ((Option.filter (Derived.within made.2.2.1) d.1.1, made.1), made.2)

theorem formedU_ok : formedU.ok := by
  intro c e d ds
  have law := Derived.partOfU_ok formsU formsU_ok c.2 e d.2 ds
  have made := congrArg Prod.fst law
  have kept := congrArg Prod.snd law
  simp only at made kept
  show ((Option.filter (Derived.within ((Derived.partOfU formsU).df c.2 ((Derived.partOfU formsU).f (c.2, e)).2
        (d.2, ds)).2.2.1) d.1,
      run (Tree.edits Form) ((Derived.partOfU formsU).df c.2 ((Derived.partOfU formsU).f (c.2, e)).2 (d.2, ds)).1
        ((Derived.partOfU formsU).f (c.2, e)).1),
      ((Derived.partOfU formsU).df c.2 ((Derived.partOfU formsU).f (c.2, e)).2 (d.2, ds)).2) =
    ((Option.filter (Derived.within (run Display.Entry.edits ds e)) d.1,
      ((Derived.partOfU formsU).f (Derived.Under.apply d.2 c.2, run Display.Entry.edits ds e)).1),
      ((Derived.partOfU formsU).f (Derived.Under.apply d.2 c.2, run Display.Entry.edits ds e)).2)
  rw [kept, made]
  rfl

/-- What every part is laid out under: what the page is laid out for, the
selection, and what every part is drawn under. -/
abbrev Context : EditStructure := prod (latest Setting) Read

/-- A part laid out: its forms, laid out. -/
def piece : Cached (prod Context (runs Display.Entry.edits)) (runs Piece.edits) :=
  compose (Cached.aside formed) laid

theorem piece_ok : piece.ok := compose_ok _ _ (Cached.aside_ok _ formed_ok) laid_ok

/-- Context-passed part layout: omits `Cells` from per-part cache, enabling
O(N/64) bloom-mask skipping of untouched entries on cell-definition edits. -/
def pieceU : Lists.UnderCached Context (runs Display.Entry.edits) (runs Piece.edits) where
  Cache := formedU.Cache × laid.Cache
  f a :=
    let f1 := formedU.f (a.1.2, a.2)
    let f2 := laid.f (a.1.1, f1.1)
    (f2.1, (f1.2, f2.2))
  df c k d :=
    let m1 := formedU.df c.2 k.1 (d.1.2, d.2)
    let m2 := laid.df k.2 (d.1.1, m1.1)
    (m2.1, (m1.2, m2.2))

theorem pieceU_ok : pieceU.ok := by
  intro c e d ds
  have l1 := formedU_ok c.2 e d.2 ds
  have l2 := laid_ok (c.1, (formedU.f (c.2, e)).1) (d.1, (formedU.df c.2 (formedU.f (c.2, e)).2 (d.2, ds)).1)
  have h1 := congrArg Prod.fst l1
  have h2 := congrArg Prod.snd l1
  simp only at h1 h2
  simp only [pieceU]
  have l2a := congrArg Prod.fst l2
  have l2b := congrArg Prod.snd l2
  simp only [prod, latest] at l2a l2b
  rw [h1] at l2a l2b
  exact Prod.ext l2a (Prod.ext h2 l2b)

theorem pieceU_of (s : Setting) (selection : Option Selection) (seen : Display.Seen) (cells : Derived.Cells)
    (e : Display.Entry) :
    (pieceU.f ((s, selection, (seen, cells)), e)).1 =
      Piece.of (Fitted.of s (partForms seen cells e)) (selection.filter (Derived.within e)) := by
  show Piece.of ((fit s.look).f ((s.room, s.ribbon), partForms seen cells e)).1 _ = _
  rw [fit_of]
  rfl

/-- What `piece` gives from nothing is the part's boxes fitted, read for
the selection if it's in the part. -/
theorem piece_of (s : Setting) (selection : Option Selection) (seen : Display.Seen) (cells : Derived.Cells)
    (e : Display.Entry) :
    (piece.f ((s, selection, (seen, cells)), e)).1 =
      Piece.of (Fitted.of s (partForms seen cells e)) (selection.filter (Derived.within e)) := by
  show Piece.of ((fit s.look).f ((s.room, s.ribbon), partForms seen cells e)).1 _ = _
  rw [fit_of]
  rfl

/-! ## The page -/

/-- The document's parts, edited by which were. -/
abbrev Parts : EditStructure := runs (Lists.editStructure Entries.Parts)

/-- What the parts are laid out under, and the parts: what the setting
and the model's edits say, sorted by what they're asked of
(`Editor.source`). -/
def source : Inc (prod (latest Setting) (runs Editor.edits)) (prod Context Parts) :=
  ⟨fun a =>
    let made := Editor.source.f a.2
    ((a.1, a.2.selection, made.2.1), made.2.2),
   fun a d =>
    let made := Editor.source.df a.2 d.2
    ((d.1, made.1.selection, made.2.1), made.2.2)⟩

theorem source_ok : source.ok := by
  intro a d
  have law := Editor.source_ok a.2 d.2
  have under := congrArg (fun r => r.2.1) law
  have parts := congrArg (fun r => r.2.2) law
  exact Prod.ext (Prod.ext rfl (Prod.ext rfl under)) parts

/-- An edit of what the parts are laid out under that changes nothing. -/
def idle (c : Context.Value) : Context.Edit := (c.1, c.2.1, Editor.idle c.2.2)

/-- Whether an edit of what the parts are laid out under changes nothing
of it: then no part is asked. -/
def quiet (c : Context.Value) (d : Context.Edit) : Bool :=
  let was : Setting := c.1
  let now : Setting := d.1
  let selected : Option Selection := c.2.1
  let selection : Option Selection := d.2.1
  decide (now = was) && decide (selection = selected) && Editor.quiet c.2.2 d.2.2

/-- The page's pieces, each edited by being laid out again, or read
again. -/
abbrev Pieces : EditStructure := runs (Lists.editStructure (runs Piece.edits))

/-! ## Targeted part dispatch (O(log N) lookup by entry position) -/

/-- Structural key of a document part, used to track sorted notebook layout
in O(1) per edit and enable O(log N) binary search for targeted refreshes. -/
inductive EntryKind where
  | entry (p : Position)
  | end_
  | whole
  deriving DecidableEq

def entryKind : Display.Entry → EntryKind
  | .entry p _ => .entry p
  | .end_ => .end_
  | .whole .. => .whole

def pieceKind (k : pieceU.Cache) : EntryKind := entryKind k.1.2.1

/-- Root cell-read bloom mask of a part's cache (O(1) field read). -/
def pieceMask (k : pieceU.Cache) : Nat := Tree.top k.1.2.2.2.2.2

def adjKind : EntryKind → EntryKind → Bool
  | .entry p, .entry q => compare p q == .lt
  | .entry _, .end_ => true
  | _, _ => false

/-- Binary search for an entry with position `p` in `ks[lo .. hi)`. -/
def findEntryLoop (ks : Array pieceU.Cache) (p : Position) (lo hi : Nat) : Option Nat :=
  if lo < hi then
    let mid := lo + (hi - lo) / 2
    if h : mid < ks.size then
      match pieceKind ks[mid] with
      | .entry q =>
        match compare p q with
        | .lt => findEntryLoop ks p lo mid
        | .eq => some mid
        | .gt => findEntryLoop ks p (mid + 1) hi
      | _ => none
    else none
  else none
termination_by hi - lo

/-- O(log N) lookup of the entry index for position `p` in a sorted notebook cache. -/
def findEntry (ks : Array pieceU.Cache) (p : Position) : Option Nat :=
  findEntryLoop ks p 0 (ks.size - 1)

/-- Indices in a sorted notebook cache that a selection can possibly touch.
Returns `none` if the selection is at the notebook root/entries (touches all entries). -/
def selTargets (ks : Array pieceU.Cache) : Option Selection → Option (List Nat)
  | none => some []
  | some s =>
    let pathIdxs : Option (List Nat) :=
      match s.path with
      | [] => none
      | [.key k] => if k == Kinds.entries then none else some []
      | .key k :: .element p :: _ => if k == Kinds.entries then some (findEntry ks p).toList else some []
      | _ => some []
    pathIdxs.map fun ps =>
      let anchorIdxs : List Nat :=
        match s.anchor with
        | some [.key k, .element q] => if k == Kinds.entries then (findEntry ks q).toList else []
        | some [.key k] => if k == Kinds.entries then [ks.size - 1] else []
        | _ => []
      ps ++ anchorIdxs

/-- Indices in a sorted notebook cache whose folds could differ between `f1` and `f2`. -/
def foldTargets (ks : Array pieceU.Cache) (f1 f2 : List (Path × Bool)) : Option (List Nat) :=
  if equal f2 f1 then some []
  else if f1.length + f2.length ≤ 32 then
    let ofPath (path : Path) : List Nat :=
      match path with
      | .key k :: .element p :: _ => if k == Kinds.entries then (findEntry ks p).toList else []
      | _ => []
    some ((f1.flatMap fun x => ofPath x.1) ++ (f2.flatMap fun x => ofPath x.1))
  else none

/-- Collect indices in `[lo, min hi ks.size)` whose cell bloom mask overlaps `w`. -/
def scanBlock (ks : Array pieceU.Cache) (w lo hi : Nat) (acc : List Nat) : List Nat :=
  if h : lo < hi ∧ lo < ks.size then
    let acc' := if (pieceMask ks[lo] &&& w) == 0 then acc else lo :: acc
    scanBlock ks w (lo + 1) hi acc'
  else acc
termination_by hi - lo

/-- Scan 64-entry block OR-masks, inspecting only blocks whose combined mask overlaps `w`. -/
def scanBlocks (ks : Array pieceU.Cache) (blocks : Array Nat) (w b : Nat) (acc : List Nat) : List Nat :=
  if h : b < blocks.size then
    let acc' :=
      if (blocks[b] &&& w) == 0 then acc
      else scanBlock ks w (b * 64) ((b + 1) * 64) acc
    scanBlocks ks blocks w (b + 1) acc'
  else acc
termination_by blocks.size - b

/-- For context edits that keep the setting and global display tables unchanged
(and do not replace all definitions), return the exact set of entry indices
whose selection, folds, or referenced cell definitions could change:
O(log N) binary search for selection/folds, plus O(N/64) bloom-block scan for
sparse cell-definition edits. -/
def targets (c : Context.Value) (d : Context.Edit) (ks : Array pieceU.Cache) (bad : Nat)
    (blocks : Array Nat) : Option (List Nat) :=
  let s : Setting := c.1
  let sel : Option Selection := c.2.1
  let seen : Display.Seen := c.2.2.1
  let s' : Setting := d.1
  let sel' : Option Selection := d.2.1
  let seen' : Display.Seen := d.2.2.1
  let ces : List Model.CellsEdit := d.2.2.2
  if decide (s' = s) && !Derived.anyAll ces && bad == 0 &&
      equal seen'.results seen.results && equal seen'.layouts seen.layouts &&
      decide (seen'.preset = seen.preset) && equal seen'.projectionErrors seen.projectionErrors &&
      equal seen'.extraLib seen.extraLib then
    if h : 0 < ks.size then
      if pieceKind ks[ks.size - 1] == .end_ then
        match selTargets ks sel, selTargets ks sel' with
        | some i1, some i2 =>
          let seenSelIdxs : Option (List Nat) :=
            if ces.isEmpty && equal seen'.selection seen.selection then some []
            else match selTargets ks seen.selection, selTargets ks seen'.selection with
              | some i3, some i4 => some (i3 ++ i4)
              | _, _ => none
          match seenSelIdxs, foldTargets ks seen.folds seen'.folds with
          | some iSel, some iFold =>
            let cellIdxs : List Nat :=
              if ces.isEmpty then []
              else scanBlocks ks blocks (Derived.maskOf (Derived.writtenCells ces)) 0 []
            some (i1 ++ i2 ++ iSel ++ iFold ++ cellIdxs)
          | _, _ => none
        | _, _ => none
      else none
    else none
  else none

private theorem countBad_zero_adj {K : Type} (adj : K → K → Bool) :
    ∀ (l : List K), Lists.countBad adj l = 0 →
      ∀ (j : Nat) (h : j + 1 < l.length), adj (l[j]'(Nat.lt_of_succ_lt h)) l[j + 1] = true
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | a :: b :: rest, h0, j, hj => by
    simp only [Lists.countBad, Lists.badPair] at h0
    have hab : adj a b = true := by
      cases h : adj a b with
      | true => rfl
      | false => simp [h] at h0
    have hrest : Lists.countBad adj (b :: rest) = 0 := by
      simp [hab] at h0; exact h0
    cases j with
    | zero => exact hab
    | succ k =>
      exact countBad_zero_adj adj (b :: rest) hrest k (by simpa using hj)

private theorem notebook_entries_of_bad_zero (xs : List Display.Entry)
    (hbad : Lists.countBad adjKind (xs.map entryKind) = 0)
    (hne : 0 < xs.length) (hend : entryKind (xs[xs.length - 1]'(Nat.sub_lt hne Nat.one_pos)) = .end_) :
    (∀ (i : Nat) (hi : i < xs.length - 1), ∃ p, entryKind (xs[i]'(by omega)) = .entry p) ∧
    (∀ (i j : Nat) (hij : i < j) (hj : j < xs.length - 1) (p q : Position),
      entryKind (xs[i]'(by omega)) = .entry p → entryKind (xs[j]'(by omega)) = .entry q → compare p q = .lt) := by
  have hadj : ∀ (k : Nat) (hk : k + 1 < xs.length),
      adjKind (entryKind (xs[k]'(by omega))) (entryKind (xs[k + 1]'hk)) = true := fun k hk => by
    have := countBad_zero_adj adjKind (xs.map entryKind) hbad k (by simpa using hk)
    simpa using this
  have hentry : ∀ (d : Nat) (i : Nat) (_ : i + d = xs.length - 1) (_ : 0 < d),
      ∃ p, entryKind (xs[i]'(by omega)) = .entry p := by
    intro d
    induction d with
    | zero => intro _ _ hd; omega
    | succ d ih =>
      intro i hid _
      cases d with
      | zero =>
        have hi1 : i + 1 = xs.length - 1 := by omega
        have h := hadj i (by omega)
        have heq : entryKind (xs[i + 1]'(by omega)) = .end_ := by
          simpa [hi1] using hend
        rw [heq] at h
        cases hk : entryKind (xs[i]'(by omega)) with
        | entry p => exact ⟨p, rfl⟩
        | end_ => simp [hk, adjKind] at h
        | whole => simp [hk, adjKind] at h
      | succ d' =>
        obtain ⟨q, hq⟩ := ih (i + 1) (by omega) (by omega)
        have h := hadj i (by omega)
        rw [hq] at h
        cases hk : entryKind (xs[i]'(by omega)) with
        | entry p => exact ⟨p, rfl⟩
        | end_ => simp [hk, adjKind] at h
        | whole => simp [hk, adjKind] at h
  have h1 : ∀ (i : Nat) (hi : i < xs.length - 1), ∃ p, entryKind (xs[i]'(by omega)) = .entry p :=
    fun i hi => hentry (xs.length - 1 - i) i (by omega) (by omega)
  have h2 : ∀ (d : Nat) (i : Nat) (hi : i + d < xs.length - 1) (hd : 0 < d) (p q : Position),
      entryKind (xs[i]'(by omega)) = .entry p → entryKind (xs[i + d]'(by omega)) = .entry q →
      compare p q = .lt := by
    intro d
    induction d with
    | zero => intro _ _ hd; omega
    | succ d ih =>
      intro i hi _ p q hp hq
      cases d with
      | zero =>
        have h := hadj i (by omega)
        rw [hp, hq] at h
        simpa [adjKind] using h
      | succ d' =>
        obtain ⟨r, hr⟩ := h1 (i + 1) (by omega)
        have hstep := hadj i (by omega)
        rw [hp, hr] at hstep
        have hlt1 : compare p r = .lt := by simpa [adjKind] using hstep
        have hlt2 : compare r q = .lt := ih (i + 1) (by omega) (by omega) r q hr (by simpa [Nat.add_assoc, Nat.add_comm 1] using hq)
        exact Std.TransCmp.lt_trans hlt1 hlt2
  exact ⟨h1, fun i j hij hj p q hp hq => by
    have := h2 (j - i) i (by omega) (by omega) p q hp (by simpa [Nat.add_sub_cancel' (Nat.le_of_lt hij)] using hq)
    exact this⟩

private theorem findEntryLoop_complete (c : Context.Value) (xs : List Display.Entry)
    (h1 : ∀ (i : Nat) (hi : i < xs.length - 1), ∃ p, entryKind (xs[i]'(by omega)) = .entry p)
    (h2 : ∀ (i j : Nat) (hij : i < j) (hj : j < xs.length - 1) (p q : Position),
      entryKind (xs[i]'(by omega)) = .entry p → entryKind (xs[j]'(by omega)) = .entry q → compare p q = .lt)
    (p : Position) (idx : Nat) (hidx_lt : idx < xs.length - 1)
    (hidx_eq : entryKind (xs[idx]'(by omega)) = .entry p)
    (lo hi : Nat) (hlo : lo ≤ idx) (hhi : idx < hi) (hhi_le : hi ≤ xs.length - 1) :
    let ks := (xs.map fun x => (pieceU.f (c, x)).2).toArray
    findEntryLoop ks p lo hi = some idx := by
  intro ks
  unfold findEntryLoop
  have hlt : lo < hi := by omega
  have hmid_sz : lo + (hi - lo) / 2 < ks.size := by
    change lo + (hi - lo) / 2 < (xs.map fun x => (pieceU.f (c, x)).2).length
    simp; omega
  rw [ite_eq_left (by simp [hlt])]
  dsimp only
  rw [dite_eq_left hmid_sz]
  let mid := lo + (hi - lo) / 2
  have hmid_lo : lo ≤ mid := Nat.le_add_right _ _
  have hmid_hi : mid < hi := by omega
  have hmid_lt : mid < xs.length - 1 := by omega
  obtain ⟨q, hq⟩ := h1 mid hmid_lt
  have hpk : pieceKind (ks[mid]'hmid_sz) = .entry q := by
    have : pieceKind (ks[mid]'hmid_sz) = entryKind (xs[mid]'(by omega)) := by
      simp [ks, pieceKind]; rfl
    rw [this, hq]
  change (match pieceKind (ks[mid]'hmid_sz) with
    | .entry q =>
      match compare p q with
      | .lt => findEntryLoop ks p lo mid
      | .eq => some mid
      | .gt => findEntryLoop ks p (mid + 1) hi
    | _ => none) = some idx
  rw [hpk]
  dsimp only
  cases hcmp : compare p q with
  | lt =>
    have hidx_mid : idx < mid := by
      by_cases hge : mid ≤ idx
      · by_cases heq : mid = idx
        · subst heq
          have hpq : p = q := by rw [hidx_eq] at hq; exact EntryKind.entry.inj hq
          subst hpq
          rw [Std.ReflCmp.compare_self (cmp := compare)] at hcmp; cases hcmp
        · have hgt : compare q p = .lt := h2 mid idx (by omega) hidx_lt q p hq hidx_eq
          have hgt' : compare p q = .gt := by
            rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := p) (b := q), hgt]; rfl
          rw [hgt'] at hcmp; cases hcmp
      · omega
    exact findEntryLoop_complete c xs h1 h2 p idx hidx_lt hidx_eq lo mid hlo hidx_mid (by omega)
  | eq =>
    have hpq : p = q := Std.LawfulEqCmp.eq_of_compare hcmp
    have hmid_eq : mid = idx := by
      by_cases hlt1 : mid < idx
      · have hgt := h2 mid idx hlt1 hidx_lt q p hq hidx_eq
        rw [hpq, Std.ReflCmp.compare_self (cmp := compare)] at hgt; cases hgt
      · by_cases hlt2 : idx < mid
        · have hlt' := h2 idx mid hlt2 hmid_lt p q hidx_eq hq
          rw [hpq, Std.ReflCmp.compare_self (cmp := compare)] at hlt'; cases hlt'
        · omega
    exact congrArg some hmid_eq
  | gt =>
    have hmid_idx : mid < idx := by
      by_cases hle : idx ≤ mid
      · by_cases heq : idx = mid
        · subst heq
          have hpq : p = q := by rw [hidx_eq] at hq; exact EntryKind.entry.inj hq
          subst hpq
          rw [Std.ReflCmp.compare_self (cmp := compare)] at hcmp; cases hcmp
        · have hlt' := h2 idx mid (by omega) hmid_lt p q hidx_eq hq
          rw [hlt'] at hcmp; cases hcmp
      · omega
    exact findEntryLoop_complete c xs h1 h2 p idx hidx_lt hidx_eq (mid + 1) hi hmid_idx hhi hhi_le
termination_by hi - lo

private theorem selTargets_not_touches (c : Context.Value) (xs : List Display.Entry)
    (h1 : ∀ (i : Nat) (hi : i < xs.length - 1), ∃ p, entryKind (xs[i]'(by omega)) = .entry p)
    (h2 : ∀ (i j : Nat) (hij : i < j) (hj : j < xs.length - 1) (p q : Position),
      entryKind (xs[i]'(by omega)) = .entry p → entryKind (xs[j]'(by omega)) = .entry q → compare p q = .lt)
    (hne : 0 < xs.length) (hend : entryKind (xs[xs.length - 1]'(Nat.sub_lt hne Nat.one_pos)) = .end_)
    (sel : Option Selection) (idxs : List Nat)
    (hres : selTargets ((xs.map fun x => (pieceU.f (c, x)).2).toArray) sel = some idxs)
    (i : Nat) (hi : i < xs.length) (hni : i ∉ idxs) :
    sel.filter (Derived.within xs[i]) = none := by
  let ks := (xs.map fun x => (pieceU.f (c, x)).2).toArray
  cases sel with
  | none => rfl
  | some s =>
    simp only [Option.filter_some]
    suffices ht : Derived.within xs[i] s = false by simp [ht]
    change xs[i].touches s = false
    change selTargets ks (some s) = some idxs at hres
    unfold selTargets at hres
    dsimp only at hres
    cases hpi : (match s.path with
      | [] => none
      | [.key k] => if k == Kinds.entries then none else some []
      | .key k :: .element p :: _ => if k == Kinds.entries then some (findEntry ks p).toList else some []
      | _ => some []) with
    | none => rw [hpi] at hres; cases hres
    | some ps =>
      rw [hpi] at hres
      simp only [Option.map_some, Option.some.injEq] at hres
      subst hres
      have hni_ps : i ∉ ps := fun h => hni (List.mem_append_left _ h)
      have hni_anc : i ∉ (match s.anchor with
        | some [.key k, .element q] => if k == Kinds.entries then (findEntry ks q).toList else []
        | some [.key k] => if k == Kinds.entries then [ks.size - 1] else []
        | _ => []) := fun h => hni (List.mem_append_right _ h)
      by_cases hlast : i = xs.length - 1
      · have he : xs[i] = .end_ := by
          have hk : entryKind xs[i] = .end_ := by simpa [hlast] using hend
          cases hx : xs[i] with
          | end_ => rfl
          | entry _ _ => simp [hx, entryKind] at hk
          | whole _ _ => simp [hx, entryKind] at hk
        rw [he]
        simp only [Display.Entry.touches, Bool.or_eq_false_iff]
        constructor
        · cases hanc : s.anchor with
          | none => rfl
          | some ap =>
            cases ap with
            | nil => rfl
            | cons a1 as1 =>
              cases a1 with
              | key k =>
                cases as1 with
                | nil =>
                  by_cases hk : (k == Kinds.entries) = true
                  · simp only [hanc, hk, ite_true] at hni_anc
                    have : i = ks.size - 1 := by simp [ks, hlast]
                    exact absurd (by simp [this]) hni_anc
                  · simp [hk]
                | cons _ _ => rfl
              | element _ => rfl
              | follow => rfl
        · cases hp : s.path with
          | nil => simp [hp] at hpi
          | cons a1 as1 =>
            cases a1 with
            | key k =>
              cases as1 with
              | nil =>
                by_cases hk : (k == Kinds.entries) = true
                · simp [hp, hk] at hpi
                · simp [hk]
              | cons _ _ => rfl
            | element _ => rfl
            | follow => rfl
      · have hilt : i < xs.length - 1 := by omega
        obtain ⟨p, hp_kind⟩ := h1 i hilt
        have he : ∃ v, xs[i] = .entry p v := by
          cases hx : xs[i] with
          | entry q v =>
            simp only [hx, entryKind, EntryKind.entry.injEq] at hp_kind
            exact ⟨v, by rw [hp_kind]⟩
          | end_ => simp [hx, entryKind] at hp_kind
          | whole _ _ => simp [hx, entryKind] at hp_kind
        obtain ⟨v, hv⟩ := he
        rw [hv]
        have hfind : findEntry ks p = some i := by
          unfold findEntry
          have hsz : ks.size - 1 = xs.length - 1 := by simp [ks]
          rw [hsz]
          exact findEntryLoop_complete c xs h1 h2 p i hilt hp_kind 0 (xs.length - 1) (Nat.zero_le _) hilt (Nat.le_refl _)
        simp only [Display.Entry.touches, Bool.or_eq_false_iff]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · cases hp : s.path with
          | nil => rfl
          | cons a1 as1 =>
            cases a1 with
            | key k =>
              cases as1 with
              | nil => rfl
              | cons a2 as2 =>
                cases a2 with
                | element q =>
                  simp only [Display.Entry.under, Bool.and_eq_false_iff]
                  by_cases hk : (k == Kinds.entries) = true
                  · by_cases hqp : (q == p) = true
                    · have hqeq : q = p := eq_of_beq hqp
                      subst hqeq
                      simp only [hp, hk, ite_true, hfind, Option.toList_some, Option.some.injEq] at hpi
                      subst hpi
                      exact absurd (List.mem_cons_self ..) hni_ps
                    · exact Or.inr (by simpa using hqp)
                  · exact Or.inl (by simpa using hk)
                | key _ => rfl
                | follow => rfl
            | element _ => rfl
            | follow => rfl
        · cases hp : s.path with
          | nil => simp [hp] at hpi
          | cons a1 as1 =>
            cases a1 with
            | key k =>
              cases as1 with
              | nil =>
                by_cases hk : (k == Kinds.entries) = true
                · simp [hp, hk] at hpi
                · simp [Display.Entry.over, hk]
              | cons a2 as2 =>
                cases a2 with
                | element q =>
                  cases as2 with
                  | nil =>
                    simp only [Display.Entry.over, Bool.and_eq_false_iff]
                    by_cases hk : (k == Kinds.entries) = true
                    · by_cases hqp : (q == p) = true
                      · have hqeq : q = p := eq_of_beq hqp
                        subst hqeq
                        simp only [hp, hk, ite_true, hfind, Option.toList_some, Option.some.injEq] at hpi
                        subst hpi
                        exact absurd (List.mem_cons_self ..) hni_ps
                      · exact Or.inr (by simpa using hqp)
                    · exact Or.inl (by simpa using hk)
                  | cons _ _ => rfl
                | key _ => rfl
                | follow => rfl
            | element _ => rfl
            | follow => rfl
        · cases hanc : s.anchor with
          | none => rfl
          | some ap =>
            cases ap with
            | nil => rfl
            | cons a1 as1 =>
              cases a1 with
              | key k =>
                cases as1 with
                | nil => rfl
                | cons a2 as2 =>
                  cases a2 with
                  | element q =>
                    cases as2 with
                    | nil =>
                      simp only [Bool.and_eq_false_iff]
                      by_cases hk : (k == Kinds.entries) = true
                      · by_cases hqp : (q == p) = true
                        · have hqeq : q = p := eq_of_beq hqp
                          subst hqeq
                          simp only [hanc, hk, ite_true, hfind, Option.toList_some] at hni_anc
                          exact absurd (List.mem_cons_self ..) hni_anc
                        · exact Or.inr (by simpa using hqp)
                      · exact Or.inl (by simpa using hk)
                    | cons _ _ => rfl
                  | key _ => rfl
                  | follow => rfl
              | element _ => rfl
              | follow => rfl

private theorem foldTargets_same (c : Context.Value) (xs : List Display.Entry)
    (h1 : ∀ (i : Nat) (hi : i < xs.length - 1), ∃ p, entryKind (xs[i]'(by omega)) = .entry p)
    (h2 : ∀ (i j : Nat) (hij : i < j) (hj : j < xs.length - 1) (p q : Position),
      entryKind (xs[i]'(by omega)) = .entry p → entryKind (xs[j]'(by omega)) = .entry q → compare p q = .lt)
    (hne : 0 < xs.length) (hend : entryKind (xs[xs.length - 1]'(Nat.sub_lt hne Nat.one_pos)) = .end_)
    (f1 f2 : List (Path × Bool)) (idxs : List Nat)
    (hres : foldTargets ((xs.map fun x => (pieceU.f (c, x)).2).toArray) f1 f2 = some idxs)
    (i : Nat) (hi : i < xs.length) (hni : i ∉ idxs) :
    Derived.foldsIn xs[i] f2 = Derived.foldsIn xs[i] f1 := by
  let ks := (xs.map fun x => (pieceU.f (c, x)).2).toArray
  change foldTargets ks f1 f2 = some idxs at hres
  unfold foldTargets at hres
  by_cases heq : equal f2 f1 = true
  · rw [equal_sound _ _ heq]
  · rw [ite_eq_right heq] at hres
    by_cases hlen : f1.length + f2.length ≤ 32
    · rw [ite_eq_left (by simp [hlen])] at hres
      injection hres with hres
      subst hres
      have hnone : ∀ (fs : List (Path × Bool)),
          (∀ x ∈ fs, i ∉ (match x.1 with
            | .key k :: .element p :: _ => if k == Kinds.entries then (findEntry ks p).toList else []
            | _ => [])) →
          Derived.foldsIn xs[i] fs = [] := by
        intro fs hfs
        simp only [Derived.foldsIn, List.filter_eq_nil_iff]
        intro x hx
        have hnot := hfs x hx
        by_cases hlast : i = xs.length - 1
        · have he : xs[i] = .end_ := by
            have hk : entryKind xs[i] = .end_ := by simpa [hlast] using hend
            cases hxi : xs[i] with
            | end_ => rfl
            | entry _ _ => simp [hxi, entryKind] at hk
            | whole _ _ => simp [hxi, entryKind] at hk
          rw [he]; simp [Derived.inside]
        · have hilt : i < xs.length - 1 := by omega
          obtain ⟨p, hp_kind⟩ := h1 i hilt
          have he : ∃ v, xs[i] = .entry p v := by
            cases hxi : xs[i] with
            | entry q v =>
              simp only [hxi, entryKind, EntryKind.entry.injEq] at hp_kind
              exact ⟨v, by rw [hp_kind]⟩
            | end_ => simp [hxi, entryKind] at hp_kind
            | whole _ _ => simp [hxi, entryKind] at hp_kind
          obtain ⟨v, hv⟩ := he
          rw [hv]
          have hfind : findEntry ks p = some i := by
            unfold findEntry
            have hsz : ks.size - 1 = xs.length - 1 := by simp [ks]
            rw [hsz]
            exact findEntryLoop_complete c xs h1 h2 p i hilt hp_kind 0 (xs.length - 1) (Nat.zero_le _) hilt (Nat.le_refl _)
          simp only [Derived.inside, Display.entryAt, Display.entriesPath, List.cons_append, List.nil_append]
          intro hin
          cases hxp : x.1 with
          | nil => simp [hxp] at hin
          | cons a1 as1 =>
            cases a1 with
            | key k =>
              cases as1 with
              | nil => simp [hxp] at hin
              | cons a2 as2 =>
                cases a2 with
                | element q =>
                  simp only [hxp, List.isPrefixOf, Bool.and_eq_true, beq_iff_eq, Step.key.injEq,
                    Step.element.injEq] at hin
                  obtain ⟨hk, hq, _⟩ := hin
                  subst hk; subst hq
                  simp only [hxp, beq_self_eq_true, ite_true, hfind, Option.toList_some] at hnot
                  exact hnot (List.mem_cons_self ..)
                | key _ => simp [hxp] at hin
                | follow => simp [hxp] at hin
            | element _ => simp [hxp] at hin
            | follow => simp [hxp] at hin
      have hf1 : Derived.foldsIn xs[i] f1 = [] :=
        hnone f1 fun x hx hmem => hni (List.mem_append_left _ (List.mem_flatMap.mpr ⟨x, hx, hmem⟩))
      have hf2 : Derived.foldsIn xs[i] f2 = [] :=
        hnone f2 fun x hx hmem => hni (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, hx, hmem⟩))
      rw [hf1, hf2]
    · simp [hlen] at hres

private theorem scanBlock_miss (ks : Array pieceU.Cache) (w lo hi : Nat) (acc : List Nat)
    (i : Nat) (hi_ks : i < ks.size) (hnot : i ∉ scanBlock ks w lo hi acc) :
    i ∉ acc ∧ (lo ≤ i → i < hi → (pieceMask ks[i] &&& w) = 0) := by
  unfold scanBlock at hnot
  by_cases h : lo < hi ∧ lo < ks.size
  · rw [dite_eq_left h] at hnot
    let acc' := if (pieceMask ks[lo] &&& w) == 0 then acc else lo :: acc
    obtain ⟨hacc', hrest⟩ := scanBlock_miss ks w (lo + 1) hi acc' i hi_ks hnot
    have hnot_acc : i ∉ acc := by
      intro hmem
      apply hacc'
      simp only [acc']
      split
      · exact hmem
      · exact List.mem_cons_of_mem _ hmem
    refine ⟨hnot_acc, fun hlo hhi => ?_⟩
    by_cases heq : i = lo
    · subst heq
      cases hm : (pieceMask ks[i] &&& w) == 0 with
      | true => exact eq_of_beq hm
      | false =>
        exfalso
        apply hacc'
        simp [acc', hm]
    · exact hrest (by omega) hhi
  · rw [dite_eq_right h] at hnot
    exact ⟨hnot, fun hlo hhi => by exfalso; exact h ⟨by omega, by omega⟩⟩
termination_by hi - lo

private theorem scanBlocks_mono (ks : Array pieceU.Cache) (blocks : Array Nat) (w b : Nat) (a : List Nat)
    (i : Nat) (hi_ks : i < ks.size) (ha : i ∈ a) : i ∈ scanBlocks ks blocks w b a := by
  unfold scanBlocks
  by_cases h : b < blocks.size
  · rw [dite_eq_left h]
    apply scanBlocks_mono ks blocks w (b + 1) _ i hi_ks
    split
    · exact ha
    · exact Decidable.byContradiction fun hn => (scanBlock_miss ks w (b * 64) ((b + 1) * 64) a i hi_ks hn).1 ha
  · rw [dite_eq_right h]; exact ha
termination_by blocks.size - b

private theorem scanBlocks_miss (ks : Array pieceU.Cache) (w b : Nat) (acc : List Nat)
    (i : Nat) (hi_ks : i < ks.size) (hb : b ≤ i / 64)
    (hnot : i ∉ scanBlocks ks (Lists.allBlocks pieceMask ks) w b acc) :
    (pieceMask ks[i] &&& w) = 0 := by
  let blocks := Lists.allBlocks pieceMask ks
  have hbi : i / 64 < blocks.size := by simp [blocks, Lists.allBlocks]; omega
  unfold scanBlocks at hnot
  have hlt : b < blocks.size := by omega
  rw [dite_eq_left hlt] at hnot
  let acc' :=
    if (blocks[b] &&& w) == 0 then acc
    else scanBlock ks w (b * 64) ((b + 1) * 64) acc
  by_cases heq : b = i / 64
  · subst heq
    have hnot_acc' : i ∉ acc' := fun hmem => hnot (scanBlocks_mono ks blocks w (i / 64 + 1) acc' i hi_ks hmem)
    cases hbm : (blocks[i / 64] &&& w) == 0 with
    | true =>
      exact Lists.allBlocks_miss pieceMask ks i w hi_ks (eq_of_beq hbm)
    | false =>
      simp only [acc', hbm, Bool.false_eq_true, ite_false] at hnot_acc'
      exact (scanBlock_miss ks w ((i / 64) * 64) ((i / 64 + 1) * 64) acc i hi_ks hnot_acc').2 (by omega) (by omega)
  · exact scanBlocks_miss ks w (b + 1) acc' i hi_ks (by omega) hnot
termination_by i / 64 - b

private theorem targets_ok (c : Context.Value) (d : Context.Edit) (xs : List Display.Entry) (idxs : List Nat)
    (ht : targets c d ((xs.map fun x => (pieceU.f (c, x)).2).toArray)
      (Lists.countBad adjKind (((xs.map fun x => (pieceU.f (c, x)).2).toArray).toList.map pieceKind))
      (Lists.allBlocks pieceMask ((xs.map fun x => (pieceU.f (c, x)).2).toArray)) = some idxs)
    (i : Nat) (hi : i < xs.length) (hni : i ∉ idxs) :
    pieceU.f (Context.apply d c, xs[i]) = pieceU.f (c, xs[i]) := by
  obtain ⟨(s : Setting), (sel : Option Selection), (seen : Display.Seen), cells⟩ := c
  obtain ⟨(s' : Setting), (sel' : Option Selection), (seen' : Display.Seen), (ces : List Model.CellsEdit)⟩ := d
  let ks := (xs.map fun x => (pieceU.f ((s, sel, seen, cells), x)).2).toArray
  let blocks := Lists.allBlocks pieceMask ks
  have hbad_eq : Lists.countBad adjKind (ks.toList.map pieceKind) = Lists.countBad adjKind (xs.map entryKind) := by
    change Lists.countBad adjKind ((xs.map fun x => (pieceU.f ((s, sel, seen, cells), x)).2).map pieceKind) = _
    rw [List.map_map]
    rfl
  change targets (s, sel, seen, cells) (s', sel', seen', ces) ks
    (Lists.countBad adjKind (ks.toList.map pieceKind)) blocks = some idxs at ht
  unfold targets at ht
  dsimp only at ht
  by_cases hcond : (decide (s' = s) && !Derived.anyAll ces &&
      (Lists.countBad adjKind (ks.toList.map pieceKind) == 0) &&
      equal seen'.results seen.results && equal seen'.layouts seen.layouts &&
      decide (seen'.preset = seen.preset) && equal seen'.projectionErrors seen.projectionErrors &&
      equal seen'.extraLib seen.extraLib) = true
  · rw [ite_eq_left hcond] at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at hcond
    obtain ⟨⟨⟨⟨⟨⟨⟨hs, hall⟩, hbad0⟩, hres⟩, hlay⟩, hpre⟩, hpe⟩, hel⟩ := hcond
    subst hs
    rw [hbad_eq] at hbad0
    by_cases hne : 0 < ks.size
    · rw [dite_eq_left hne] at ht
      have hne_xs : 0 < xs.length := by simpa [ks] using hne
      by_cases hend : (pieceKind (ks[ks.size - 1]'(Nat.sub_lt hne Nat.one_pos)) == .end_) = true
      · rw [ite_eq_left hend] at ht
        have hend_xs : entryKind (xs[xs.length - 1]'(Nat.sub_lt hne_xs Nat.one_pos)) = .end_ := by
          have : pieceKind (ks[ks.size - 1]'(Nat.sub_lt hne Nat.one_pos)) =
              entryKind (xs[xs.length - 1]'(Nat.sub_lt hne_xs Nat.one_pos)) := by
            simp [ks, pieceKind]; rfl
          rw [← this]; exact eq_of_beq hend
        obtain ⟨h1, h2⟩ := notebook_entries_of_bad_zero xs hbad0 hne_xs hend_xs
        cases hs1 : selTargets ks sel with
        | none => rw [hs1] at ht; cases ht
        | some i1 =>
          cases hs2 : selTargets ks sel' with
          | none => rw [hs1, hs2] at ht; cases ht
          | some i2 =>
            rw [hs1, hs2] at ht
            dsimp only at ht
            cases hss : (if ces.isEmpty && equal seen'.selection seen.selection then some []
              else match selTargets ks seen.selection, selTargets ks seen'.selection with
                | some i3, some i4 => some (i3 ++ i4)
                | _, _ => none) with
            | none => rw [hss] at ht; cases ht
            | some iSel =>
              cases hf : foldTargets ks seen.folds seen'.folds with
              | none => rw [hss, hf] at ht; cases ht
              | some iFold =>
                rw [hss, hf] at ht
                injection ht with ht
                subst ht
                have hni1 : i ∉ i1 := fun h => hni (by simp [h])
                have hni2 : i ∉ i2 := fun h => hni (by simp [h])
                have hniSel : i ∉ iSel := fun h => hni (by simp [h])
                have hniFold : i ∉ iFold := fun h => hni (by simp [h])
                have hniCell : i ∉ (if ces.isEmpty then []
                    else scanBlocks ks blocks (Derived.maskOf (Derived.writtenCells ces)) 0 []) :=
                  fun h => hni (List.mem_append_right _ h)
                have hsel1 := selTargets_not_touches (s', sel, seen, cells) xs h1 h2 hne_xs hend_xs sel i1 hs1 i hi hni1
                have hsel2 := selTargets_not_touches (s', sel, seen, cells) xs h1 h2 hne_xs hend_xs sel' i2 hs2 i hi hni2
                have hsel_eq : sel'.filter (Derived.within xs[i]) = sel.filter (Derived.within xs[i]) := by
                  rw [hsel1, hsel2]
                have hfolds_eq := foldTargets_same (s', sel, seen, cells) xs h1 h2 hne_xs hend_xs seen.folds seen'.folds iFold hf i hi hniFold
                by_cases hces : ces.isEmpty = true
                · have hces_nil : ces = [] := List.isEmpty_iff.mp hces
                  subst hces_nil
                  have hseen_sel_eq : seen'.selection.filter (Derived.within xs[i]) = seen.selection.filter (Derived.within xs[i]) := by
                    by_cases heqs : equal seen'.selection seen.selection = true
                    · rw [equal_sound _ _ heqs]
                    · simp only [List.isEmpty_nil, heqs, Bool.and_false, Bool.false_eq_true, ite_false] at hss
                      cases hs3 : selTargets ks seen.selection with
                      | none => rw [hs3] at hss; cases hss
                      | some i3 =>
                        cases hs4 : selTargets ks seen'.selection with
                        | none => rw [hs3, hs4] at hss; cases hss
                        | some i4 =>
                          rw [hs3, hs4] at hss
                          injection hss with hss
                          subst hss
                          have h3 := selTargets_not_touches (s', sel, seen, cells) xs h1 h2 hne_xs hend_xs seen.selection i3 hs3 i hi (fun h => hniSel (List.mem_append_left _ h))
                          have h4 := selTargets_not_touches (s', sel, seen, cells) xs h1 h2 hne_xs hend_xs seen'.selection i4 hs4 i hi (fun h => hniSel (List.mem_append_right _ h))
                          rw [h3, h4]
                  have hnarrow : Derived.narrow xs[i] seen' = Derived.narrow xs[i] seen := by
                    simp only [Derived.narrow, hfolds_eq, equal_sound _ _ hres, equal_sound _ _ hlay, hpre,
                      equal_sound _ _ hpe, equal_sound _ _ hel, hseen_sel_eq]
                  have hformed : formedU.f ((sel', seen', cells), xs[i]) = formedU.f ((sel, seen, cells), xs[i]) := by
                    simp only [formedU, hsel_eq, Derived.partOfU_narrow formsU seen seen' cells xs[i] hnarrow]
                  show pieceU.f ((s', sel', seen', cells), xs[i]) = pieceU.f ((s', sel, seen, cells), xs[i])
                  simp only [pieceU, hformed]
                · simp only [hces, Bool.false_and, Bool.false_eq_true, ite_false] at hss hniCell
                  cases hs3 : selTargets ks seen.selection with
                  | none => rw [hs3] at hss; cases hss
                  | some i3 =>
                    cases hs4 : selTargets ks seen'.selection with
                    | none => rw [hs3, hs4] at hss; cases hss
                    | some i4 =>
                      rw [hs3, hs4] at hss
                      injection hss with hss
                      subst hss
                      have h3 := selTargets_not_touches (s', sel, seen, cells) xs h1 h2 hne_xs hend_xs seen.selection i3 hs3 i hi (fun h => hniSel (List.mem_append_left _ h))
                      have h4 := selTargets_not_touches (s', sel, seen, cells) xs h1 h2 hne_xs hend_xs seen'.selection i4 hs4 i hi (fun h => hniSel (List.mem_append_right _ h))
                      have hseen_sel_eq : seen'.selection.filter (Derived.within xs[i]) = seen.selection.filter (Derived.within xs[i]) := by
                        rw [h3, h4]
                      have hnarrow : Derived.narrow xs[i] seen' = Derived.narrow xs[i] seen := by
                        simp only [Derived.narrow, hfolds_eq, equal_sound _ _ hres, equal_sound _ _ hlay, hpre,
                          equal_sound _ _ hpe, equal_sound _ _ hel, hseen_sel_eq]
                      have hi_ks : i < ks.size := by simpa [ks] using hi
                      have hmask0 := scanBlocks_miss ks (Derived.maskOf (Derived.writtenCells ces)) 0 [] i hi_ks (Nat.zero_le _) hniCell
                      have hmask_eq : pieceMask (ks[i]'hi_ks) =
                          Tree.top (Tree.notes (Derived.note (Derived.narrow xs[i] seen, cells)) Derived.join
                            ((Derived.seed xs[i]).tree (Derived.linked (Derived.links (Derived.narrow xs[i] seen, cells)) Derived.follows))) := by
                        simp [ks, pieceMask]; rfl
                      rw [hmask_eq] at hmask0
                      have howned := Derived.ownedU_miss shape (Derived.narrow xs[i] seen) cells ces (Derived.seed xs[i])
                        (by simpa [Derived.narrow] using h3) hall hmask0
                      have hpart : (Derived.partOfU formsU).f ((seen', run Editor.cellsEdits ces cells), xs[i]) =
                          (Derived.partOfU formsU).f ((seen, cells), xs[i]) := by
                        simp only [Derived.partOfU, hnarrow]
                        change ((formsU.f ((Derived.narrow xs[i] seen, run Derived.cellsEdits ces cells), Derived.seed xs[i])).1,
                            (Derived.narrow xs[i] seen, xs[i],
                              (formsU.f ((Derived.narrow xs[i] seen, run Derived.cellsEdits ces cells), Derived.seed xs[i])).2)) = _
                        rw [formsU, howned]
                      have hformed : formedU.f ((sel', seen', run Editor.cellsEdits ces cells), xs[i]) =
                          formedU.f ((sel, seen, cells), xs[i]) := by
                        simp only [formedU, hsel_eq, hpart]
                      show pieceU.f ((s', sel', seen', run Editor.cellsEdits ces cells), xs[i]) =
                        pieceU.f ((s', sel, seen, cells), xs[i])
                      simp only [pieceU, hformed]
      · rw [ite_eq_right hend] at ht; cases ht
    · rw [dite_eq_right hne] at ht; cases ht
  · rw [ite_eq_right hcond] at ht; cases ht

/-- The page laid out, as an incremental function of what it's laid out
for and the model: selection and fold edits dispatch in O(log N) to only
the 1–2 affected parts, and sparse cell-definition edits skip untouched
entries via 64-entry chunked bloom masks. -/
def paged : Cached (prod (latest Setting) (runs Editor.edits)) Pieces :=
  compose (cached source) (Lists.mapUnderAtU pieceU idle quiet pieceKind adjKind pieceMask targets)

theorem paged_ok : paged.ok :=
  compose_ok _ _ (cached_ok _ source_ok)
    (Lists.mapUnderAtU_ok pieceU idle quiet pieceKind adjKind pieceMask targets pieceU_ok (fun _ => rfl)
      (fun c d h x => by
        obtain ⟨s, sel, seen, cells⟩ := c
        obtain ⟨s', sel', seen', ces⟩ := d
        simp only [quiet, Editor.quiet, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
        obtain ⟨⟨hs, hsel⟩, hseen, hc⟩ := h
        have e := Display.eq_of_still seen seen' hseen
        subst hc
        subst hs
        subst hsel
        show pieceU.f ((s', sel', (seen', cells)), x) = pieceU.f ((s', sel', (seen, cells)), x)
        rw [e])
      (fun _ _ _ => rfl)
      targets_ok)

/-- What the layout gives from nothing is the document's parts, each laid
out from nothing. -/
theorem paged_pieces (s : Setting) (m : Model) : (paged.f (s, m)).1 = pieces s m.doc m.seen m.selection := by
  show (m.viewEntries).map (fun e => (pieceU.f ((s, m.selection, (m.seen, m.doc.cells)), e)).1) = _
  exact List.map_congr_left fun e _ => pieceU_of s m.selection m.seen m.doc.cells e

/-! ## Incremental page height maintenance (O(1) per edit) -/

private def sumHeight (ps : List Piece) : Pixels :=
  ps.foldl (fun h p => h + p.height) 0

private theorem sumHeight_acc (ps : List Piece) (acc : Pixels) :
    ps.foldl (fun h p => h + p.height) acc = acc + sumHeight ps := by
  induction ps generalizing acc with
  | nil => apply Pixels.ext; simp [sumHeight]
  | cons p ps ih =>
    simp only [List.foldl_cons, sumHeight]
    rw [ih (acc + p.height), ih (0 + p.height)]
    apply Pixels.ext
    change acc.count + p.height.count + (sumHeight ps).count =
      acc.count + (0 + p.height.count + (sumHeight ps).count)
    omega

private theorem sumHeight_cons (p : Piece) (ps : List Piece) :
    sumHeight (p :: ps) = p.height + sumHeight ps := by
  unfold sumHeight
  rw [List.foldl_cons, sumHeight_acc]
  apply Pixels.ext
  change 0 + p.height.count + (sumHeight ps).count = p.height.count + (sumHeight ps).count
  omega

private def insertWithHeight : List Piece → Nat → Piece → List Piece × Pixels
  | [], _, p => ([p], p.height)
  | ps, 0, p => (p :: ps, p.height)
  | q :: ps, i + 1, p =>
    let r := insertWithHeight ps i p
    (q :: r.1, r.2)

private def removeWithHeight : List Piece → Nat → List Piece × Pixels
  | [], _ => ([], 0)
  | q :: ps, 0 => (ps, q.height)
  | q :: ps, i + 1 =>
    let r := removeWithHeight ps i
    (q :: r.1, r.2)

private def updateWithHeight : List Piece → Nat → List Piece.Edit → List Piece × Pixels × Pixels
  | [], _, _ => ([], 0, 0)
  | q :: ps, 0, es =>
    let q' := run Piece.edits es q
    (q' :: ps, q.height, q'.height)
  | q :: ps, i + 1, es =>
    let r := updateWithHeight ps i es
    (q :: r.1, r.2)

private theorem insertWithHeight_ok (ps : List Piece) (i : Nat) (p : Piece) :
    (insertWithHeight ps i p).1 = Lists.insert ps i p ∧
      (insertWithHeight ps i p).2 = p.height ∧
      sumHeight (Lists.insert ps i p) = sumHeight ps + p.height := by
  induction ps generalizing i with
  | nil =>
    refine ⟨rfl, rfl, ?_⟩
    apply Pixels.ext
    simp [Lists.insert, sumHeight]
  | cons q ps ih =>
    cases i with
    | zero =>
      refine ⟨rfl, rfl, ?_⟩
      apply Pixels.ext
      simp only [Lists.insert, sumHeight_cons]
      change p.height.count + (q.height.count + (sumHeight ps).count) =
        q.height.count + (sumHeight ps).count + p.height.count
      omega
    | succ i =>
      obtain ⟨h1, h2, h3⟩ := ih i
      refine ⟨congrArg (q :: ·) h1, h2, ?_⟩
      simp only [Lists.insert, sumHeight_cons, h3]
      apply Pixels.ext
      change q.height.count + ((sumHeight ps).count + p.height.count) =
        q.height.count + (sumHeight ps).count + p.height.count
      omega

private theorem removeWithHeight_ok (ps : List Piece) (i : Nat) :
    (removeWithHeight ps i).1 = Lists.remove ps i ∧
      (removeWithHeight ps i).2.count ≤ (sumHeight ps).count ∧
      (sumHeight (Lists.remove ps i)).count = (sumHeight ps).count - (removeWithHeight ps i).2.count := by
  induction ps generalizing i with
  | nil => simp [removeWithHeight, Lists.remove, sumHeight]
  | cons q ps ih =>
    cases i with
    | zero =>
      simp only [removeWithHeight, Lists.remove, sumHeight_cons]
      refine ⟨trivial, ?_, ?_⟩
      · change q.height.count ≤ q.height.count + (sumHeight ps).count; omega
      · change (sumHeight ps).count = q.height.count + (sumHeight ps).count - q.height.count; omega
    | succ i =>
      obtain ⟨h1, h2, h3⟩ := ih i
      refine ⟨congrArg (q :: ·) h1, ?_, ?_⟩
      · simp only [removeWithHeight, sumHeight_cons]
        change (removeWithHeight ps i).2.count ≤ q.height.count + (sumHeight ps).count
        omega
      · simp only [removeWithHeight, Lists.remove, sumHeight_cons]
        change q.height.count + (sumHeight (Lists.remove ps i)).count =
          q.height.count + (sumHeight ps).count - (removeWithHeight ps i).2.count
        omega

private theorem updateWithHeight_ok (ps : List Piece) (i : Nat) (es : List Piece.Edit) :
    (updateWithHeight ps i es).1 = Lists.update (runs Piece.edits) ps i es ∧
      (updateWithHeight ps i es).2.1.count ≤ (sumHeight ps).count ∧
      (sumHeight (Lists.update (runs Piece.edits) ps i es)).count =
        (sumHeight ps).count - (updateWithHeight ps i es).2.1.count + (updateWithHeight ps i es).2.2.count := by
  induction ps generalizing i with
  | nil => simp [updateWithHeight, Lists.update, sumHeight]
  | cons q ps ih =>
    cases i with
    | zero =>
      simp only [updateWithHeight, Lists.update, sumHeight_cons]
      refine ⟨trivial, ?_, ?_⟩
      · change q.height.count ≤ q.height.count + (sumHeight ps).count; omega
      · change (run Piece.edits es q).height.count + (sumHeight ps).count =
          q.height.count + (sumHeight ps).count - q.height.count + (run Piece.edits es q).height.count
        omega
    | succ i =>
      obtain ⟨h1, h2, h3⟩ := ih i
      refine ⟨congrArg (q :: ·) h1, ?_, ?_⟩
      · simp only [updateWithHeight, sumHeight_cons]
        change (updateWithHeight ps i es).2.1.count ≤ q.height.count + (sumHeight ps).count
        omega
      · simp only [updateWithHeight, Lists.update, sumHeight_cons]
        change q.height.count + (sumHeight (Lists.update (runs Piece.edits) ps i es)).count =
          q.height.count + (sumHeight ps).count - (updateWithHeight ps i es).2.1.count +
            (updateWithHeight ps i es).2.2.count
        omega

/-- Apply a run of piece edits while maintaining total page height incrementally. -/
def applyWithHeight : List (Lists.Edit.of (runs Piece.edits)) → List Piece → Pixels → List Piece × Pixels
  | [], ps, h => (ps, h)
  | .insert i p :: es, ps, h =>
    let r := insertWithHeight ps i p
    applyWithHeight es r.1 (h + r.2)
  | .delete i :: es, ps, h =>
    let r := removeWithHeight ps i
    applyWithHeight es r.1 (.ofDevice (h.count - r.2.count))
  | .update i pes :: es, ps, h =>
    if Piece.Edit.reads pes then
      applyWithHeight es (Lists.update (runs Piece.edits) ps i pes) h
    else
      let r := updateWithHeight ps i pes
      applyWithHeight es r.1 (.ofDevice (h.count - r.2.1.count + r.2.2.count))

private theorem sumHeight_reads (ps : List Piece) (i : Nat) (pes : List Piece.Edit)
    (hr : Piece.Edit.reads pes = true) :
    sumHeight (Lists.update (runs Piece.edits) ps i pes) = sumHeight ps := by
  induction ps generalizing i with
  | nil => rfl
  | cons q ps ih =>
    cases i with
    | zero =>
      simp only [Lists.update, sumHeight_cons]
      have hf : (run Piece.edits pes q).fitted = q.fitted := Piece.Edit.reads_fitted pes q hr
      have hh : (run Piece.edits pes q).height = q.height := by simp [Piece.height, hf]
      rw [hh]
    | succ i => simp only [Lists.update, sumHeight_cons, ih]

theorem applyWithHeight_ok (es : List (Lists.Edit.of (runs Piece.edits))) (ps : List Piece) :
    (applyWithHeight es ps (sumHeight ps)).1 = Pieces.apply es ps ∧
      (applyWithHeight es ps (sumHeight ps)).2 = sumHeight (Pieces.apply es ps) := by
  induction es generalizing ps with
  | nil => exact ⟨rfl, rfl⟩
  | cons e es ih =>
    cases e with
    | insert i p =>
      obtain ⟨h1, h2, h3⟩ := insertWithHeight_ok ps i p
      simp only [applyWithHeight, h1, h2, ← h3]
      exact ih (Lists.insert ps i p)
    | delete i =>
      obtain ⟨h1, _, h3⟩ := removeWithHeight_ok ps i
      have hpx : Pixels.ofDevice ((sumHeight ps).count - (removeWithHeight ps i).2.count) =
          sumHeight (Lists.remove ps i) := Pixels.ext h3.symm
      simp only [applyWithHeight, h1, hpx]
      exact ih (Lists.remove ps i)
    | update i pes =>
      simp only [applyWithHeight]
      cases hr : Piece.Edit.reads pes with
      | true =>
        simp only [ite_true]
        rw [← sumHeight_reads ps i pes hr]
        exact ih (Lists.update (runs Piece.edits) ps i pes)
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        obtain ⟨h1, _, h3⟩ := updateWithHeight_ok ps i pes
        have hpx : Pixels.ofDevice ((sumHeight ps).count - (updateWithHeight ps i pes).2.1.count +
            (updateWithHeight ps i pes).2.2.count) =
            sumHeight (Lists.update (runs Piece.edits) ps i pes) := Pixels.ext h3.symm
        rw [h1, hpx]
        exact ih (Lists.update (runs Piece.edits) ps i pes)

/-- Apply a run of piece edits in-place on an `Array Piece`, maintaining total
height in O(1) per edit. Avoids O(N²) list traversal when many parts change at
once (e.g. whole-notebook selection during grounding or bulk cell updates). -/
def applyArrWithHeight : List (Lists.Edit.of (runs Piece.edits)) → Array Piece → Pixels → Array Piece × Pixels
  | [], arr, h => (arr, h)
  | .insert i p :: es, arr, h =>
    let arr' := if hi : i ≤ arr.size then arr.insertIdx i p hi else arr.push p
    applyArrWithHeight es arr' (h + p.height)
  | .delete i :: es, arr, h =>
    if hi : i < arr.size then
      let q := arr[i]
      applyArrWithHeight es (arr.eraseIdx i hi) (.ofDevice (h.count - q.height.count))
    else
      applyArrWithHeight es arr h
  | .update i pes :: es, arr, h =>
    if hi : i < arr.size then
      let q := arr[i]
      let q' := run Piece.edits pes q
      let h' := if Piece.Edit.reads pes then h else .ofDevice (h.count - q.height.count + q'.height.count)
      applyArrWithHeight es (arr.set i q' hi) h'
    else
      applyArrWithHeight es arr h

private theorem list_insertIdx_eq_insert {α : Type} (ys : List α) (i : Nat) (x : α) (h : i ≤ ys.length) :
    ys.insertIdx i x = Lists.insert ys i x := by
  induction ys generalizing i with
  | nil =>
    cases i with
    | zero => rfl
    | succ i => simp at h
  | cons y ys ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.insertIdx_succ_cons]
      exact congrArg (y :: ·) (ih i (Nat.le_of_succ_le_succ h))

private theorem list_eraseIdx_eq_remove {α : Type} (ys : List α) (i : Nat) :
    ys.eraseIdx i = Lists.remove ys i := by
  induction ys generalizing i with
  | nil => rfl
  | cons y ys ih =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg (y :: ·) (ih i)

private theorem removeWithHeight_get (ps : List Piece) (i : Nat) (hi : i < ps.length) :
    (removeWithHeight ps i).2 = ps[i].height := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons q ps ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

private theorem updateWithHeight_get (ps : List Piece) (i : Nat) (pes : List Piece.Edit) (hi : i < ps.length) :
    (updateWithHeight ps i pes).2 = (ps[i].height, (run Piece.edits pes ps[i]).height) := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons q ps ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

private theorem list_set_eq_update_pieces (ps : List Piece) (i : Nat) (pes : List Piece.Edit) (hi : i < ps.length) :
    ps.set i (run Piece.edits pes ps[i]) = Lists.update (runs Piece.edits) ps i pes := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons q ps ih =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg (q :: ·) (ih i (Nat.lt_of_succ_lt_succ hi))

private theorem applyArrWithHeight_ok (es : List (Lists.Edit.of (runs Piece.edits))) (arr : Array Piece) :
    (applyArrWithHeight es arr (sumHeight arr.toList)).1.toList = Pieces.apply es arr.toList ∧
      (applyArrWithHeight es arr (sumHeight arr.toList)).2 = sumHeight (Pieces.apply es arr.toList) := by
  induction es generalizing arr with
  | nil => exact ⟨rfl, rfl⟩
  | cons e es ih =>
    cases e with
    | insert i p =>
      simp only [applyArrWithHeight]
      let arr' := if hi : i ≤ arr.size then arr.insertIdx i p hi else arr.push p
      have hlist : arr'.toList = Lists.insert arr.toList i p := by
        simp only [arr']
        by_cases hi : i ≤ arr.size
        · simp only [hi, dite_true, Array.toList_insertIdx]
          exact list_insertIdx_eq_insert arr.toList i p hi
        · simp only [hi, dite_false, Array.toList_push, Lists.insert_take_drop]
          have hge : arr.toList.length ≤ i := Nat.le_of_lt (Nat.lt_of_not_le hi)
          rw [List.take_of_length_le hge, List.drop_of_length_le hge]
      have hh : sumHeight arr.toList + p.height = sumHeight arr'.toList := by
        rw [hlist]; exact (insertWithHeight_ok arr.toList i p).2.2.symm
      change (applyArrWithHeight es arr' (sumHeight arr.toList + p.height)).1.toList =
          Pieces.apply es (Lists.insert arr.toList i p) ∧
        (applyArrWithHeight es arr' (sumHeight arr.toList + p.height)).2 =
          sumHeight (Pieces.apply es (Lists.insert arr.toList i p))
      rw [hh, ← hlist]
      exact ih arr'
    | delete i =>
      simp only [applyArrWithHeight]
      by_cases hi : i < arr.size
      · simp only [hi, dite_true]
        let arr' := arr.eraseIdx i hi
        have hlist : arr'.toList = Lists.remove arr.toList i := by
          simp only [arr', Array.toList_eraseIdx]
          exact list_eraseIdx_eq_remove arr.toList i
        have hget : (removeWithHeight arr.toList i).2 = (arr[i]'hi).height :=
          removeWithHeight_get arr.toList i hi
        have hh : Pixels.ofDevice ((sumHeight arr.toList).count - (arr[i]'hi).height.count) =
            sumHeight arr'.toList := by
          rw [hlist, ← hget]
          exact Pixels.ext (removeWithHeight_ok arr.toList i).2.2.symm
        change (applyArrWithHeight es arr' (Pixels.ofDevice ((sumHeight arr.toList).count - (arr[i]'hi).height.count))).1.toList =
            Pieces.apply es (Lists.remove arr.toList i) ∧
          (applyArrWithHeight es arr' (Pixels.ofDevice ((sumHeight arr.toList).count - (arr[i]'hi).height.count))).2 =
            sumHeight (Pieces.apply es (Lists.remove arr.toList i))
        rw [hh, ← hlist]
        exact ih arr'
      · simp only [hi, dite_false]
        have hrem : Lists.remove arr.toList i = arr.toList := by
          rw [← list_eraseIdx_eq_remove]
          exact List.eraseIdx_of_length_le (Nat.le_of_not_lt hi)
        change (applyArrWithHeight es arr (sumHeight arr.toList)).1.toList =
            Pieces.apply es (Lists.remove arr.toList i) ∧
          (applyArrWithHeight es arr (sumHeight arr.toList)).2 =
            sumHeight (Pieces.apply es (Lists.remove arr.toList i))
        rw [hrem]
        exact ih arr
    | update i pes =>
      simp only [applyArrWithHeight]
      by_cases hi : i < arr.size
      · simp only [hi, dite_true]
        let q := arr[i]'hi
        let q' := run Piece.edits pes q
        let arr' := arr.set i q' hi
        have hlist : arr'.toList = Lists.update (runs Piece.edits) arr.toList i pes := by
          simp only [arr', Array.toList_set]
          exact list_set_eq_update_pieces arr.toList i pes hi
        have hh : (if Piece.Edit.reads pes then sumHeight arr.toList
            else Pixels.ofDevice ((sumHeight arr.toList).count - q.height.count + q'.height.count)) =
            sumHeight arr'.toList := by
          rw [hlist]
          cases hr : Piece.Edit.reads pes with
          | true =>
            simp only [ite_true]
            exact (sumHeight_reads arr.toList i pes hr).symm
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            have hget := updateWithHeight_get arr.toList i pes hi
            have h1 : (updateWithHeight arr.toList i pes).2.1 = q.height := congrArg Prod.fst hget
            have h2 : (updateWithHeight arr.toList i pes).2.2 = q'.height := congrArg Prod.snd hget
            rw [← h1, ← h2]
            exact Pixels.ext (updateWithHeight_ok arr.toList i pes).2.2.symm
        change (applyArrWithHeight es arr' (if Piece.Edit.reads pes then sumHeight arr.toList
            else Pixels.ofDevice ((sumHeight arr.toList).count - q.height.count + q'.height.count))).1.toList =
            Pieces.apply es (Lists.update (runs Piece.edits) arr.toList i pes) ∧
          (applyArrWithHeight es arr' (if Piece.Edit.reads pes then sumHeight arr.toList
            else Pixels.ofDevice ((sumHeight arr.toList).count - q.height.count + q'.height.count))).2 =
            sumHeight (Pieces.apply es (Lists.update (runs Piece.edits) arr.toList i pes))
        rw [hh, ← hlist]
        exact ih arr'
      · simp only [hi, dite_false]
        have hupd : Lists.update (runs Piece.edits) arr.toList i pes = arr.toList :=
          Lists.update_past (ca := runs Piece.edits) arr.toList i (Nat.le_of_not_lt hi) pes
        change (applyArrWithHeight es arr (sumHeight arr.toList)).1.toList =
            Pieces.apply es (Lists.update (runs Piece.edits) arr.toList i pes) ∧
          (applyArrWithHeight es arr (sumHeight arr.toList)).2 =
            sumHeight (Pieces.apply es (Lists.update (runs Piece.edits) arr.toList i pes))
        rw [hupd]
        exact ih arr

/-- Apply piece edits with cached height: direct list walk for small batches
(≤ 4 edits), and array-backed O(N + |es|) for larger batches. -/
def applyFastWithHeight (es : List (Lists.Edit.of (runs Piece.edits))) (ps : List Piece) (h : Pixels) :
    List Piece × Pixels :=
  match es with
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => applyWithHeight es ps h
  | _ =>
    let r := applyArrWithHeight es ps.toArray h
    (r.1.toList, r.2)

theorem applyFastWithHeight_ok (es : List (Lists.Edit.of (runs Piece.edits))) (ps : List Piece) :
    (applyFastWithHeight es ps (sumHeight ps)).1 = Pieces.apply es ps ∧
      (applyFastWithHeight es ps (sumHeight ps)).2 = sumHeight (Pieces.apply es ps) := by
  unfold applyFastWithHeight
  split <;> first | exact applyWithHeight_ok _ ps | exact applyArrWithHeight_ok _ ps.toArray

/-! ## The page, kept -/

/-- The page of a model, laid out for a setting, with what the layout
keeps to lay out the next: by its type, what `paged` gives for that
setting and that model from nothing, plus its cached total height. -/
structure Kept (s : Setting) (m : Model) where
  made : List Piece × paged.Cache
  fresh : made = paged.f (s, m)
  totalHeight : Pixels
  height_eq : totalHeight = (⟨made.1⟩ : Page).height

namespace Kept

variable {s : Setting} {m : Model}

/-- A model's page, laid out from nothing. -/
def of (s : Setting) (m : Model) : Kept s m :=
  let made := paged.f (s, m)
  ⟨made, rfl, (⟨made.1⟩ : Page).height, rfl⟩

def pieces (k : Kept s m) : List Piece := k.made.1

/-- The page's total height, cached in O(1). -/
def height (k : Kept s m) : Pixels := k.totalHeight

theorem height_eq_page (k : Kept s m) : k.height = (⟨k.pieces⟩ : Page).height := k.height_eq

/-- The pieces kept are the document's parts, each as it's laid out from
nothing. -/
theorem pieces_eq (k : Kept s m) : k.pieces = Boxed.pieces s m.doc m.seen m.selection := by
  rw [pieces, k.fresh]
  exact paged_pieces s m

/-- The page after edits of the model, laid out for a setting that may be
another: what the layout's derivative makes of what was kept, which is
the page of the model the edits make. And the edits that take the pieces
kept to its own: which parts were laid out again, or read again, or came
or went. -/
def next (k : Kept s m) (s' : Setting) (es : List Model.Edit) : Kept s' (run Editor.edits es m) × Pieces.Edit :=
  let made := paged.df k.made.2 (s', es)
  let updated := applyFastWithHeight made.1 k.made.1 k.totalHeight
  have hupd : updated = applyFastWithHeight made.1 k.made.1 (sumHeight k.made.1) := by
    simp only [updated, k.height_eq]; rfl
  have hok := applyFastWithHeight_ok made.1 k.made.1
  (⟨(updated.1, made.2), by
    have hp : updated.1 = Pieces.apply made.1 k.made.1 := by rw [hupd]; exact hok.1
    rw [hp]
    have law := paged_ok (s, m) (s', es)
    rw [← k.fresh] at law
    exact law,
    updated.2, by
    rw [hupd]
    exact hok.2.trans (by rw [← hok.1]; rfl)⟩, made.1)

/-- The page after edits of the model. -/
def moved (k : Kept s m) (s' : Setting) (es : List Model.Edit) : Kept s' (run Editor.edits es m) := (k.next s' es).1

/-- The edits are the ones that make the page's pieces of the ones kept. -/
theorem next_pieces (k : Kept s m) (s' : Setting) (es : List Model.Edit) :
    (k.next s' es).1.pieces = Pieces.apply (k.next s' es).2 k.pieces := by
  simp only [next, pieces]
  have hupd : (applyFastWithHeight (paged.df k.made.2 (s', es)).1 k.made.1 k.totalHeight).1 =
      (applyFastWithHeight (paged.df k.made.2 (s', es)).1 k.made.1 (sumHeight k.made.1)).1 := by
    rw [k.height_eq]; rfl
  rw [hupd]
  exact (applyFastWithHeight_ok _ _).1

end Kept

end Progred.Boxed
