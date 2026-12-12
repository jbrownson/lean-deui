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

/-- A part's boxes fitted to a room and a ribbon, value by value, kept:
each value's own boxes, what it chose and where it was put
(`Deui/Nested.lean`). A form that comes out as it was changes nothing. -/
def fit (l : Look) : Cached (prod (latest (Pixels × Pixels)) (runs (Tree.edits Form))) (runs (latest (Fitted))) :=
  fitted (boxed l) Form.same give

theorem fit_ok (l : Look) : (fit l).ok := fitted_ok _ _ _ Form.same_sound

/-- What `fit` gives from nothing is the forms' boxes, whole, chosen and
placed. -/
theorem fit_of (l : Look) (room ribbon : Pixels) (t : Tree Form) :
    ((fit l).f ((room, ribbon), t)).1 = Laid.of give (boxed l) t room ribbon :=
  fitted_of (boxed_plain l) Form.same give room ribbon t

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
selection if that changed, and else nothing's done. At another density
every box is made again. -/
def laid : Cached (prod (latest Setting) Drawn) (runs Piece.edits) where
  Cache := KeptPart
  f a := laidOf a.1 a.2.1 a.2.2
  df k d :=
    let was : Setting := k.1
    let now : Setting := d.1
    let selection : Option Selection := d.2.1
    if now.density = was.density then
      laidNext now k.2.1 selection k.2.2.1 ((fit was.look).df k.2.2.2 ((now.room, now.ribbon), d.2.2))
    else
      let made := laidOf now selection (run (Tree.edits Form) d.2.2 k.2.2.2.2.1)
      ([.laid made.1], made.2)

theorem laid_ok : laid.ok := by
  rintro ⟨(s : Setting), (sel : Option Selection), t⟩ ⟨(s' : Setting), (sel' : Option Selection), es⟩
  show (run Piece.edits (laid.df (laidOf s sel t).2 (s', sel', es)).1 (laidOf s sel t).1,
      (laid.df (laidOf s sel t).2 (s', sel', es)).2) = laidOf s' sel' (run (Tree.edits Form) es t)
  by_cases hd : s'.density = s.density
  · have look : s'.look = s.look := by simp only [Setting.look, hd]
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

/-- What every part is laid out under: what the page is laid out for, the
selection, and what every part is drawn under. -/
abbrev Context : EditStructure := prod (latest Setting) Read

/-- A part laid out: its forms, laid out. -/
def piece : Cached (prod Context (runs Display.Entry.edits)) (runs Piece.edits) :=
  compose (Cached.aside formed) laid

theorem piece_ok : piece.ok := compose_ok _ _ (Cached.aside_ok _ formed_ok) laid_ok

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

/-- The page laid out, as an incremental function of what it's laid out
for and the model: each part is given the edits, and makes of them what
it's sensitive to. -/
def paged : Cached (prod (latest Setting) (runs Editor.edits)) Pieces :=
  compose (cached source) (Lists.mapUnder piece idle quiet)

theorem paged_ok : paged.ok :=
  compose_ok _ _ (cached_ok _ source_ok)
    (Lists.mapUnder_ok piece idle quiet piece_ok (fun _ => rfl)
      (fun c d h x => by
        obtain ⟨s, sel, seen, cells⟩ := c
        obtain ⟨s', sel', seen', ces⟩ := d
        simp only [quiet, Editor.quiet, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
        obtain ⟨⟨hs, hsel⟩, hseen, hc⟩ := h
        have e := Display.eq_of_still seen seen' hseen
        subst hc
        subst hs
        subst hsel
        show piece.f ((s', sel', (seen', cells)), x) = piece.f ((s', sel', (seen, cells)), x)
        rw [e]))

/-- What the layout gives from nothing is the document's parts, each laid
out from nothing. -/
theorem paged_pieces (s : Setting) (m : Model) : (paged.f (s, m)).1 = pieces s m.doc m.seen m.selection := by
  show (Display.entries m.doc.root).map (fun e => (piece.f ((s, m.selection, (m.seen, m.doc.cells)), e)).1) = _
  exact List.map_congr_left fun e _ => piece_of s m.selection m.seen m.doc.cells e

/-! ## The page, kept -/

/-- The page of a model, laid out for a setting, with what the layout
keeps to lay out the next: by its type, what `paged` gives for that
setting and that model from nothing. -/
structure Kept (s : Setting) (m : Model) where
  made : List Piece × paged.Cache
  fresh : made = paged.f (s, m)

namespace Kept

variable {s : Setting} {m : Model}

/-- A model's page, laid out from nothing. -/
def of (s : Setting) (m : Model) : Kept s m := ⟨paged.f (s, m), rfl⟩

def pieces (k : Kept s m) : List Piece := k.made.1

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
  (⟨(Pieces.apply made.1 k.made.1, made.2), by
    have law := paged_ok (s, m) (s', es)
    rw [← k.fresh] at law
    exact law⟩, made.1)

/-- The page after edits of the model. -/
def moved (k : Kept s m) (s' : Setting) (es : List Model.Edit) : Kept s' (run Editor.edits es m) := (k.next s' es).1

/-- The edits are the ones that make the page's pieces of the ones kept. -/
theorem next_pieces (k : Kept s m) (s' : Setting) (es : List Model.Edit) :
    (k.next s' es).1.pieces = Pieces.apply (k.next s' es).2 k.pieces := rfl

end Kept

end Progred.Boxed
