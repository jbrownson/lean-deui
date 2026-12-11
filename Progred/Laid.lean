import Progred.Page
import Progred.Editor

/-!
The page, kept: an incremental function of what it's laid out for and the
model, whose derivative lays out again what an edit changes and nothing
else, and is proved to give the page that laying everything out from
nothing gives (`paged_ok`, `paged_pieces`).

What's kept is in pieces the size of what can change alone. For each
value drawn, its form and its boxes (`Boxed.forms`, `boxes`): an edit
works out again the forms of the values it touches, and the boxes of
those whose form came out different and of the values they're in. For
each part of the document, what was chosen and where everything was
placed, and what's read of that for the selection (`laid`): a part is
laid out again when its boxes change, or what the page is laid out for
does, and read again when what of the selection is its own changes. A
part an edit doesn't touch is asked nothing but whether what it's drawn
with is as it was.

`Kept` is the page with what its layout keeps, of a type that says which
model and setting it's of: there's no making one that's of another.
-/

namespace Progred.Boxed

open Deui Deui.Boxes

/-! ## A part -/

/-- A tree of forms' boxes, kept at every node. A form that comes out as
it was changes nothing. -/
def boxes (l : Look) : Cached (runs (Tree.edits Form)) (runs (latest (Box Mark))) :=
  Tree.folded (boxed l) Form.same

theorem boxes_ok (l : Look) : (boxes l).ok := Tree.folded_ok _ _ Form.same_sound

/-- What `boxes` gives from nothing is the forms' boxes. -/
theorem boxes_of (l : Look) (t : Tree Form) : ((boxes l).f t).1 = boxOf l t := rfl

/-- A part's forms, with what of the selection is the part's own. -/
abbrev Drawn : EditStructure := prod (latest (Option Selection)) (runs (Tree.edits Form))

/-- A part laid out, as an incremental function of what the page is laid
out for, what of the selection is the part's, and its forms. Its edit is
the part laid out again, or none. Where no form changed and the setting
is as it was, nothing's chosen or placed: the part is read again for the
selection if that changed, and else nothing's done. At another density
every box is made again. It keeps the setting, the selection, the part
fitted, and what `boxes` keeps. -/
def laid : Cached (prod (latest Setting) Drawn) (runs (latest Piece)) where
  Cache := Setting × Option Selection × Fitted × Tree Form × Tree (Box Mark)
  f a :=
    let made := (boxes a.1.look).f a.2.2
    let fitted := Fitted.of a.1 made.1
    (Piece.of fitted a.2.1, (a.1, a.2.1, fitted, made.2))
  df k d :=
    let was : Setting := k.1
    let now : Setting := d.1
    let selected : Option Selection := k.2.1
    let selection : Option Selection := d.2.1
    if now.density = was.density then
      let made := (boxes was.look).df k.2.2.2 d.2.2
      if made.1.isEmpty && decide (now = was) then
        (if selection = selected then [] else [Piece.of k.2.2.1 selection], (now, selection, k.2.2.1, made.2))
      else
        let fitted := Fitted.of now (Tree.top made.2.2)
        ([Piece.of fitted selection], (now, selection, fitted, made.2))
    else
      let made := (boxes now.look).f (run (Tree.edits Form) d.2.2 k.2.2.2.1)
      let fitted := Fitted.of now made.1
      ([Piece.of fitted selection], (now, selection, fitted, made.2))

theorem laid_ok : laid.ok := by
  rintro ⟨(s : Setting), (sel : Option Selection), t⟩ ⟨(s' : Setting), (sel' : Option Selection), es⟩
  have unfolded : laid.df (s, sel, Fitted.of s (Tree.top (Tree.folds (boxed s.look) t)), t, Tree.folds (boxed s.look) t)
        (s', sel', es) =
      if s'.density = s.density then
        if ((boxes s.look).df (t, Tree.folds (boxed s.look) t) es).1.isEmpty && decide (s' = s) then
          ((if sel' = sel then [] else [Piece.of (Fitted.of s (Tree.top (Tree.folds (boxed s.look) t))) sel']),
            (s', sel', Fitted.of s (Tree.top (Tree.folds (boxed s.look) t)),
              ((boxes s.look).df (t, Tree.folds (boxed s.look) t) es).2))
        else
          ([Piece.of (Fitted.of s' (Tree.top ((boxes s.look).df (t, Tree.folds (boxed s.look) t) es).2.2)) sel'],
            (s', sel', Fitted.of s' (Tree.top ((boxes s.look).df (t, Tree.folds (boxed s.look) t) es).2.2),
              ((boxes s.look).df (t, Tree.folds (boxed s.look) t) es).2))
      else
        ([Piece.of (Fitted.of s' ((boxes s'.look).f (run (Tree.edits Form) es t)).1) sel'],
          (s', sel', Fitted.of s' ((boxes s'.look).f (run (Tree.edits Form) es t)).1,
            ((boxes s'.look).f (run (Tree.edits Form) es t)).2)) := rfl
  show (run (latest Piece)
      (laid.df (s, sel, Fitted.of s (Tree.top (Tree.folds (boxed s.look) t)), t, Tree.folds (boxed s.look) t)
        (s', sel', es)).1
      (Piece.of (Fitted.of s (Tree.top (Tree.folds (boxed s.look) t))) sel),
    (laid.df (s, sel, Fitted.of s (Tree.top (Tree.folds (boxed s.look) t)), t, Tree.folds (boxed s.look) t)
      (s', sel', es)).2) =
    (Piece.of (Fitted.of s' (Tree.top (Tree.folds (boxed s'.look) (run (Tree.edits Form) es t)))) sel',
      (s', sel', Fitted.of s' (Tree.top (Tree.folds (boxed s'.look) (run (Tree.edits Form) es t))),
        run (Tree.edits Form) es t, Tree.folds (boxed s'.look) (run (Tree.edits Form) es t)))
  rw [unfolded]
  by_cases hd : s'.density = s.density
  · have look : s'.look = s.look := by simp only [Setting.look, hd]
    have law := boxes_ok s.look t es
    have top : run (latest (Box Mark)) ((boxes s.look).df (t, Tree.folds (boxed s.look) t) es).1
        (Tree.top (Tree.folds (boxed s.look) t)) =
          Tree.top (Tree.folds (boxed s.look) (run (Tree.edits Form) es t)) := congrArg Prod.fst law
    have kept : ((boxes s.look).df (t, Tree.folds (boxed s.look) t) es).2 =
        (run (Tree.edits Form) es t, Tree.folds (boxed s.look) (run (Tree.edits Form) es t)) :=
      congrArg Prod.snd law
    rw [ite_eq_left hd, kept, look]
    by_cases quiet : (((boxes s.look).df (t, Tree.folds (boxed s.look) t) es).1.isEmpty && decide (s' = s)) = true
    · rw [ite_eq_left quiet]
      simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at quiet
      rw [quiet.1] at top
      have same : Tree.top (Tree.folds (boxed s.look) t) =
          Tree.top (Tree.folds (boxed s.look) (run (Tree.edits Form) es t)) := top
      rw [quiet.2, ← same]
      by_cases hs : sel' = sel
      · rw [ite_eq_left hs, hs]
        rfl
      · rw [ite_eq_right hs]
        rfl
    · rw [ite_eq_right quiet]
      rfl
  · rw [ite_eq_right hd]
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
def piece : Cached (prod Context (runs Display.Entry.edits)) (runs (latest Piece)) :=
  compose (Cached.aside formed) laid

theorem piece_ok : piece.ok := compose_ok _ _ (Cached.aside_ok _ formed_ok) laid_ok

/-- What `piece` gives from nothing is the part's boxes fitted, read for
the selection if it's in the part. -/
theorem piece_of (s : Setting) (selection : Option Selection) (seen : Display.Seen) (cells : Derived.Cells)
    (e : Display.Entry) :
    (piece.f ((s, selection, (seen, cells)), e)).1 =
      Piece.of (Fitted.of s (part s.look seen cells e)) (selection.filter (Derived.within e)) := by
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

/-- The page's pieces, each edited by being laid out again. -/
abbrev Pieces : EditStructure := runs (Lists.editStructure (runs (latest Piece)))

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
theorem paged_pieces (s : Setting) (m : Model) : (paged.f (s, m)).1 = pieces s m.doc m.seen m.selection := rfl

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
  rfl

/-- The page after edits of the model, laid out for a setting that may be
another: what the layout's derivative makes of what was kept, which is
the page of the model the edits make. -/
def moved (k : Kept s m) (s' : Setting) (es : List Model.Edit) : Kept s' (run Editor.edits es m) :=
  let made := paged.df k.made.2 (s', es)
  ⟨(Pieces.apply made.1 k.made.1, made.2), by
    have law := paged_ok (s, m) (s', es)
    rw [← k.fresh] at law
    exact law⟩

end Kept

end Progred.Boxed
