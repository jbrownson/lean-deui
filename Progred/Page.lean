import Progred.Boxed
import Progred.Colors
import Progred.Model
import Deui.Stops
import Deui.Placed
import Deui.Read

/-!
The page: the document's parts, each laid out on its own for the room
there is, one under another. A part's layout is a function of the part,
of what the page is laid out for, and of what of the selection is the
part's own, and of no other part: an edit in one part lays that part out
again, and moves the ones under it.

What's read of the page is read of its pieces, and of a piece value by
value: where the selection's mark is among a piece's marks is found by
going only into the values it may be in (`Scope`), and its room by that
position. The keys, the pointer and what's drawn look at the pieces they
concern and no others.

What's here is the page from nothing. `Progred/Laid.lean` keeps it
between events.
-/

namespace Progred.Boxed

open Deui Deui.Boxes

/-- What a page is laid out for: the window's density, which every length
is scaled by, the room across, and the ribbon. -/
structure Setting where
  density : Density
  room : Pixels
  ribbon : Pixels
  deriving DecidableEq

def Setting.look (s : Setting) : Look := { density := s.density, color := Editor.color }

/-! ## What's noted of marks -/

/-- What's noted of some marks, to know without looking whether one
looked for may be among them. -/
structure Scope where
  /-- What every one's path starts with: none where there are no marks. -/
  under : Option Path
  /-- Whether any is a place Tab stops at. -/
  tab : Bool
  deriving DecidableEq, Inhabited

/-- What two paths both start with. -/
def shared : Path → Path → Path
  | a :: as, b :: bs => if a = b then a :: shared as bs else []
  | _, _ => []

theorem shared_left : ∀ a b : Path, shared a b <+: a
  | [], _ => by simp [shared]
  | _ :: _, [] => by simp [shared]
  | a :: as, b :: bs => by
    simp only [shared]
    split
    · exact (List.prefix_cons_inj a).mpr (shared_left as bs)
    · exact List.nil_prefix

theorem shared_right : ∀ a b : Path, shared a b <+: b
  | [], _ => by simp [shared]
  | _ :: _, [] => by simp [shared]
  | a :: as, b :: bs => by
    simp only [shared]
    split
    · next same => rw [same]; exact (List.prefix_cons_inj b).mpr (shared_right as bs)
    · exact List.nil_prefix

/-- Whether a mark is a place Tab stops at. -/
def tabStop (m : Mark) : Bool := m.stop?.any fun o => Model.isTabStop o.kind

/-- A mark's path: its occurrence's, or its text's. -/
def _root_.Progred.Mark.path : Mark → Path
  | .occ o _ => o.path
  | .text path => path

instance : Notes Mark Scope where
  note m := ⟨some m.path, tabStop m⟩
  join a b :=
    ⟨match a.under, b.under with
      | some x, some y => some (shared x y)
      | some x, none => some x
      | none, y => y,
     a.tab || b.tab⟩
  none := ⟨none, false⟩

/-- Whether a mark at a path may be among what a scope is of. -/
def Scope.holds (path : Path) (s : Scope) : Bool := s.under.any (·.isPrefixOf path)

/-- A mark at a path isn't among marks whose scope doesn't hold it. -/
theorem holds_skips (path : Path) (pred : Mark → Bool) (at_ : ∀ m, pred m = true → m.path = path) :
    Skips pred (Scope.holds path) where
  note m none := by
    cases h : pred m with
    | false => rfl
    | true =>
      have : (Notes.note m : Scope) = ⟨some path, tabStop m⟩ := by rw [← at_ m h]; rfl
      rw [this] at none
      simp only [Scope.holds, Option.any_some] at none
      rw [List.isPrefixOf_iff_prefix.mpr (List.prefix_refl path)] at none
      cases none
  join a b none := by
    have left : ∀ x y : Path, (shared x y).isPrefixOf path = false → x.isPrefixOf path = false := by
      intro x y h
      cases hx : x.isPrefixOf path with
      | false => rfl
      | true =>
        have := (shared_left x y).trans (List.isPrefixOf_iff_prefix.mp hx)
        rw [List.isPrefixOf_iff_prefix.mpr this] at h
        cases h
    have right : ∀ x y : Path, (shared x y).isPrefixOf path = false → y.isPrefixOf path = false := by
      intro x y h
      cases hy : y.isPrefixOf path with
      | false => rfl
      | true =>
        have := (shared_right x y).trans (List.isPrefixOf_iff_prefix.mp hy)
        rw [List.isPrefixOf_iff_prefix.mpr this] at h
        cases h
    obtain ⟨_ | x, ta⟩ := a <;> obtain ⟨_ | y, tb⟩ := b <;>
      simp only [Scope.holds, Notes.join, Option.any_some, Option.any_none] at none ⊢
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, none⟩
    · exact ⟨none, trivial⟩
    · exact ⟨left x y none, right x y none⟩

/-- No place Tab stops at is among marks whose scope says there's none. -/
theorem tab_skips : Skips tabStop Scope.tab where
  note m none := none
  join a b none := by simpa [Notes.join] using none

/-! ## A part, fitted -/

/-- A part's boxes fitted to the room there is: with their choices made,
the room they ask for, they placed, and what each value chose, which is
what's read of the part goes through. -/
abbrev Fitted : Type := Laid Mark Scope

/-- The room a part is placed in: the room it asks for, or all the room
across where it asks for less: a place between two parts is found right
across the page. -/
def give (room : Pixels) (extent : Extent) : Extent := { extent with width := max extent.width room }

/-- A part's boxes, made of its forms, chosen whole for the room across
and the ribbon, and placed in the room they're given (`give`). -/
def Fitted.of (s : Setting) (t : Tree Form) : Fitted := Laid.of give (boxed s.look) t s.room s.ribbon

/-- The occurrences the keys stop at, in the order the boxes are in. -/
def Fitted.occs (f : Fitted) : List Occ := f.chosen.marks.filterMap (·.stop?)

/-- A mark's position among a part's marks, the first that `pred`
accepts, all of which are at `path`: found by going only into the values
whose marks' paths `path` may be among. -/
def Fitted.find (f : Fitted) (path : Path) (pred : Mark → Bool) : Option Nat :=
  (f.chose.first pred (Scope.holds path) 0).map (·.1)

/-- Where the mark at a position among a part's marks is drawn: the left
end of its room's baseline from the left end of the part's, and the
room. -/
def Fitted.roomAt (f : Fitted) (i : Nat) : Option (Point × Extent) := (f.placed.roomAt i).map (·.2)

/-- A part of the document, laid out, with what's read of it for the
selection. -/
structure Piece where
  fitted : Fitted
  /-- What of the selection is this part's own: the selection, if it's
  in the part (`Derived.within`). -/
  selection : Option Selection
  /-- Where among the part's marks the selection's is, if it's drawn in
  the part: the first of the occurrences the keys stop at that it
  selects. -/
  at_ : Option Nat
  /-- Where the selection is drawn in it: the left end of its room's
  baseline from the left end of the part's, and the room. -/
  room : Option (Point × Extent)

/-- Whether an occurrence is what's selected, by a selection if there's
one. -/
def selects (selection : Option Selection) (o : Occ) : Bool := selection.any fun sel => Model.isSelected sel o

/-- Whether a mark is a stop that a selection selects. -/
def selected (sel : Selection) (m : Mark) : Bool := m.stop?.any (Model.isSelected sel)

/-- A part fitted, read for what of the selection is its own. With none,
nothing's looked for. -/
def Piece.of (fitted : Fitted) (selection : Option Selection) : Piece :=
  let at_ := selection.bind fun sel => fitted.find sel.path (selected sel)
  ⟨fitted, selection, at_, at_.bind fitted.roomAt⟩

/-- How a part laid out changes: it's laid out again, or only read again
for the selection, its boxes as they were. An edit says which, so what's
made of a part's boxes needn't ask whether they changed. -/
inductive Piece.Edit where
  | laid (p : Piece)
  | read (selection : Option Selection)

def Piece.Edit.apply : Piece.Edit → Piece → Piece
  | .laid p, _ => p
  | .read selection, p => Piece.of p.fitted selection

abbrev Piece.edits : EditStructure := ⟨Piece, Piece.Edit, Piece.Edit.apply⟩

/-- Whether a part's edits leave its boxes as they were. -/
def Piece.Edit.reads : List Piece.Edit → Bool
  | [] => true
  | .read _ :: es => reads es
  | .laid _ :: _ => false

/-- A part only read again has the boxes it had. -/
theorem Piece.Edit.reads_fitted : ∀ (es : List Piece.Edit) (p : Piece), reads es = true →
    (run Piece.edits es p).fitted = p.fitted
  | [], _, _ => rfl
  | .read selection :: es, p, h => reads_fitted es (Piece.of p.fitted selection) h
  | .laid _ :: _, _, h => by cases h

/-! ### Laws: what's found value by value is what the whole part has -/

/-- What a part is fitted as keeps its marks truly: what's read of it
value by value is read of its boxes chosen whole, and of them placed. -/
theorem Fitted.of_true (s : Setting) (t : Tree Form) :
    (Fitted.of s t).chose.Reads ∧ (Tree.top (Fitted.of s t).chose).full = (Fitted.of s t).chosen ∧
      (Fitted.of s t).placed.sound = true ∧ (Fitted.of s t).placed.rooms.map (·.1) = (Fitted.of s t).chosen.marks :=
  Laid.of_reads (boxed_plain s.look) give t s.room s.ribbon

/-- A mark found value by value is the first of the part's marks, whole,
that `pred` accepts. -/
theorem Fitted.find_of (s : Setting) (t : Tree Form) (path : Path) (pred : Mark → Bool)
    (at_ : ∀ m, pred m = true → m.path = path) :
    (Fitted.of s t).find path pred = (Fitted.of s t).chosen.marks.findIdx? pred := by
  obtain ⟨reads, full, _, _⟩ := Fitted.of_true s t
  simp only [Fitted.find]
  rw [Chose.first_marks (holds_skips path pred at_) _ reads 0, full, firstFrom_findIdx]
  simp

/-- The room found by a mark's position is the one the part's marks,
placed, have there. -/
theorem Fitted.roomAt_of (s : Setting) (t : Tree Form) (i : Nat) :
    (Fitted.of s t).roomAt i = ((Fitted.of s t).placed.rooms[i]?).map (·.2) := by
  simp only [Fitted.roomAt]
  rw [Placed.roomAt_rooms i _ (Fitted.of_true s t).2.2.1]

theorem selected_at (sel : Selection) (m : Mark) (h : selected sel m = true) : m.path = sel.path := by
  cases m with
  | occ o stop =>
    cases stop with
    | false => simp [selected, Mark.stop?] at h
    | true =>
      simp only [selected, Mark.stop?, Option.any_some, Model.isSelected, Bool.and_eq_true] at h
      exact eq_of_beq h.1
  | text path => simp [selected, Mark.stop?] at h

theorem isText_at (path : Path) (m : Mark) (h : Mark.isText path m = true) : m.path = path := by
  cases m with
  | occ o stop => simp [Mark.isText] at h
  | text p => exact eq_of_beq h

/-- The selection is drawn in a part when one of the occurrences the
keys stop at in it, whole, is what it selects. -/
theorem Piece.of_drawn (s : Setting) (t : Tree Form) (selection : Option Selection) :
    (Piece.of (Fitted.of s t) selection).at_.isSome =
      selection.any fun sel => (Fitted.of s t).occs.any (Model.isSelected sel) := by
  cases selection with
  | none => rfl
  | some sel =>
    simp only [Piece.of, Option.bind_some, Option.any_some, Fitted.find_of s t sel.path (selected sel) (selected_at sel),
      Fitted.occs, List.findIdx?_isSome, List.any_filterMap]
    rfl

/-- Where the selection is drawn in a part is the room of the first of
the part's marks, placed whole, that's a stop it selects. -/
theorem Piece.of_room (s : Setting) (t : Tree Form) (selection : Option Selection) :
    (Piece.of (Fitted.of s t) selection).room =
      selection.bind fun sel =>
        (Fitted.of s t).placed.rooms.findSome? fun x => if selected sel x.1 then some x.2 else none := by
  cases selection with
  | none => rfl
  | some sel =>
    simp only [Piece.of, Option.bind_some, Fitted.find_of s t sel.path (selected sel) (selected_at sel)]
    rw [← findIdx_with, (Fitted.of_true s t).2.2.2]
    congr 1
    funext i
    exact Fitted.roomAt_of s t i

/-- The first place Tab stops at from a position on, found value by
value, is the first the part's marks have, whole; and the last before a
position, the last. -/
theorem Fitted.tab_of (s : Setting) (t : Tree Form) (i : Nat) :
    (Fitted.of s t).chose.first tabStop Scope.tab i = firstFrom tabStop (Fitted.of s t).chosen.marks 0 i ∧
      (Fitted.of s t).chose.last tabStop Scope.tab i = lastBefore tabStop (Fitted.of s t).chosen.marks 0 i := by
  obtain ⟨reads, full, _, _⟩ := Fitted.of_true s t
  exact ⟨by rw [Chose.first_marks tab_skips _ reads i, full], by rw [Chose.last_marks tab_skips _ reads i, full]⟩

namespace Piece

/-- Whether an occurrence is what's selected, as this part has it. -/
def isSelected (p : Piece) (o : Occ) : Bool := selects p.selection o

def height (p : Piece) : Pixels := p.fitted.extent.height

/-- Whether the selection is drawn in it. -/
def drawn (p : Piece) : Bool := p.at_.isSome

/-- The stops the arrow keys go through in it, by line from the top,
each line in reading order and none empty: each place that draws
something of its own, and what's selected whatever it is, so the arrows
go on from it. It's read of the whole part, when an arrow key asks. -/
def lines (p : Piece) : List (List Occ) :=
  (p.fitted.chosen.stops fun mark => mark.stop?.filter fun o => Model.isPlace o.kind || selects p.selection o).flat

/-- Where among the part's marks the last the selection selects is. -/
def lastAt (p : Piece) : Option Nat :=
  p.selection.bind fun sel =>
    (p.fitted.chose.last (selected sel) (Scope.holds sel.path) (Tree.top p.fitted.chose).marks).map (·.1)

/-- The first place Tab stops at, among the part's marks from a position
on. -/
def tabFrom (p : Piece) (from_ : Nat) : Option Occ :=
  (p.fitted.chose.first tabStop Scope.tab from_).bind (·.2.stop?)

/-- The last place Tab stops at, among the part's marks before a
position. -/
def tabBefore (p : Piece) (before : Nat) : Option Occ :=
  (p.fitted.chose.last tabStop Scope.tab before).bind (·.2.stop?)

/-- How many marks the part has. -/
def marks (p : Piece) : Nat := (Tree.top p.fitted.chose).marks

end Piece

/-- A document's parts laid out, from nothing: each drawn with what of
the editor's state is drawn, and read for the selection if it's in the
part. -/
def pieces (s : Setting) (d : Document) (seen : Display.Seen) (selection : Option Selection) : List Piece :=
  (Display.entries d.root).map fun e =>
    Piece.of (Fitted.of s (partForms seen d.cells e)) (selection.filter (Derived.within e))

/-- A page: its parts laid out, one under another from its top. -/
structure Page where
  pieces : List Piece

namespace Page

def height (p : Page) : Pixels := p.pieces.foldl (fun h piece => h + piece.height) 0

/-- Each piece with where the left end of its baseline is, from the top
left of the first: as far down as the pieces above it are high, and its
own ascent. -/
def placedFrom (top : Offset) : List Piece → List (Point × Piece)
  | [] => []
  | p :: ps => (⟨0, top + (p.fitted.extent.ascent : Offset)⟩, p) :: placedFrom (top + (p.height : Offset)) ps

/-- The page's pieces, each with where it is from the page's top left. -/
def placed (p : Page) : List (Point × Piece) := placedFrom 0 p.pieces

/-- The pieces that show between two heights down the page, each with
where it is. -/
def between (p : Page) (top bottom : Offset) : List (Point × Piece) :=
  p.placed.filter fun (at_, piece) =>
    (at_.y - (piece.fitted.extent.ascent : Offset)).count < bottom.count &&
      top.count < (at_.y + (piece.fitted.extent.descent : Offset)).count

/-- The piece a point of the page is in, with where it is: a piece has
all the page's width, from its top down to the next one's. -/
def pieceAt (p : Page) (at_ : Point) : Option (Point × Piece) :=
  p.placed.find? fun (origin, piece) =>
    (origin.y - (piece.fitted.extent.ascent : Offset)).count ≤ at_.y.count &&
      at_.y.count < (origin.y + (piece.fitted.extent.descent : Offset)).count

/-- Whether the selection is drawn. -/
def drawn (p : Page) : Bool := p.pieces.any (·.drawn)

/-- Where the selection is drawn, if it is: its room in the first piece
it's drawn in, from the page's top left. -/
def selectedRoom (p : Page) : Option (Point × Extent) :=
  p.placed.findSome? fun (origin, piece) => piece.room.map fun (at_, room) => (at_ + origin, room)

/-- Where the text of the line at a path is drawn, in a piece: the left
end of its baseline, and its room. -/
def textIn (piece : Piece) (path : Path) : Option (Point × Extent) :=
  (piece.fitted.find path (Mark.isText path)).bind piece.fitted.roomAt

/-- Where the text of the line that's selected is drawn, from the page's
top left: it's looked for in the pieces the selection is in. -/
def selectedText (p : Page) (path : Path) : Option (Point × Extent) :=
  p.placed.findSome? fun (origin, piece) =>
    if piece.selection.isSome then (textIn piece path).map fun (at_, room) => (at_ + origin, room) else none

end Page

end Progred.Boxed
