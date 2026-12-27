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

/-- A pair stacks when its page has less than 600 logical units between margins. -/
def Setting.sideBySide (s : Setting) : Bool := decide (s.density.px 600 ≤ s.room)

def Setting.look (s : Setting) : Look :=
  { density := s.density, color := Editor.color, sideBySide := s.sideBySide }

/-! ## What's noted of marks -/

/-- What's noted of some marks, to know without looking whether one
looked for may be among them. -/
structure Scope where
  /-- The common prefix of the paths, ignoring marks without a path. -/
  under : Option Path
  /-- Whether any is a place Tab stops at. -/
  tab : Bool
  /-- Whether a scroll can move a pane within this part. -/
  panes : Bool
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

/-- Only occurrences and text have a single document path. -/
def _root_.Progred.Mark.path? : Mark → Option Path
  | .occ o _ => some o.path
  | .text path => some path
  | .target _ | .drawing _ | .textLink _ | .pane | .paneBody => none

/-- Whether an occurrence is what's selected, by a selection if there's
one. -/
def selects (selection : Option Selection) (o : Occ) : Bool := selection.any fun sel => Model.isSelected sel o

/-- A mark the arrows visit. A selection may need an extra stop. -/
def arrowStop (selection : Option Selection) (mark : Mark) : Option Occ :=
  mark.stop?.filter fun o => Model.isPlace o.kind || selects selection o

instance : Notes Mark Scope where
  Stop := Occ
  stopOf := arrowStop none
  note m := ⟨m.path?, tabStop m, m == .pane⟩
  join a b :=
    ⟨match a.under, b.under with
      | some x, some y => some (shared x y)
      | some x, none => some x
      | none, y => y,
     a.tab || b.tab, a.panes || b.panes⟩
  none := ⟨none, false, false⟩

/-- Whether a mark at a path may be among what a scope is of. -/
def Scope.holds (path : Path) (s : Scope) : Bool := s.under.any (·.isPrefixOf path)

/-- A mark at a path isn't among marks whose scope doesn't hold it. -/
theorem holds_skips (path : Path) (pred : Mark → Bool) (at_ : ∀ m, pred m = true → m.path? = some path) :
    Skips pred (Scope.holds path) where
  note m none := by
    cases h : pred m with
    | false => rfl
    | true =>
      have : (Notes.note m : Scope) = ⟨some path, tabStop m, m == .pane⟩ := by
        simp only [Notes.note, at_ m h]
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
    obtain ⟨_ | x, ta, pa⟩ := a <;> obtain ⟨_ | y, tb, pb⟩ := b <;>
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

/-- Each place that draws something of its own, and what's selected
whatever it is, so the arrows can go on from it. -/
def Fitted.lines (f : Fitted) (selection : Option Selection) : List (List Occ) :=
  (f.chosen.stops (arrowStop selection)).flat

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
  | .read selection :: es, p, h => reads_fitted es (apply (.read selection) p) h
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
    (at_ : ∀ m, pred m = true → m.path? = some path) :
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

theorem selected_at (sel : Selection) (m : Mark) (h : selected sel m = true) : m.path? = some sel.path := by
  cases m with
  | occ o stop =>
    cases stop with
    | false => simp [selected, Mark.stop?] at h
    | true =>
      simp only [selected, Mark.stop?, Option.any_some, Model.isSelected, Bool.and_eq_true] at h
      exact congrArg some (eq_of_beq h.1)
  | text path => simp [selected, Mark.stop?] at h
  | target _ | drawing _ | textLink _ | pane | paneBody => simp [selected, Mark.stop?] at h

theorem isText_at (path : Path) (m : Mark) (h : Mark.isText path m = true) : m.path? = some path := by
  cases m with
  | occ o stop => simp [Mark.isText] at h
  | text p => exact congrArg some (eq_of_beq h)
  | target _ | drawing _ | textLink _ | pane | paneBody => simp [Mark.isText] at h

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

/-- At an edge the selection is already among the ordinary places.
A field end or an insertion may need a stop of its own. -/
def stops (p : Piece) : Lines Occ :=
  match p.selection with
  | none | some { stage := .edge, .. } => p.fitted.stops
  | some sel => p.fitted.chosen.stops (arrowStop (some sel))

def lines (p : Piece) : List (List Occ) := p.stops.flat

/-- The lines the arrows use, even after reading the same boxes for a
different selection, are the lines of all the places and what's selected
as read from the whole part. -/
theorem lines_eq (p : Piece) : p.lines = p.fitted.lines p.selection := by
  unfold lines stops
  cases p.selection with
  | none => exact congrArg Lines.flat p.fitted.stops_eq
  | some sel =>
    cases sel with
    | mk path stage editing anchor =>
      cases stage with
      | pending | label => rfl
      | edge =>
        refine (show p.fitted.stops.flat = p.fitted.lines none from congrArg Lines.flat p.fitted.stops_eq).trans ?_
        unfold Fitted.lines arrowStop
        congr 2
        funext mark
        congr 1
        funext o
        cases h : o.kind <;> simp [selects, Model.isSelected, Model.isPlace, h] <;> rfl

/-- How many marks the part has. -/
def marks (p : Piece) : Nat := (Tree.top p.fitted.chose).marks

/-- A projection can draw the same place more than once. A selection
always lands on its first drawing. Count just that drawing, in both
directions, so that advancing cannot send the caret back to an earlier
place. An entry point creates a new path when selected. -/
def seek (p : Piece) (forward : Bool) (boundary : Nat) : Option Occ :=
  let found := if forward then p.fitted.chose.first tabStop Scope.tab boundary
    else p.fitted.chose.last tabStop Scope.tab boundary
  match found with
  | none => none
  | some (i, mark) =>
    if _h : (if forward then boundary ≤ i ∧ i < p.marks else i < boundary) then
      match mark.stop? with
      | none => none
      | some o =>
        match Model.selectionOf o with
        | none => some o
        | some sel =>
          if p.fitted.find sel.path (selected sel) = some i then some o
          else p.seek forward (if forward then i + 1 else i)
    else none
termination_by if forward then p.marks - boundary else boundary
decreasing_by cases forward <;> simp_all <;> omega

/-- For an ordinary Tab stop, where the new selection is drawn in this
layout is on the requested side of the boundary, even with repeated
fields. Entry points have no selection until a new path is made. -/
theorem seek_progress (p : Piece) (forward : Bool) (boundary : Nat) (o : Occ) (sel : Selection)
    (found : p.seek forward boundary = some o) (atSel : Model.selectionOf o = some sel) :
    ∃ i, (Piece.of p.fitted (some sel)).at_ = some i ∧
      (if forward then boundary ≤ i else i < boundary) := by
  fun_induction seek p forward boundary <;> simp_all
  · cases forward <;> simp_all [Piece.of]
  · rename_i ih
    obtain ⟨i, hi, h⟩ := ih
    refine ⟨i, hi, ?_⟩
    cases forward <;> simp_all <;> omega

/-- When the nearest Tab stop in the flat list is the first drawing of
its selection, the search through the tree returns exactly that stop. -/
theorem seek_nearest (s : Setting) (t : Tree Form) (current : Option Selection)
    (forward : Bool) (boundary i : Nat) (mark : Mark) (o : Occ)
    (hit : (if forward then firstFrom tabStop (Fitted.of s t).chosen.marks 0 boundary
      else lastBefore tabStop (Fitted.of s t).chosen.marks 0 boundary) = some (i, mark))
    (stop : mark.stop? = some o)
    (first : ∀ sel, Model.selectionOf o = some sel →
      (Fitted.of s t).chosen.marks.findIdx? (selected sel) = some i) :
    (Piece.of (Fitted.of s t) current).seek forward boundary = some o := by
  have bounds : ∀ (ms : List Mark) (pos : Nat),
      (if forward then firstFrom tabStop ms pos boundary else lastBefore tabStop ms pos boundary) =
        some (i, mark) →
      (if forward then boundary ≤ i ∧ i < pos + ms.length else i < boundary) := by
    intro ms
    induction ms with
    | nil => cases forward <;> simp [firstFrom, lastBefore]
    | cons m rest ih =>
      intro pos
      cases forward <;> simp only [Bool.false_eq_true, ite_false, ite_true, firstFrom, lastBefore,
        List.length_cons] at ih ⊢
      · split
        · next val hv => intro he; exact ih _ (hv.trans he)
        · split <;> simp_all <;> omega
      · split
        · simp_all; omega
        · intro h; have := ih _ h; omega
  have count : (Piece.of (Fitted.of s t) current).marks = (Fitted.of s t).chosen.marks.length := by
    obtain ⟨reads, full, _⟩ := Fitted.of_true s t
    exact (Chose.Reads.count _ reads).trans (by rw [full])
  have range := bounds _ _ hit
  simp only [Nat.zero_add] at range
  rw [seek]
  simp only [Piece.of, (Fitted.tab_of s t boundary).1, (Fitted.tab_of s t boundary).2, hit]
  simp only [Piece.of] at count
  simp only [count, range, dite_true, stop]
  cases ho : Model.selectionOf o with
  | none => rfl
  | some sel => simp only [Fitted.find_of s t sel.path (selected sel) (selected_at sel), first _ ho, ite_true]

end Piece

/-- A document's parts laid out, from nothing: each drawn with what of
the editor's state is drawn, and read for the selection if it's in the
part. -/
def pieces (s : Setting) (d : Document) (seen : Display.Seen) (selection : Option Selection) : List Piece :=
  (Display.viewEntries d seen.extraLib.val selection seen.focus).map fun e =>
    Piece.of (Fitted.of s (partForms seen d.cells e)) (selection.filter (Derived.within e))

/-- A page: its parts laid out, one under another from its top. -/
structure Page where
  pieces : List Piece

namespace Page

/-- How far the widest part extends, including unbreakable expressions. -/
def width (p : Page) : Pixels := p.pieces.foldl (fun n piece => max n piece.fitted.extent.width) 0

def height (p : Page) : Pixels := p.pieces.foldl (fun h piece => h + piece.height) 0

/-- Each piece with where the left end of its baseline is, from the top
left of the first: as far down as the pieces above it are high, and its
own ascent. -/
def placedFrom (top : Offset) : List Piece → List (Point × Piece)
  | [] => []
  | p :: ps => (⟨0, top + (p.fitted.extent.ascent : Offset)⟩, p) :: placedFrom (top + (p.height : Offset)) ps

/-- The page's pieces, each with where it is from the page's top left. -/
def placed (p : Page) : List (Point × Piece) := placedFrom 0 p.pieces

/-- The pieces that show between `top` and `bottom`, walking directly from
`cur` and stopping as soon as `cur` reaches `bottom` (no intermediate list
allocation and O(1) early exit past the viewport). -/
def betweenFrom (top bottom cur : Offset) : List Piece → List (Point × Piece)
  | [] => []
  | p :: ps =>
    if bottom.count ≤ cur.count then []
    else
      let next : Offset := cur + (p.height : Offset)
      let rest := betweenFrom top bottom next ps
      if top.count < next.count then (⟨0, cur + (p.fitted.extent.ascent : Offset)⟩, p) :: rest
      else rest

/-- The pieces that show between two heights down the page, each with
where it is. -/
def between (p : Page) (top bottom : Offset) : List (Point × Piece) :=
  betweenFrom top bottom 0 p.pieces

/-- The piece at `at_`, walking directly from `cur` and stopping as soon as
`at_.y` is above `cur` (no intermediate list allocation). -/
def pieceAtFrom (at_ : Point) (cur : Offset) : List Piece → Option (Point × Piece)
  | [] => none
  | p :: ps =>
    if at_.y.count < cur.count then none
    else
      let next : Offset := cur + (p.height : Offset)
      if at_.y.count < next.count then some (⟨0, cur + (p.fitted.extent.ascent : Offset)⟩, p)
      else pieceAtFrom at_ next ps

/-- The piece a point of the page is in, with where it is: a piece has
all the page's width, from its top down to the next one's. -/
def pieceAt (p : Page) (at_ : Point) : Option (Point × Piece) :=
  pieceAtFrom at_ 0 p.pieces

/-- A notebook has no enclosing box. Its entry points identify the
projection, even in an empty notebook. Select its pieces together. -/
def notebookSelected (p : Page) : Bool :=
  p.pieces.head?.any fun piece =>
    piece.selection.any (fun s => s.path.isEmpty && s.stage == .edge && s.editing.isNone) &&
    piece.fitted.occs.any (·.kind == .entryPoint)

/-- Whether the selection is drawn. -/
def drawn (p : Page) : Bool := p.notebookSelected || p.pieces.any (·.drawn)

/-- Direct scan for the first piece with a selection room (no intermediate list). -/
def selectedRoomFrom (cur : Offset) : List Piece → Option (Point × Extent)
  | [] => none
  | p :: ps =>
    match p.room with
    | some (at_, room) => some (at_ + ⟨0, cur + (p.fitted.extent.ascent : Offset)⟩, room)
    | none => selectedRoomFrom (cur + (p.height : Offset)) ps

/-- Where the selection is drawn, if it is: its room in the first piece
it's drawn in, from the page's top left. -/
def selectedRoom (p : Page) : Option (Point × Extent) :=
  selectedRoomFrom 0 p.pieces

/-- Where the text of the line at a path is drawn, in a piece: the left
end of its baseline, and its room. -/
def textIn (piece : Piece) (path : Path) : Option (Point × Extent) :=
  (piece.fitted.find path (Mark.isText path)).bind piece.fitted.roomAt

/-- Direct scan for the selected text's room (no intermediate list). -/
def selectedTextFrom (path : Path) (cur : Offset) : List Piece → Option (Point × Extent)
  | [] => none
  | p :: ps =>
    if p.selection.isSome then
      match textIn p path with
      | some (at_, room) => some (at_ + ⟨0, cur + (p.fitted.extent.ascent : Offset)⟩, room)
      | none => selectedTextFrom path (cur + (p.height : Offset)) ps
    else selectedTextFrom path (cur + (p.height : Offset)) ps

/-- Where the text of the line that's selected is drawn, from the page's
top left: it's looked for in the pieces the selection is in. -/
def selectedText (p : Page) (path : Path) : Option (Point × Extent) :=
  selectedTextFrom path 0 p.pieces

/-! ### Equivalence with the placed-list specifications -/

private theorem offset_add_height_ge (cur : Offset) (p : Piece) :
    cur.count ≤ (cur + (p.height : Offset)).count := by
  change cur.count ≤ cur.count + (p.height.count : Int); omega

private theorem betweenFrom_eq_nil_of_le (top bottom cur : Offset) (ps : List Piece)
    (h : bottom.count ≤ cur.count) :
    (placedFrom cur ps).filter (fun (at_, piece) =>
      (at_.y - (piece.fitted.extent.ascent : Offset)).count < bottom.count &&
        top.count < (at_.y + (piece.fitted.extent.descent : Offset)).count) = [] := by
  induction ps generalizing cur with
  | nil => rfl
  | cons p ps ih =>
    simp only [placedFrom, List.filter_cons]
    have htop : (cur + (p.fitted.extent.ascent : Offset) - (p.fitted.extent.ascent : Offset)).count = cur.count := by
      change cur.count + (p.fitted.extent.ascent.count : Int) - (p.fitted.extent.ascent.count : Int) = cur.count
      omega
    have hnot : ¬(cur + (p.fitted.extent.ascent : Offset) - (p.fitted.extent.ascent : Offset)).count < bottom.count := by
      omega
    simp only [hnot, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ih (cur + (p.height : Offset)) (Int.le_trans h (offset_add_height_ge cur p))

theorem betweenFrom_eq (top bottom cur : Offset) (ps : List Piece) :
    betweenFrom top bottom cur ps =
      (placedFrom cur ps).filter fun (at_, piece) =>
        (at_.y - (piece.fitted.extent.ascent : Offset)).count < bottom.count &&
          top.count < (at_.y + (piece.fitted.extent.descent : Offset)).count := by
  induction ps generalizing cur with
  | nil => rfl
  | cons p ps ih =>
    unfold betweenFrom
    by_cases hle : bottom.count ≤ cur.count
    · simp only [hle, ↓reduceIte]
      exact (betweenFrom_eq_nil_of_le top bottom cur (p :: ps) hle).symm
    · simp only [hle, ↓reduceIte, placedFrom, List.filter_cons]
      have hlt : (cur + (p.fitted.extent.ascent : Offset) - (p.fitted.extent.ascent : Offset)).count < bottom.count := by
        change cur.count + (p.fitted.extent.ascent.count : Int) - (p.fitted.extent.ascent.count : Int) < bottom.count
        omega
      have hbot : (cur + (p.fitted.extent.ascent : Offset) + (p.fitted.extent.descent : Offset)).count =
          (cur + (p.height : Offset)).count := by
        change cur.count + (p.fitted.extent.ascent.count : Int) + (p.fitted.extent.descent.count : Int) =
          cur.count + ((p.fitted.extent.ascent.count + p.fitted.extent.descent.count : Nat) : Int)
        omega
      simp only [hlt, decide_true, Bool.true_and, hbot]
      by_cases htop : top.count < (cur + (p.height : Offset)).count
      · simp only [htop, decide_true, ↓reduceIte, ih]
      · simp only [htop, decide_false, Bool.false_eq_true, ↓reduceIte, ih]

private theorem pieceAtFrom_eq_none_of_lt (at_ : Point) (cur : Offset) (ps : List Piece)
    (h : at_.y.count < cur.count) :
    (placedFrom cur ps).find? (fun (origin, piece) =>
      (origin.y - (piece.fitted.extent.ascent : Offset)).count ≤ at_.y.count &&
        at_.y.count < (origin.y + (piece.fitted.extent.descent : Offset)).count) = none := by
  induction ps generalizing cur with
  | nil => rfl
  | cons p ps ih =>
    simp only [placedFrom, List.find?_cons]
    have hnot : ¬(cur + (p.fitted.extent.ascent : Offset) - (p.fitted.extent.ascent : Offset)).count ≤ at_.y.count := by
      change ¬(cur.count + (p.fitted.extent.ascent.count : Int) - (p.fitted.extent.ascent.count : Int) ≤ at_.y.count)
      omega
    simp only [hnot, decide_false, Bool.false_and]
    exact ih (cur + (p.height : Offset)) (Int.lt_of_lt_of_le h (offset_add_height_ge cur p))

theorem pieceAtFrom_eq (at_ : Point) (cur : Offset) (ps : List Piece) :
    pieceAtFrom at_ cur ps =
      (placedFrom cur ps).find? fun (origin, piece) =>
        (origin.y - (piece.fitted.extent.ascent : Offset)).count ≤ at_.y.count &&
          at_.y.count < (origin.y + (piece.fitted.extent.descent : Offset)).count := by
  induction ps generalizing cur with
  | nil => rfl
  | cons p ps ih =>
    unfold pieceAtFrom
    by_cases hlt : at_.y.count < cur.count
    · simp only [hlt, ↓reduceIte]
      exact (pieceAtFrom_eq_none_of_lt at_ cur (p :: ps) hlt).symm
    · simp only [hlt, ↓reduceIte, placedFrom, List.find?_cons]
      have hge : (cur + (p.fitted.extent.ascent : Offset) - (p.fitted.extent.ascent : Offset)).count ≤ at_.y.count := by
        change cur.count + (p.fitted.extent.ascent.count : Int) - (p.fitted.extent.ascent.count : Int) ≤ at_.y.count
        omega
      have hbot : (cur + (p.fitted.extent.ascent : Offset) + (p.fitted.extent.descent : Offset)).count =
          (cur + (p.height : Offset)).count := by
        change cur.count + (p.fitted.extent.ascent.count : Int) + (p.fitted.extent.descent.count : Int) =
          cur.count + ((p.fitted.extent.ascent.count + p.fitted.extent.descent.count : Nat) : Int)
        omega
      simp only [hge, decide_true, Bool.true_and, hbot]
      by_cases hin : at_.y.count < (cur + (p.height : Offset)).count
      · simp only [hin, decide_true, ↓reduceIte]
      · simp only [hin, decide_false, ↓reduceIte, ih]

theorem selectedRoomFrom_eq (cur : Offset) (ps : List Piece) :
    selectedRoomFrom cur ps =
      (placedFrom cur ps).findSome? fun (origin, piece) => piece.room.map fun (at_, room) => (at_ + origin, room) := by
  induction ps generalizing cur with
  | nil => rfl
  | cons p ps ih =>
    simp only [selectedRoomFrom, placedFrom, List.findSome?_cons]
    cases p.room <;> simp [ih]

theorem selectedTextFrom_eq (path : Path) (cur : Offset) (ps : List Piece) :
    selectedTextFrom path cur ps =
      (placedFrom cur ps).findSome? fun (origin, piece) =>
        if piece.selection.isSome then (textIn piece path).map fun (at_, room) => (at_ + origin, room) else none := by
  induction ps generalizing cur with
  | nil => rfl
  | cons p ps ih =>
    simp only [selectedTextFrom, placedFrom, List.findSome?_cons]
    cases p.selection.isSome with
    | false => simp [ih]
    | true =>
      simp only [↓reduceIte]
      cases textIn p path <;> simp [ih]

/-! ### Vertical bounds of rooms and the selected room -/

/-- Every room in a fitted part stays vertically within the part's ascent and descent. -/
theorem Fitted.of_rooms_vertical (s : Setting) (t : Tree Form) (m : Mark) (origin : Point) (room : Extent)
    (h : (m, origin, room) ∈ (Fitted.of s t).placed.rooms) :
    -((Fitted.of s t).extent.ascent.count : Int) ≤ origin.y.count - room.ascent.count ∧
      origin.y.count + room.descent.count ≤ (Fitted.of s t).extent.descent.count := by
  let chosen := (whole (boxed s.look) t).choose s.room s.ribbon
  have h1 := Box.place_rooms_vertical chosen (give s.room chosen.natural)
    (by simp [give]; px_omega) (by simp [give]; px_omega) m origin room h
  simpa [Fitted.of, Laid.of, give, chosen] using h1

/-- If `Piece.of (Fitted.of s t) sel` has a selection room, it stays vertically
within the piece's ascent and descent. -/
theorem Piece.of_room_vertical (s : Setting) (t : Tree Form) (sel : Option Selection)
    (origin : Point) (room : Extent)
    (h : (Piece.of (Fitted.of s t) sel).room = some (origin, room)) :
    -((Fitted.of s t).extent.ascent.count : Int) ≤ origin.y.count - room.ascent.count ∧
      origin.y.count + room.descent.count ≤ (Fitted.of s t).extent.descent.count := by
  rw [Piece.of_room] at h
  cases sel with
  | none => cases h
  | some sel' =>
    simp only [Option.bind_some] at h
    have hmem : ∃ m, (m, origin, room) ∈ (Fitted.of s t).placed.rooms := by
      have go : ∀ (xs : List (Mark × Point × Extent)),
          (xs.findSome? fun x => if selected sel' x.1 then some x.2 else none) = some (origin, room) →
          ∃ m, (m, origin, room) ∈ xs := by
        intro xs
        induction xs with
        | nil => intro h0; cases h0
        | cons x rest ih =>
          intro h0
          simp only [List.findSome?_cons] at h0
          by_cases hs : selected sel' x.1 = true
          · simp only [hs, ↓reduceIte, Option.some.injEq] at h0
            exact ⟨x.1, by cases x; simp only at h0; subst h0; simp⟩
          · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h0
            obtain ⟨m, hm⟩ := ih h0
            exact ⟨m, List.mem_cons_of_mem _ hm⟩
      exact go _ h
    obtain ⟨m, hm⟩ := hmem
    exact Fitted.of_rooms_vertical s t m origin room hm

private theorem page_height_foldl_shift (h0 : Pixels) (ps : List Piece) :
    (ps.foldl (fun (h : Pixels) (piece : Piece) => h + piece.height) h0).count =
      h0.count + (ps.foldl (fun (h : Pixels) (piece : Piece) => h + piece.height) 0).count := by
  induction ps generalizing h0 with
  | nil => simp [Pixels.count_zero]
  | cons p ps ih =>
    simp only [List.foldl_cons]
    rw [ih (h0 + p.height), ih (0 + p.height)]
    simp only [Pixels.count_add, Pixels.count_zero]
    omega

private theorem selectedRoomFrom_bounds (cur : Offset) (ps : List Piece)
    (hcur : 0 ≤ cur.count)
    (hrooms : ∀ p ∈ ps, ∀ origin room, p.room = some (origin, room) →
      -(p.fitted.extent.ascent.count : Int) ≤ origin.y.count - room.ascent.count ∧
        origin.y.count + room.descent.count ≤ p.fitted.extent.descent.count)
    (at_ : Point) (room : Extent)
    (h : selectedRoomFrom cur ps = some (at_, room)) :
    0 ≤ at_.y.count - room.ascent.count ∧
      at_.y.count + room.descent.count ≤ cur.count + (ps.foldl (fun (h : Pixels) (piece : Piece) => h + piece.height) 0).count := by
  induction ps generalizing cur with
  | nil => cases h
  | cons p ps ih =>
    simp only [selectedRoomFrom] at h
    cases hr : p.room with
    | some pr =>
      rw [hr] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have ⟨hlo, hhi⟩ := hrooms p (by simp) pr.1 pr.2 hr
      have htail : (p.height.count : Int) ≤ ((p :: ps).foldl (fun (h : Pixels) (piece : Piece) => h + piece.height) 0).count := by
        simp only [List.foldl_cons]
        rw [page_height_foldl_shift]
        simp only [Pixels.count_add, Pixels.count_zero]
        omega
      change 0 ≤ (pr.1.y.count + (cur.count + (p.fitted.extent.ascent.count : Int))) - pr.2.ascent.count ∧
        (pr.1.y.count + (cur.count + (p.fitted.extent.ascent.count : Int))) + pr.2.descent.count ≤
          cur.count + (((p :: ps).foldl (fun (h : Pixels) (piece : Piece) => h + piece.height) 0).count : Int)
      have hph : p.height.count = p.fitted.extent.ascent.count + p.fitted.extent.descent.count := rfl
      omega
    | none =>
      rw [hr] at h
      have hnext : 0 ≤ (cur + (p.height : Offset)).count := by
        change 0 ≤ cur.count + (p.height.count : Int); omega
      have hrec := ih (cur + (p.height : Offset)) hnext (fun q hq => hrooms q (by simp [hq])) h
      have hshift : cur.count + ((p :: ps).foldl (fun (h : Pixels) (piece : Piece) => h + piece.height) 0).count =
          (cur + (p.height : Offset)).count + (ps.foldl (fun (h : Pixels) (piece : Piece) => h + piece.height) 0).count := by
        simp only [List.foldl_cons]
        rw [page_height_foldl_shift]
        change cur.count + (((0 + p.height).count + (ps.foldl (fun (h : Pixels) (piece : Piece) => h + piece.height) 0).count : Nat) : Int) =
          (cur.count + (p.height.count : Int)) + ((ps.foldl (fun (h : Pixels) (piece : Piece) => h + piece.height) 0).count : Int)
        simp only [Pixels.count_add, Pixels.count_zero]
        omega
      omega

/-- The selected room on a page built by `Boxed.pieces` lies vertically within
`[0, page.height]`. -/
theorem pieces_selectedRoom_bounds (s : Setting) (d : Document) (seen : Display.Seen) (selection : Option Selection)
    (at_ : Point) (room : Extent)
    (h : (⟨Boxed.pieces s d seen selection⟩ : Page).selectedRoom = some (at_, room)) :
    0 ≤ at_.y.count - room.ascent.count ∧
      at_.y.count + room.descent.count ≤ ((⟨Boxed.pieces s d seen selection⟩ : Page).height.count : Int) := by
  have hrooms : ∀ p ∈ Boxed.pieces s d seen selection, ∀ origin r, p.room = some (origin, r) →
      -(p.fitted.extent.ascent.count : Int) ≤ origin.y.count - r.ascent.count ∧
        origin.y.count + r.descent.count ≤ p.fitted.extent.descent.count := by
    intro p hp origin r hr
    simp only [Boxed.pieces, List.mem_map] at hp
    obtain ⟨e, _, rfl⟩ := hp
    exact Piece.of_room_vertical s (partForms seen d.cells e) (selection.filter (Derived.within e)) origin r hr
  have hb := selectedRoomFrom_bounds 0 (Boxed.pieces s d seen selection) (by change (0 : Int) ≤ 0; omega) hrooms at_ room h
  simpa [Page.height] using hb

end Page

end Progred.Boxed
