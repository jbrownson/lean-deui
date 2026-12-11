import Progred.Boxed
import Progred.Colors
import Progred.Model
import Deui.Stops
import Deui.Placed
import Deui.Nested

/-!
The page: the document's parts, each laid out on its own for the room
there is, one under another. A part's layout is a function of the part,
of what the page is laid out for, and of what of the selection is the
part's own, and of no other part: an edit in one part lays that part out
again, and moves the ones under it.

What's read of the page is read of its pieces: each has the stops the
arrows go through in it and where the selection is drawn in it, worked
out when it's laid out, and the keys, the pointer and what's drawn look
at the pieces they concern and no others.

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

/-- A part's boxes fitted to the room there is. -/
structure Fitted where
  /-- The boxes, with their choices made. -/
  chosen : Box Mark
  /-- The room they ask for. -/
  extent : Extent
  /-- They placed, in the room they're given. -/
  placed : Boxes.Placed Mark
  /-- The occurrences the keys stop at, in the order the boxes are in. -/
  occs : List Occ

/-- The room a part is placed in: the room it asks for, or all the room
across where it asks for less: a place between two parts is found right
across the page. -/
def give (room : Pixels) (extent : Extent) : Extent := { extent with width := max extent.width room }

/-- Boxes fitted, with the occurrences the keys stop at read of them. -/
def Fitted.laid (made : Laid Mark) : Fitted :=
  ⟨made.chosen, made.extent, made.placed, made.chosen.marks.filterMap (·.stop?)⟩

/-- A part's boxes chosen for the room across and the ribbon, and placed
in the room they're given (`give`). -/
def Fitted.of (s : Setting) (box : Box Mark) : Fitted :=
  let chosen := box.choose s.room s.ribbon
  let extent := chosen.natural
  ⟨chosen, extent, chosen.place (give s.room extent), chosen.marks.filterMap (·.stop?)⟩

theorem Fitted.of_laid (s : Setting) (box : Box Mark) : Fitted.of s box = .laid (Laid.of give box s.room s.ribbon) :=
  rfl

/-- A part of the document, laid out, with what's read of it for the
selection. -/
structure Piece where
  fitted : Fitted
  /-- What of the selection is this part's own: the selection, if it's
  in the part (`Derived.within`). -/
  selection : Option Selection
  /-- Whether the selection is drawn in it. -/
  drawn : Bool
  /-- The stops the arrow keys go through in it, by line from the top,
  each line in reading order and none empty: each place that draws
  something of its own, and what's selected whatever it is, so the arrows
  go on from it. -/
  lines : List (List Occ)
  /-- Where the selection is drawn in it: the left end of its room's
  baseline from the left end of the part's, and the room. -/
  room : Option (Point × Extent)

/-- Whether an occurrence is what's selected, by a selection if there's
one. -/
def selects (selection : Option Selection) (o : Occ) : Bool := selection.any fun sel => Model.isSelected sel o

/-- A part fitted, read for what of the selection is its own. With none,
nothing's looked for. -/
def Piece.of (fitted : Fitted) (selection : Option Selection) : Piece where
  fitted
  selection
  drawn := selection.isSome && fitted.occs.any (selects selection)
  lines := (fitted.chosen.stops fun mark => mark.stop?.filter fun o => Model.isPlace o.kind || selects selection o).flat
  room :=
    if selection.isSome then
      fitted.placed.rooms.findSome? fun (mark, origin, room) =>
        if mark.stop?.any (selects selection) then some (origin, room) else none
    else none

namespace Piece

/-- Whether an occurrence is what's selected, as this part has it. -/
def isSelected (p : Piece) (o : Occ) : Bool := selects p.selection o

def height (p : Piece) : Pixels := p.fitted.extent.height

end Piece

/-- A document's parts laid out, from nothing: each drawn with what of
the editor's state is drawn, and read for the selection if it's in the
part. -/
def pieces (s : Setting) (d : Document) (seen : Display.Seen) (selection : Option Selection) : List Piece :=
  (Display.entries d.root).map fun e =>
    Piece.of (Fitted.of s (part s.look seen d.cells e)) (selection.filter (Derived.within e))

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
  (piece.fitted.placed.rooms.find? fun (mark, _, _) => mark.isText path).map (·.2)

/-- Where the text of the line that's selected is drawn, from the page's
top left: it's looked for in the pieces the selection is in. -/
def selectedText (p : Page) (path : Path) : Option (Point × Extent) :=
  p.placed.findSome? fun (origin, piece) =>
    if piece.selection.isSome then (textIn piece path).map fun (at_, room) => (at_ + origin, room) else none

end Page

end Progred.Boxed
