import Progred.Page
import Progred.Editing

/-!
The selection moved by what's drawn as boxes: the arrow keys and Tab go
through the stops of the page's pieces, a press goes to what's placed
under the pointer, and the selection's outline goes round its room, with
the caret in the text being typed. The arrows and Tab measure nothing;
only a press, an outline and the caret read where things were placed.

Each reads the pieces it concerns: the keys the piece the selection is
drawn in and the ones beside it, the pointer the piece it's over. In a
piece, Tab and the pointer go only into the values and the groups what
they're after may be in; the arrows use the lines of stops kept with the
piece while its boxes stay the same.

What an occurrence selects, which occurrence a selection is, and what a
key or a press in text does are the editor's as they were
(`Progred/Editing.lean`): `reading` is what its handlers ask of what's
drawn, answered from the boxes.
-/

namespace Progred.Boxed

open Deui Deui.Boxes

inductive Arrow where
  | left | right | up | down
  deriving DecidableEq, Repr

def Arrow.of (to : Arrows Occ) : Arrow → Option Occ
  | .left => to.left
  | .right => to.right
  | .up => to.up
  | .down => to.down

/-- The first piece the selection is drawn in, with the pieces before
it, the nearest first, and the pieces after it. -/
def around (before : List Piece) : List Piece → Option (List Piece × Piece × List Piece)
  | [] => none
  | p :: ps => if p.drawn then some (before, p, ps) else around (p :: before) ps

/-- Search the part's lines once, with the nearest line above and
below to move on to at its ends. -/
def Piece.arrows (here : Piece) (before after : List Piece) : Option (Arrows Occ) :=
  here.stops.between here.isSelected (before.findSome? (fun p => Lines.lastRow p.stops.rows none))
    (after.findSome? (fun p => Lines.firstRow p.stops.rows))

/-- The arrows from the first selected stop are the ones read from the
boxes afresh, with the nearest line on either side of the part. -/
theorem Piece.arrows_eq (here : Piece) (before after : List Piece) :
    here.arrows before after =
      let lines := here.fitted.lines here.selection
      let above := (before.findSome? fun p => (p.fitted.lines p.selection).getLast?).toList
      let below := (after.findSome? fun p => (p.fitted.lines p.selection).head?).toList
      (lines.findSome? (·.find? here.isSelected)).bind fun at_ =>
        arrowsIn at_ none (above ++ lines ++ below) := by
  simp only [Piece.arrows, Lines.between_eq, Lines.firstRow_eq, Lines.lastRow_eq, Option.or_none,
    ← Piece.lines_eq, Piece.lines, arrowsBetween_eq]

/-- The selection moved by an arrow key: Left and Right to the stop
before or after it as they're read, Up and Down to the first stop of the
line above or below. The lines are the pieces' one after another: from
the piece the selection is drawn in they go on to the last line of the
nearest piece above that has one, and the first of the nearest below.
With nothing selected that's drawn, the first stop, or with Left the
last. Arrived at from the left, a line has its caret at its start. -/
def arrowed (m : Model) (page : Page) (arrow : Arrow) (start : Bool := arrow == .right) : Model :=
  match around [] page.pieces with
  | some (before, here, after) =>
    match (here.arrows before after).bind (Arrow.of · arrow) with
    | some to => m.select to start
    | none => m
  | none =>
    let to :=
      if arrow == .left then page.pieces.reverse.findSome? fun p => (Lines.lastRow p.stops.rows none).bind (·.getLast?)
      else page.pieces.findSome? fun p => (Lines.firstRow p.stops.rows).bind (·.head?)
    match to with
    | some to => m.select to start
    | none => m

/-- The selection moved by Tab: to the next place a value can go after
what's selected, in the order the boxes are in, or with `forward` false
the one before. Past the last, nothing is selected. Each piece is asked
for its first such place from a position on, or its last before one
(`Piece.seek`). -/
def tabbed (m : Model) (page : Page) (forward : Bool) : Model :=
  let found :=
    if forward then
      match page.pieces.dropWhile (!·.drawn) with
      | [] => page.pieces.findSome? (·.seek true 0)
      | here :: rest =>
        match here.seek true (here.at_.getD 0 + 1) with
        | some o => some o
        | none => rest.findSome? (·.seek true 0)
    else
      match page.pieces.reverse.dropWhile (!·.drawn) with
      | [] => page.pieces.reverse.findSome? fun p => p.seek false p.marks
      | here :: rest =>
        match here.seek false (here.at_.getD 0) with
        | some o => some o
        | none => rest.findSome? fun p => p.seek false p.marks
  match found with
  | some o => m.select o
  | none => m.change (.select none)

/-- Reading the page a model is laid out as, for the editor's handlers
(`Model.Reading`): whether the selection is drawn, and where the keys
take it. -/
def reading (laid : Model → Page) : Model.Reading where
  drawn m := (laid m).drawn
  step m forward tab start :=
    let page := laid m
    if tab then tabbed m page forward else arrowed m page (if forward then .right else .left) start
  line m down := arrowed m (laid m) (if down then .down else .up)

/-! ## The pointer -/

/-- The occurrence a point of a piece is on: the innermost whose room
it's in that draws something of its own. Room between the things in a
column is nobody's but the column's, and a column that draws nothing
isn't pointed at. -/
def occAt (piece : Piece) (p : Point) : Option Occ := (piece.fitted.placed.roomsAt p).findSome? (·.1.stop?)

/-- What the pointer is on, with the piece it's in and where its room is
from the page's top left. -/
def under (page : Page) (p : Point) : Option (Piece × Occ × Point × Extent) :=
  (page.pieceAt p).bind fun (at_, piece) =>
    -- The marks whose rooms the point is in, the innermost first.
    let found := piece.fitted.placed.roomsAt (p - at_)
    (found.findSome? (·.1.stop?)).bind fun o =>
      -- Of the rooms marked as that occurrence's, the outermost.
      (found.filter (·.1.stop? == some o)).getLast?.map fun (_, origin, room) => (piece, o, origin + at_, room)

/-- Where the carets stand in a line's text as it's drawn, in pixels of
the screen's from its start. -/
def carets (l : Look) (text : String) : Array Nat := (Font.sans.caretsAt l.size text).map (·.count)

/-- How far along a text's room a point is, in pixels of the screen's;
nothing, before it. -/
def alongRoom (origin p : Point) : Nat := (p.x - origin.x).count.toNat

/-- Monotonic caret positions and target X for clicking or dragging inside
single-line or multi-line text. -/
def textAlong (l : Look) (text : String) (origin p : Point) : Array Nat × Nat :=
  if !text.contains '\n' then (carets l text, alongRoom origin p)
  else
    let lines := splitLines text
    let ascent := Font.sans.ascent l.size
    let descent := Font.sans.descent l.size
    let lineStep : Nat := (ascent + descent + l.density.px 2).count
    let top : Offset := origin.y - ascent
    let relY : Nat := (p.y - top).count.toNat
    let targetRow : Nat := if lineStep == 0 then 0 else min (lines.length - 1) (relY / lineStep)
    let x := alongRoom origin p
    let lineCarets := carets l (lines.getD targetRow "")
    let far : Nat := (lineCarets.back?.getD 0) + 1000000
    let rec build (r : Nat) (acc : Array Nat) : List String → Array Nat
      | [] => acc
      | line :: rest =>
        let cs :=
          if r < targetRow then Array.replicate (line.length + 1) 0
          else if r == targetRow then lineCarets.map (· + 1)
          else Array.replicate (line.length + 1) far
        build (r + 1) (acc ++ cs) rest
    (build 0 #[] lines, x + 1)

/-- Look inside only the canvases under the pointer. Link rooms returned
to the caller are relative to the page, just like other marks. -/
def drawingLink (at_ p : Point) (rooms : List (Mark × Point × Extent)) :
    Option (LinkTarget × Point × Extent) :=
  rooms.findSome? fun (mark, origin, _) =>
    match mark with
    | .drawing links =>
      let corner := origin + at_
      let localPoint := p - corner
      (links.find? fun link => link.room.holds (localPoint - link.origin)).map fun link =>
        (link.target, link.origin + corner, link.room)
    | _ => none

/-- The source link of a drawing graphic under a point, if any, with its room
from the page's top left. -/
def linkUnder (page : Page) (p : Point) : Option (LinkTarget × Point × Extent) :=
  (page.pieceAt p).bind fun (at_, piece) =>
    drawingLink at_ p (piece.fitted.placed.roomsAt (p - at_))

/-- Whether an occurrence matches a drawing link target: either its cell
matches `.cell c`, or its path matches `.path p`. -/
def matchesLink (doc : Document) (target : LinkTarget) (o : Occ) : Bool :=
  match target with
  | .cell c =>
    o.cell == some c ||
      match doc.location? o.path with
      | some ⟨.cell c', _⟩ => c' == c
      | _ => false
  | .path p => o.path == p

/-- Find the first stop occurrence on the page matching a drawing link target.
Prefers an occurrence inside the target cell's definition (e.g. its value) if
present, falling back to any occurrence of the cell itself. -/
def findLinkOcc (doc : Document) (page : Page) (target : LinkTarget) : Option Occ :=
  match target with
  | .path p =>
    page.pieces.findSome? fun piece => piece.fitted.occs.find? fun o => o.path == p
  | .cell c =>
    let inDef := page.pieces.findSome? fun piece =>
      piece.fitted.occs.find? fun o =>
        o.kind == .value &&
          match doc.location? o.path with
          | some ⟨.cell c', steps⟩ => c' == c && (steps == [.key Kinds.value] || steps == [])
          | _ => false
    inDef.orElse fun _ =>
      page.pieces.findSome? fun piece => piece.fitted.occs.find? fun o => o.cell == some c

/-- The selection after a press at a point. On a line of text it's the
text's: the caret goes where the press was, and a second press selects
the word (`Model.pressedText`). With the command key, the value pressed
is picked into the place that's open for one, a linked drawing shape
jumps to its source cell/path, or a writable number starts 2D scrubbing.
Else what's under the point is selected, and a press on nothing selects nothing. -/
def pressed (l : Look) (m : Model) (page : Page) (p : Point) (clicks mods : UInt32) : Model :=
  let command := App.Mods.has mods App.Mods.super || App.Mods.has mods App.Mods.control
  match (if command then (linkUnder page p).bind fun (t, _, _) => findLinkOcc m.doc page t else none) with
  | some linkedOcc => { m.select linkedOcc with reveal := true }
  | none =>
    match (page.pieceAt p).bind fun (at_, piece) => (occAt piece (p - at_)).map fun o => (at_, piece, o) with
    | some (at_, piece, o) =>
      match (if command then (Model.pickAt m o).bind (Model.picked m) else none) with
      | some made => made
      | none =>
        match (if command then Model.scrubStart m o p.x.count p.y.count else none) with
        | some made => made
        | none =>
          let along (path : Path) (text : String) : Option (Array Nat × Nat) :=
            (Page.textIn piece path).map fun (origin, _) => textAlong l text origin (p - at_)
          (Model.pressedText m along o clicks mods).getD (m.select o)
    | none => m.change (.select none)

/-- The pointer moved to a point while it's held down in the text being
typed: what's selected of the text follows it (`Model.draggedTo`).
Nothing, if that changes nothing. -/
def dragged (l : Look) (m : Model) (page : Page) (p : Point) : Option Model :=
  m.selection.bind fun sel => sel.editing.bind fun e =>
    (page.selectedText sel.path).bind fun (origin, _) =>
      let (cs, x) := textAlong l (m.typedIn sel e).text origin p
      Model.draggedTo m cs x

/-! ## What's drawn of the selection -/

/-- How something's outlined: a wash under it, a ring round that, so many
halves of a unit wide, or both. -/
structure Outline where
  wash : Option UInt32 := none
  ring : Option UInt32 := none
  halves : Nat := 0

/-- A room's outline: 2 out from it all round, its corners rounded by 4,
washed, and ringed from just outside that inward. It takes no room: it's
drawn under the page. -/
def Outline.shapes (o : Outline) (d : Density) (origin : Point) (room : Extent) : List Shape :=
  let out := d.px 3
  let thick := (d.px o.halves).part 1 2
  let left : Offset := origin.x - out
  let top : Offset := origin.y - room.ascent - out
  let width := room.width + out + out
  let height := room.height + out + out
  (o.wash.map fun wash => Shape.fill (rounded left top width height (d.px 5)) wash).toList ++
    (o.ring.map fun ring => Deui.frame left top width height (d.px 5) thick ring).toList

/-- The outlines of those of some marks' rooms, in a piece at a place,
that are of the occurrences `which` accepts. -/
def outlines (o : Outline) (d : Density) (at_ : Point) (rooms : List (Mark × Point × Extent)) (which : Occ → Bool) :
    List Shape :=
  rooms.flatMap fun (mark, origin, room) =>
    if mark.stop?.any which then o.shapes d (origin + at_) room else []

/-- The cell an occurrence shows, where it's one whose other places are
marked when it's selected or pointed at: a value's, or a label's. -/
def cellOf (o : Occ) : Option CellId := if o.kind == .value || o.kind == .label then o.cell else none

/-- The text being typed, and where it's drawn from the page's top left. -/
def typing (m : Model) (page : Page) : Option (Deui.Field × Point × Extent) :=
  m.selection.bind fun sel => sel.editing.bind fun e =>
    (page.selectedText sel.path).map fun at_ => (m.typedIn sel e, at_)

/-- Where a caret stands along a text as it's drawn, by how many
characters are before it. -/
def caretAlong (l : Look) (text : String) (i : Nat) : Pixels :=
  let carets := Font.sans.caretsAt l.size text
  carets.getD (min i (carets.size - 1)) 0

/-- The caret in the text being typed, and under it a wash on what's
selected of the text: drawn over the text's room, by where HarfBuzz
stands the carets in it. They take no room, and moving the caret lays
nothing out. -/
def caretShapes (l : Look) (wash caret : UInt32) (f : Deui.Field) (origin : Point) (room : Extent) : List Shape :=
  if !f.text.contains '\n' then
    let at_ (i : Nat) : Pixels := caretAlong l f.text i
    let top : Offset := origin.y - room.ascent
    (if f.selecting then [Shape.fill (rectangle (origin.x + at_ f.lo) top (at_ f.hi - at_ f.lo) room.height) wash]
      else []) ++
      [.fill (rectangle (origin.x + at_ f.caret - l.density.px 1) top (l.density.px 2) room.height) caret]
  else
    let lines := splitLines f.text
    let ascent := Font.sans.ascent l.size
    let descent := Font.sans.descent l.size
    let lineH : Pixels := ascent + descent
    let step : Offset := (lineH + l.density.px 2 : Pixels)
    let topAt (r : Nat) : Offset := origin.y - ascent + .ofDevice (r * step.count)
    let washes : List Shape :=
      if !f.selecting then []
      else
        let (loRow, loCol) := lineColOf f.text f.lo
        let (hiRow, hiCol) := lineColOf f.text f.hi
        (List.range (hiRow - loRow + 1)).map fun dr =>
          let r := loRow + dr
          let line := lines.getD r ""
          let c0 := if r == loRow then loCol else 0
          let c1 := if r == hiRow then hiCol else line.length
          let x0 := caretAlong l line c0
          let x1 :=
            if r < hiRow then max (caretAlong l line c1 + l.density.px 4) (x0 + l.density.px 4)
            else caretAlong l line c1
          Shape.fill (rectangle (origin.x + x0) (topAt r) (x1 - x0) lineH) wash
    let (cRow, cCol) := lineColOf f.text f.caret
    let cLine := lines.getD cRow ""
    let cx := origin.x + caretAlong l cLine cCol
    washes ++ [.fill (rectangle (cx - l.density.px 1) (topAt cRow) (l.density.px 2) lineH) caret]

end Progred.Boxed
