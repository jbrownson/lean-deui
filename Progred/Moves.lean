import Progred.Boxed
import Progred.Editing
import Deui.Stops
import Deui.Placed

/-!
The selection moved by what's drawn as boxes: the arrow keys and Tab go
through the stops of the layout that was chosen, a press goes to what's
placed under the pointer, and the selection's outline goes round its
room, with the caret in the text being typed. The arrows and Tab measure
nothing; only a press, an outline and the caret read where things were
placed.

What an occurrence selects, which occurrence a selection is, and what a
key or a press in text does are the editor's as they were
(`Progred/Editing.lean`): `reading` is what its handlers ask of what's
drawn, answered from the boxes.
-/

namespace Progred.Boxed

open Deui Deui.Boxes

/-- Whether an occurrence is what's selected. -/
def isSelected (m : Model) (o : Occ) : Bool := m.selection.any fun sel => Model.isSelected sel o

/-- The stops the arrow keys go through, by line: each place that draws
something of its own, and what's selected whatever it is, so the arrows
go on from it. -/
def arrowStops (m : Model) (c : Chosen Mark) : Lines Occ :=
  c.stops fun mark => mark.stop?.filter fun o => Model.isPlace o.kind || isSelected m o

inductive Arrow where
  | left | right | up | down
  deriving DecidableEq, Repr

def Arrow.of (to : Arrows Occ) : Arrow → Option Occ
  | .left => to.left
  | .right => to.right
  | .up => to.up
  | .down => to.down

/-- The selection moved by an arrow key: Left and Right to the stop
before or after it as they're read, Up and Down to the first stop of the
line above or below. With nothing selected that's drawn, the first stop,
or with Left the last. Arrived at from the left, a line has its caret at
its start. -/
def arrowed (m : Model) (c : Chosen Mark) (arrow : Arrow) (start : Bool := arrow == .right) : Model :=
  let lines := arrowStops m c
  match lines.order.find? (isSelected m) with
  | some here =>
    match (lines.arrows here).bind (Arrow.of · arrow) with
    | some to => m.select to start
    | none => m
  | none =>
    match (if arrow == .left then lines.order.getLast? else lines.order.head?) with
    | some to => m.select to start
    | none => m

/-- The selection moved by Tab: to the next place a value can go after
what's selected, in the order the boxes are in, or with `forward` false
the one before. Past the last, nothing is selected. -/
def tabbed (m : Model) (c : Chosen Mark) (forward : Bool) : Model :=
  let stops := c.val.marks.filterMap (·.stop?)
  let stops := if forward then stops else stops.reverse
  let after :=
    match stops.dropWhile fun o => !isSelected m o with
    | _ :: rest => rest
    | [] => stops
  match after.find? fun o => Model.isTabStop o.kind with
  | some o => m.select o
  | none => m.change (.select none)

/-- Reading the boxes a model is laid out as, for the editor's handlers
(`Model.Reading`): the selection is drawn where a stop is its, and the
keys go as `arrowed` and `tabbed` take them. -/
def reading (laid : Model → Chosen Mark) : Model.Reading where
  drawn m := (laid m).val.marks.any fun mark => mark.stop?.any (isSelected m)
  step m forward tab start :=
    if tab then tabbed m (laid m) forward else arrowed m (laid m) (if forward then .right else .left) start
  line m down := arrowed m (laid m) (if down then .down else .up)

/-! ## The pointer -/

/-- The occurrence the pointer is on: the innermost whose room it's in
that draws something of its own. Room between the things in a column is
nobody's but the column's, and a column that draws nothing isn't pointed
at. -/
def occAt (placed : Boxes.Placed Mark) (p : Point) : Option Occ := (placed.marksAt p).findSome? (·.stop?)

/-- What the pointer is on, with where its room is. -/
def under (placed : Boxes.Placed Mark) (p : Point) : Option (Occ × Point × Extent) :=
  (occAt placed p).bind fun o =>
    placed.rooms.findSome? fun (mark, origin, room) =>
      if mark.stop? == some o && room.holds (p - origin) then some (o, origin, room) else none

/-- Where the text of the line at a path is drawn: the left end of its
baseline, and its room. -/
def textRoom (placed : Boxes.Placed Mark) (path : Path) : Option (Point × Extent) :=
  (placed.rooms.find? fun (mark, _, _) => mark.isText path).map (·.2)

/-- Where the carets stand in a line's text as it's drawn, in pixels of
the screen's from its start. -/
def carets (l : Look) (text : String) : Array Nat := (Font.sans.caretsAt l.size text).map (·.count)

/-- How far along a text's room a point is, in pixels of the screen's;
nothing, before it. -/
def alongRoom (origin p : Point) : Nat := (p.x - origin.x).count.toNat

/-- The selection after a press at a point. On a line of text it's the
text's: the caret goes where the press was, and a second press selects
the word (`Model.pressedText`). With the command key, the value pressed
is picked into the place that's open for one. Else what's under the
point is selected, and a press on nothing selects nothing. -/
def pressed (l : Look) (m : Model) (placed : Boxes.Placed Mark) (p : Point) (clicks mods : UInt32) : Model :=
  match occAt placed p with
  | some o =>
    let command := App.Mods.has mods App.Mods.super || App.Mods.has mods App.Mods.control
    match (if command then (Model.pickAt m o).bind (Model.picked m) else none) with
    | some made => made
    | none =>
      let along (path : Path) (text : String) : Option (Array Nat × Nat) :=
        (textRoom placed path).map fun (origin, _) => (carets l text, alongRoom origin p)
      (Model.pressedText m along o clicks mods).getD (m.select o)
  | none => m.change (.select none)

/-- The pointer moved to a point while it's held down in the text being
typed: what's selected of the text follows it (`Model.draggedTo`).
Nothing, if that changes nothing. -/
def dragged (l : Look) (m : Model) (placed : Boxes.Placed Mark) (p : Point) : Option Model :=
  m.selection.bind fun sel => sel.editing.bind fun e =>
    (textRoom placed sel.path).bind fun (origin, _) =>
      Model.draggedTo m (carets l (m.typedIn sel e).text) (alongRoom origin p)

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

/-- The outlines of the rooms of the occurrences that `which` accepts. -/
def outlines (o : Outline) (d : Density) (placed : Boxes.Placed Mark) (which : Occ → Bool) : List Shape :=
  placed.rooms.flatMap fun (mark, origin, room) => if mark.stop?.any which then o.shapes d origin room else []

/-- The cell an occurrence shows, where it's one whose other places are
marked when it's selected or pointed at: a value's, or a label's. -/
def cellOf (o : Occ) : Option CellId := if o.kind == .value || o.kind == .label then o.cell else none

/-- Where the selection is drawn, if it is: the first room of an
occurrence that's the selection's. -/
def selectedRoom (m : Model) (placed : Boxes.Placed Mark) : Option (Point × Extent) :=
  placed.rooms.findSome? fun (mark, origin, room) =>
    if mark.stop?.any (isSelected m) then some (origin, room) else none

/-- The text being typed, and where it's drawn. -/
def typing (m : Model) (placed : Boxes.Placed Mark) : Option (Deui.Field × Point × Extent) :=
  m.selection.bind fun sel => sel.editing.bind fun e =>
    (textRoom placed sel.path).map fun at_ => (m.typedIn sel e, at_)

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
  let at_ (i : Nat) : Pixels := caretAlong l f.text i
  let top : Offset := origin.y - room.ascent
  (if f.selecting then [Shape.fill (rectangle (origin.x + at_ f.lo) top (at_ f.hi - at_ f.lo) room.height) wash]
    else []) ++
    [.fill (rectangle (origin.x + at_ f.caret - l.density.px 1) top (l.density.px 2) room.height) caret]

end Progred.Boxed
