import Progred.Boxed
import Progred.Model
import Deui.Stops
import Deui.Placed

/-!
The selection moved by what's drawn as boxes: the arrow keys and Tab go
through the stops of the layout that was chosen, a press goes to what's
placed under the pointer, and the selection's outline goes round its
room. The arrows and Tab measure nothing; only a press and an outline
read where things were placed.

What an occurrence selects, and which occurrence a selection is, are the
editor's as they were (`Model.select`, `Model.isSelected`): only where
the stops come from is new.
-/

namespace Progred.Boxed

open Deui Deui.Boxes

/-- Whether an occurrence is what's selected. -/
def isSelected (m : Model) (o : Occ) : Bool := m.selection.any fun sel => Model.isSelected sel o

/-- The stops the arrow keys go through, by line: each place that draws
something of its own, and what's selected whatever it is, so the arrows
go on from it. -/
def arrowStops (m : Model) (c : Chosen Mark) : Lines Occ :=
  c.stops fun mark =>
    if mark.stop && (Model.isPlace mark.occ.kind || isSelected m mark.occ) then some mark.occ else none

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
def arrowed (m : Model) (c : Chosen Mark) (arrow : Arrow) : Model :=
  let lines := arrowStops m c
  match lines.order.find? (isSelected m) with
  | some here =>
    match (lines.arrows here).bind (Arrow.of · arrow) with
    | some to => m.select to (arrow == .right)
    | none => m
  | none =>
    match (if arrow == .left then lines.order.getLast? else lines.order.head?) with
    | some to => m.select to (arrow == .right)
    | none => m

/-- The selection moved by Tab: to the next place a value can go after
what's selected, in the order the boxes are in, or with `forward` false
the one before. Past the last, nothing is selected. -/
def tabbed (m : Model) (c : Chosen Mark) (forward : Bool) : Model :=
  let marks := c.val.marks.filter (·.stop)
  let marks := if forward then marks else marks.reverse
  let after :=
    match marks.dropWhile fun mark => !isSelected m mark.occ with
    | _ :: rest => rest
    | [] => marks
  match after.find? fun mark => Model.isTabStop mark.occ.kind with
  | some mark => m.select mark.occ
  | none => m.change (.select none)

/-- The mark the pointer is on: the innermost whose room it's in that
draws something of its own. Room between the things in a column is
nobody's but the column's, and a column that draws nothing isn't pointed
at. -/
def markAt (placed : Boxes.Placed Mark) (p : Point) : Option Mark := (placed.marksAt p).find? (·.stop)

/-- What the pointer is on, with where its room is. -/
def under (placed : Boxes.Placed Mark) (p : Point) : Option (Mark × Point × Extent) :=
  (markAt placed p).bind fun mark =>
    placed.rooms.find? fun (other, origin, room) => other == mark && room.holds (p - origin)

/-- The selection after a press at a point: what's under it, selected. A
press on nothing changes nothing. -/
def pressed (m : Model) (placed : Boxes.Placed Mark) (p : Point) : Model :=
  match markAt placed p with
  | some mark => m.select mark.occ
  | none => m

/-- How something's outlined: a wash under it, and a ring round that, so
many halves of a unit wide. -/
structure Outline where
  wash : UInt32
  ring : UInt32
  halves : Nat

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
  [.fill (rounded left top width height (d.px 5)) o.wash, Deui.frame left top width height (d.px 5) thick o.ring]

/-- The outlines of the rooms of the marks that `which` accepts. -/
def outlines (o : Outline) (d : Density) (placed : Boxes.Placed Mark) (which : Mark → Bool) : List Shape :=
  placed.rooms.flatMap fun (mark, origin, room) => if which mark then o.shapes d origin room else []

/-- Where the selection is drawn, if it is: the first room of a mark
that's the selection's. -/
def selectedRoom (m : Model) (placed : Boxes.Placed Mark) : Option (Point × Extent) :=
  (placed.rooms.find? fun (mark, _, _) => isSelected m mark.occ).map (·.2)

end Progred.Boxed
