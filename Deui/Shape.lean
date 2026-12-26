import Deui.Pixels
import Deui.Raster

/-!
Shapes: what's drawn. An outline filled, an outline stroked, or text on
its baseline, each by points in whole pixels.
-/

namespace Deui

/-- A point, from where it's measured: right, and down. In a box that's
from the left end of its baseline. -/
structure Point where
  x : Offset
  y : Offset
  deriving DecidableEq, Repr, Inhabited

instance : Add Point := ⟨fun a b => ⟨a.x + b.x, a.y + b.y⟩⟩

instance : Sub Point := ⟨fun a b => ⟨a.x - b.x, a.y - b.y⟩⟩

@[simp] theorem Point.add_x (a b : Point) : (a + b).x = a.x + b.x := rfl
@[simp] theorem Point.add_y (a b : Point) : (a + b).y = a.y + b.y := rfl

/-- A piece of an outline. -/
inductive Segment where
  | move (to : Point)
  | line (to : Point)
  | curve (bend1 bend2 to : Point)
  | close
  deriving DecidableEq, Repr, Inhabited

/-- A piece, every point of it moved by as much. -/
def Segment.moved (by_ : Point) : Segment → Segment
  | .move to => .move (to + by_)
  | .line to => .line (to + by_)
  | .curve bend1 bend2 to => .curve (bend1 + by_) (bend2 + by_) (to + by_)
  | .close => .close

/-- A delimiter that's drawn as tall as what it's around. -/
inductive Delim where
  | paren
  | bracket
  | brace
  deriving DecidableEq, Repr, Inhabited

/-- How wide a delimiter is at a text size, its bearings included: 4
tenths of the size, a brace half as much again of its bow. -/
def Delim.advance (d : Delim) (size : Pixels) : Pixels :=
  match d with
  | .paren | .bracket => size.part 40 100
  | .brace => size.part 55 100

/-- How far a delimiter reaches above and below the baseline at the
least: what one beside a line of text takes. -/
def Delim.ascent (size : Pixels) : Pixels := size.part 704 1000
def Delim.descent (size : Pixels) : Pixels := size.part 171 1000

/-- Something drawn. Text is one of them: a leaf can hold several runs of
it beside other shapes. Colors are RGB with the high byte giving the
transparency (zero for opaque, 255 for invisible).

An outline is filled where it's wound around: an outline inside another
and drawn the other way round is a hole in it. A stroke is centred on its
outline, half its thickness to each side, so a border that must lie
inside a rectangle on whole pixels is a fill between two outlines
(`frame`), not a stroke. -/
inductive Shape where
  | fill (outline : List Segment) (color : UInt32)
  | stroke (outline : List Segment) (thick : Pixels) (color : UInt32)
  /-- Text, the left end of its baseline at `start`. -/
  | text (start : Point) (font : Font) (size : Pixels) (color : UInt32) (text : String)
  /-- A delimiter, opening or closing, the left end of its baseline at
  `start`: drawn for text of `size`, and reaching `ascent` above the
  baseline and `descent` below, or as far as one beside a line of text
  where those are less. Its curves are the screen's to draw, as a
  letter's are. -/
  | delimiter (start : Point) (delim : Delim) (closing : Bool) (size ascent descent : Pixels) (color : UInt32)
  /-- A sampled image at a device-pixel extent, independent of source resolution. -/
  | raster (start : Point) (width height : Pixels) (image : Raster)
  deriving DecidableEq, Repr, Inhabited

/-- A shape, every point of it moved by as much. -/
def Shape.moved (by_ : Point) : Shape → Shape
  | .fill outline color => .fill (outline.map (·.moved by_)) color
  | .stroke outline thick color => .stroke (outline.map (·.moved by_)) thick color
  | .text start font size color t => .text (start + by_) font size color t
  | .delimiter start delim closing size ascent descent color =>
    .delimiter (start + by_) delim closing size ascent descent color
  | .raster start width height image => .raster (start + by_) width height image

theorem Point.add_assoc (a b c : Point) : a + b + c = a + (b + c) := by
  cases a; cases b; cases c
  simp only [HAdd.hAdd, Add.add, Point.mk.injEq]
  constructor <;> apply Offset.ext <;> simp [Int.add_assoc]

theorem Segment.moved_moved (a b : Point) (s : Segment) : (s.moved a).moved b = s.moved (a + b) := by
  cases s <;> simp [Segment.moved, Point.add_assoc]

/-- Moving a shape twice is moving it once by both. The screen moves what
it keeps by adding, and this is why it may. -/
theorem Shape.moved_moved (a b : Point) (s : Shape) : (s.moved a).moved b = s.moved (a + b) := by
  cases s <;> simp [Shape.moved, Segment.moved_moved, Point.add_assoc]

/-! ## Outlines -/

/-- A rectangle's outline, from its top left, drawn clockwise. -/
def rectangle (left top : Offset) (width height : Pixels) : List Segment :=
  [.move ⟨left, top⟩, .line ⟨left + width, top⟩, .line ⟨left + width, top + height⟩,
   .line ⟨left, top + height⟩, .close]

/-- A rectangle's outline drawn the other way round: a hole in an outline
around it. -/
def rectangleBack (left top : Offset) (width height : Pixels) : List Segment :=
  [.move ⟨left, top⟩, .line ⟨left, top + height⟩, .line ⟨left + width, top + height⟩,
   .line ⟨left + width, top⟩, .close]

/-- A rectangle's outline with its corners rounded by `round`, which is
no more than half its width or its height, drawn clockwise. Each corner
is one curve, its bends 55 hundredths of the way to the corner. -/
def rounded (left top : Offset) (width height round : Pixels) : List Segment :=
  let r := min round (min width.half height.half)
  let k : Pixels := r - r.part 55 100
  let right := left + width
  let bottom := top + height
  [.move ⟨left + r, top⟩,
   .line ⟨right - r, top⟩, .curve ⟨right - k, top⟩ ⟨right, top + k⟩ ⟨right, top + r⟩,
   .line ⟨right, bottom - r⟩, .curve ⟨right, bottom - k⟩ ⟨right - k, bottom⟩ ⟨right - r, bottom⟩,
   .line ⟨left + r, bottom⟩, .curve ⟨left + k, bottom⟩ ⟨left, bottom - k⟩ ⟨left, bottom - r⟩,
   .line ⟨left, top + r⟩, .curve ⟨left, top + k⟩ ⟨left + k, top⟩ ⟨left + r, top⟩, .close]

/-- A rounded rectangle's outline drawn the other way round. -/
def roundedBack (left top : Offset) (width height round : Pixels) : List Segment :=
  let r := min round (min width.half height.half)
  let k : Pixels := r - r.part 55 100
  let right := left + width
  let bottom := top + height
  [.move ⟨left + r, top⟩,
   .curve ⟨left + k, top⟩ ⟨left, top + k⟩ ⟨left, top + r⟩, .line ⟨left, bottom - r⟩,
   .curve ⟨left, bottom - k⟩ ⟨left + k, bottom⟩ ⟨left + r, bottom⟩, .line ⟨right - r, bottom⟩,
   .curve ⟨right - k, bottom⟩ ⟨right, bottom - k⟩ ⟨right, bottom - r⟩, .line ⟨right, top + r⟩,
   .curve ⟨right, top + k⟩ ⟨right - k, top⟩ ⟨right - r, top⟩, .close]

/-- A rectangle's border, `thick` wide and inside it, its corners rounded
by `round`: the fill between the rectangle's outline and one `thick` in
from it. -/
def frame (left top : Offset) (width height round thick : Pixels) (color : UInt32) : Shape :=
  .fill (rounded left top width height round
    ++ roundedBack (left + thick) (top + thick) (width - thick - thick) (height - thick - thick) (round - thick)) color

/-- A circle's outline centered at `(cx, cy)` with radius `r`, approximated by
four cubic Bézier arcs (`κ ≈ 0.552`). -/
def circle (cx cy : Offset) (r : Pixels) : List Segment :=
  let k : Pixels := r.part 552 1000
  [.move ⟨cx, cy - r⟩,
   .curve ⟨cx + k, cy - r⟩ ⟨cx + r, cy - k⟩ ⟨cx + r, cy⟩,
   .curve ⟨cx + r, cy + k⟩ ⟨cx + k, cy + r⟩ ⟨cx, cy + r⟩,
   .curve ⟨cx - k, cy + r⟩ ⟨cx - r, cy + k⟩ ⟨cx - r, cy⟩,
   .curve ⟨cx - r, cy - k⟩ ⟨cx - k, cy - r⟩ ⟨cx, cy - r⟩,
   .close]

/-- A polyline or closed polygon outline from a list of points. -/
def polyline (pts : List Point) (closed : Bool := false) : List Segment :=
  match pts with
  | [] => []
  | p :: rest => .move p :: rest.map .line ++ (if closed then [.close] else [])

end Deui
