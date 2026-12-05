# Boxes: a draft

Nothing here is built. These are types to read and argue with, for
replacing the editor's layout, which today is text in lines
(`Deui.Fit.Doc`: spans in rows and columns, laid into `Line`s). They
type-check against the code as it is, with every function left without a
body.

The model is the Rust version's: boxes measured by width, ascent and
descent; rows, columns and layers; forms in order of preference; drawing
and choosing done by a box once it has its rectangle; and the arrow
keys' stops folded from the layout that was chosen, never from where
things landed.

## 1. Boxes

A projection gives a `Box`. A leaf is text, a drawing, or room. What can
be chosen is a box with a mark on it (`Occ`, as now: the path, and
whether it's a value, a hole, a place to add).

```lean
/-- A box's size: how wide it is, how far it reaches above its baseline,
and how far below. -/
structure Extent where
  width : Nat
  ascent : Nat
  descent : Nat
  deriving DecidableEq, Inhabited

def Extent.height (e : Extent) : Nat := e.ascent + e.descent

/-- A point in a box, from the left end of its baseline: right, and down. -/
structure Point where
  x : Int
  y : Int
  deriving DecidableEq, Inhabited

/-- A piece of an outline. -/
inductive Segment where
  | move (to : Point)
  | line (to : Point)
  | curve (bend1 bend2 to : Point)
  | close
  deriving DecidableEq, Inhabited

/-- Something drawn in a box. -/
inductive Shape where
  | fill (outline : List Segment) (color : UInt32)
  | stroke (outline : List Segment) (thick : Nat) (color : UInt32)
  deriving DecidableEq, Inhabited

/-- What a box with nothing inside it is. -/
inductive Leaf where
  /-- Text on the baseline. Its size is the font's to say. -/
  | text (font : Deui.Font) (size : UInt32) (face : Face) (text : String)
  /-- Shapes, in a size the drawing says. -/
  | drawing (extent : Extent) (shapes : List Shape)
  /-- Room, with nothing drawn. -/
  | space (extent : Extent)
  deriving DecidableEq, Inhabited

/-- How a row lines its boxes up. -/
inductive Align where
  /-- Baselines level. -/
  | baseline
  /-- Tops level; the row's baseline is its `of`th box's. -/
  | top (of : Nat)
  | center
  deriving DecidableEq, Inhabited

/-- What a projection gives: boxes, and how they're put together. -/
inductive Box where
  | leaf (content : Leaf)
  /-- Side by side, `gap` apart. -/
  | row (align : Align) (gap : Nat) (kids : List Box)
  /-- One under another, `gap` apart; its baseline is its `of`th box's. -/
  | column (of : Nat) (gap : Nat) (kids : List Box)
  /-- One over another, in the same place. -/
  | layers (kids : List Box)
  | pad (left top right bottom : Nat) (kid : Box)
  /-- Side by side, going on to another line where one is full, as words
  do. -/
  | flow (gap lineGap : Nat) (kids : List Box)
  /-- Forms in order of preference: the first that fits the width, else
  the last. -/
  | either (forms : List Box)
  /-- The box is something that can be chosen: a value, a hole, a place
  to add. Its rectangle is where a click chooses it and where it's
  outlined when it is. -/
  | marked (occ : Occ) (kid : Box)
  deriving Inhabited
```

A fraction is a column of two boxes with a drawing of one filled
rectangle between them, where today it's the characters `────`.

Of today's `Doc`: `row` is a row on the baseline, `col` a column,
`indent` padding on the left, `alt` an `either`. `hang`, and a row whose
part runs on under itself, are text's way of flowing and have no box:
a value is on one line or it's stacked.

## 2. Choosing

The width is read in one place. A box has a natural size, worked out
from its leaves up; choosing takes a width and makes every choice, and
what's left has none to make.

```lean
/-- A leaf's size. -/
opaque Leaf.extent : Leaf → Extent

/-- A box's size with every `either` in its first form and every `flow`
on one line. -/
opaque Box.natural : Box → Extent

mutual
/-- Whether nothing in a box is left to choose: no `either`, no `flow`. -/
def Box.settled : Box → Bool
  | .leaf _ => true
  | .row _ _ kids => Box.allSettled kids
  | .column _ _ kids => Box.allSettled kids
  | .layers kids => Box.allSettled kids
  | .pad _ _ _ _ kid => kid.settled
  | .flow _ _ _ => false
  | .either _ => false
  | .marked _ kid => kid.settled

def Box.allSettled : List Box → Bool
  | [] => true
  | b :: rest => b.settled && Box.allSettled rest
end

/-- Boxes with every choice made: rows, columns and layers of leaves. -/
def Chosen := { b : Box // b.settled = true }

instance : Inhabited Chosen := ⟨⟨.leaf default, rfl⟩⟩

/-- The choices made for a width: each `either` its first form that
fits, each `flow` the lines it takes. -/
opaque choose (width : Nat) : Box → Chosen

/-- A chosen box's size. -/
opaque Chosen.extent : Chosen → Extent
```

`Chosen` is a `Box` with the proof that nothing's left to choose, the
way `TreeStep` is a `Step`.

## 3. Navigation

The stops are worked out from what was chosen. `stops` takes a `Chosen`,
which has no rectangles in it, so it can't read where anything is: that
navigation is the layout's structure and not its result is what the type
says, not something to keep to.

```lean
/-- The stops on one drawn line. `lead` are those before its first block,
a value whose contents take several lines. -/
structure Row where
  lead : List Path
  /-- The block's entry lines, counted up from the drawn line: where the
  values around it stop, without moving anything beside them down. -/
  entries : List (List Path) := []
  /-- The stops on the drawn line from the block on. -/
  drawn : List Path := []
  deriving DecidableEq, Inhabited

/-- A box's stops, by line, and which line its baseline is on. -/
structure Lines where
  baseline : Nat
  rows : List Row
  deriving DecidableEq, Inhabited

/-- A column's lines: each box's, one after another. -/
opaque Lines.under (of : Nat) : List Lines → Lines

/-- A row's lines: its boxes' lines joined line by line, their baselines
level. -/
opaque Lines.beside (align : Align) : List Lines → Lines

/-- A value's stop put before its contents: on their line if they take
one, else on an entry line above the block they are. -/
opaque Lines.enclosed (stop : Path) : Lines → Lines

/-- A chosen box's stops. It's given no rectangles: there are none yet. -/
opaque stops : Chosen → Lines

inductive Direction where
  | left | right | up | down
  deriving DecidableEq, Inhabited

/-- Where an arrow goes from a stop: left and right to the stop beside
it in reading order, on to the next line at a line's end; up and down to
the first stop of the line above or below. -/
opaque Lines.arrow (lines : Lines) (from_ : Path) : Direction → Option Path

/-- The places Tab goes through, in the order the boxes are in, a box
before what's inside it. -/
opaque tabStops : Chosen → List Occ
```

A list `[1, 2, 3]` on one line is one line of stops: the list, 1, 2, 3.
Right goes through them, and Down from any of them leaves for the line
below the list. Stacked, an element to a line, the list is a block: its
stop is on an entry line above the first element's, so the lines are the
list, then 1, then 2, then 3. Right goes through them in the same order,
and Down from the list goes into it, to 1. What's beside the block on
the list's line stays on the line it's drawn on.

`Row` is the Rust collector's shape without its saving of memory (it
keeps only each line's ends and the selection's neighbours). Each box's
`Lines` are made from its kids' alone, which is what makes this a
function with a derivative: a box that changes makes the lines again on
the way up to the root, and no further than they change.

## 4. Placing

```lean
/-- A rectangle, with the baseline of what's in it. -/
structure Rect where
  x : Int
  y : Int
  extent : Extent
  deriving DecidableEq, Inhabited

/-- What has a rectangle once boxes are placed. -/
inductive Placed where
  /-- A leaf, to draw there. -/
  | leaf (rect : Rect) (content : Leaf)
  /-- Something that can be chosen, there: for the pointer, and for the
  outline of what's selected. -/
  | occ (rect : Rect) (occ : Occ)
  deriving DecidableEq, Inhabited

/-- A chosen box with its top left at a point: what's drawn, and what
can be chosen, each with its rectangle. -/
opaque place (x y : Int) : Chosen → List Placed
```

From these: the scene, each leaf drawn at its rectangle; where the
pointer is, the innermost `occ` whose rectangle has it; the selection's
outline, the `occ` with its path; scrolling to it.

## What isn't decided

1. **Stretching.** A fraction's bar is as wide as its column, and a
   bracket as tall as what it's around. The Rust version offers a box
   more room when it's placed (`available_rect`) and a drawing with no
   width goes across what it's offered. Nothing above does that: a
   drawing says its own size. Whether a drawing may also be worked out
   from its rectangle (as many ticks as fit) is the same question.
2. **Units.** Whole pixels, as now, or something finer for curves.
3. **Up and Down.** The Rust version goes to the first stop of the line
   above or below. This port goes to what's nearest the column. The
   draft takes the Rust version's.
4. **Text being typed.** A text leaf with the caret drawn over it, as
   now, or a leaf of its own.
5. **Where it's cut for derivatives.** Today each value is a frame with
   its own `Doc`, and `slot` stands for a kid's. Boxes need the same
   cut; what's kept for each piece would be its extent and its `Lines`.
6. **What's over the document.** The picker's card and the menus float
   over what's under them. The Rust version attaches one box to another
   with a function of where the first landed. Not in the draft.
7. **Drawing shapes.** The scene has fills, rings and labels. It needs
   an outline to fill. The native side fills glyphs' outlines already.
