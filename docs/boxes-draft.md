# Boxes: a draft

Nothing here is built. These are types to read and argue with, for
replacing the editor's layout, which today is text in lines
(`Deui.Fit.Doc`: spans in rows and columns, laid into `Line`s). They
type-check against the code as it is, with the functions that do the
work left without bodies.

The model is the Rust version's: boxes measured by width, ascent and
descent; rows, columns and layers; forms in order of preference; a leaf
that asks for room and draws once it knows the room it got; and the arrow
keys' stops folded from the layout that was chosen, never from where
things landed.

## 1. Boxes

A projection gives a `Box`. There is one kind of leaf: the room it asks
for, and a function from the room it's given to the shapes it draws
there. Text is a shape. What can be chosen is a box with a mark on it
(`Occ`, as now: the path, and whether it's a value, a hole, a place to
add).

```lean
/-- A box's size, in the display's pixels: how wide it is, how far it
reaches above its baseline, and how far below. -/
structure Extent where
  width : Nat
  ascent : Nat
  descent : Nat
  deriving DecidableEq, Inhabited

def Extent.height (e : Extent) : Nat := e.ascent + e.descent

/-- How many of the display's pixels a unit is: `pixels` to every `per`
units, which is how a system says it (Windows in 96ths, Wayland in
120ths). -/
structure Density where
  pixels : Nat
  per : Nat
  deriving DecidableEq, Inhabited

/-- A length a projection states, in pixels, to the nearest. Every length
goes through here before it's in a box, a font's size too. -/
def Density.px (d : Density) (units : Nat) : Nat :=
  (units * d.pixels + d.per / 2) / d.per

/-- A point in a box, in pixels from the left end of its baseline: right,
and down. -/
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

/-- Something drawn in a box. Text is one of them: a leaf can hold several
runs of it beside other shapes. -/
inductive Shape where
  | fill (outline : List Segment) (color : UInt32)
  | stroke (outline : List Segment) (thick : Nat) (color : UInt32)
  /-- Text, the left end of its baseline at `start`. -/
  | text (start : Point) (font : Deui.Font) (size color : UInt32) (text : String)
  deriving DecidableEq, Inhabited

/-- How a row lines its boxes up. -/
inductive Align where
  /-- Baselines level. -/
  | baseline
  | center
  deriving DecidableEq, Inhabited

/-- What a projection gives: boxes, and how they're put together. -/
inductive Box where
  /-- Something drawn. `asks` is the room it wants, which layout reads
  before anything has a place. `draw` gives its shapes for the room it
  was given, which is never less than it asked: a bar asks for no width
  and draws across what its column gives it. -/
  | leaf (asks : Extent) (draw : Extent → List Shape)
  /-- Side by side, `gap` of empty room apart. -/
  | row (align : Align) (gap : Nat) (kids : List Box)
  /-- Side by side, their tops level. Its baseline is `on`'s. -/
  | rowTop (gap : Nat) (before : List Box) (on : Box) (after : List Box)
  /-- One under another, `gap` of empty room apart. Its baseline is
  `on`'s. -/
  | column (gap : Nat) (above : List Box) (on : Box) (below : List Box)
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

/-- How far a font reaches above the baseline. The native side knows it;
the library doesn't give it yet. -/
opaque ascent (font : Deui.Font) (size : UInt32) : Nat

/-- Text on the baseline. Its size is the font's to say, and this is the
one place that asks. -/
def Box.text (font : Deui.Font) (size color : UInt32) (s : String) : Box :=
  .leaf ⟨font.width size s, ascent font size, font.height size - ascent font size⟩
    fun _ => [.text ⟨0, 0⟩ font size color s]

/-- Shapes, in a size the drawing says, the same whatever room it gets. -/
def Box.drawing (extent : Extent) (shapes : List Shape) : Box :=
  .leaf extent fun _ => shapes

/-- Room, with nothing drawn. -/
def Box.space (extent : Extent) : Box :=
  .leaf extent fun _ => []

/-- A bar on the baseline, `thick` tall, as wide as the room it's given. -/
def Box.bar (thick : Nat) (color : UInt32) : Box :=
  .leaf ⟨0, thick, 0⟩ fun given =>
    [.fill [.move ⟨0, 0⟩, .line ⟨given.width, 0⟩, .line ⟨given.width, -thick⟩,
      .line ⟨0, -thick⟩, .close] color]

/-- A fraction: the bar is the box whose baseline the column takes. -/
def fraction (over under : Box) (color : UInt32) : Box :=
  .column 2 [over] (.bar 1 color) [under]
```

Every size is a whole number of the display's pixels, so nothing lands
between two and adding up is exact. A projection states lengths in
units, and the display's density, an input like the width, turns each
into pixels in one place. A window moved to a display of another density
is laid out again.

Asking goes up and giving goes down. What a box asks for never depends
on what it's given, so sizes are settled in one pass up and one down,
with nothing to solve. `flow` is the one box whose height depends on the
width it's offered, and it turns into rows in a column on the way down,
before anything above it reads its height.

A column is the boxes above, the one whose baseline it takes, and the
boxes below, so there's no number saying which. `gap` is empty room
between neighbours and nothing more: a separator that's drawn or can be
chosen is a box among the others.

Of today's `Doc`: `row` is a row on the baseline, `col` a column,
`indent` padding on the left, `alt` an `either`. `hang`, and a row whose
part runs on under itself, are text's way of flowing and have no box:
a value is on one line, stacked, or in a `flow`.

## 2. Choosing

The width is read in one place. A box asks for a size, worked out from
its leaves up; choosing takes a width and makes every choice, and what's
left has none to make.

```lean
/-- The room a box asks for, worked out from its leaves up, with every `either` in its first form and every `flow`
on one line. -/
opaque Box.natural : Box → Extent

mutual
/-- Whether nothing in a box is left to choose: no `either`, no `flow`. -/
def Box.settled : Box → Bool
  | .leaf _ _ => true
  | .row _ _ kids => Box.allSettled kids
  | .rowTop _ before on after =>
    Box.allSettled before && on.settled && Box.allSettled after
  | .column _ above on below =>
    Box.allSettled above && on.settled && Box.allSettled below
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

instance : Inhabited Chosen := ⟨⟨.leaf default default, rfl⟩⟩

/-- The choices made for a width: each `either` its first form that
fits, each `flow` the lines it takes. -/
opaque choose (width : Nat) : Box → Chosen

/-- The room a chosen box asks for. -/
opaque Chosen.extent : Chosen → Extent
```

`Chosen` is a `Box` with the proof that nothing's left to choose, the
way `TreeStep` is a `Step`.

## 3. Navigation

The stops are worked out from what was chosen. `stops` takes a `Chosen`,
which has no rectangles in it and whose leaves haven't drawn, so it
can't read where anything is: that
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

/-- A column's lines: each box's, one after another. Its baseline's line
is `on`'s. -/
opaque Lines.under (above : List Lines) (on : Lines) (below : List Lines) : Lines

/-- A row's lines: its boxes' lines joined line by line, their baselines
level. -/
opaque Lines.beside (align : Align) : List Lines → Lines

/-- A top-level row's lines: its boxes' lines joined line by line from
the first. Its baseline's line is `on`'s. -/
opaque Lines.besideTops (before : List Lines) (on : Lines) (after : List Lines) : Lines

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
/-- Boxes with their places. It's a tree, as the boxes are, and each
thing in it is placed from the group it's in: when something grows, what
comes after it in each group up to the root moves by one offset, and
nothing inside what moved changes. -/
inductive Placed where
  /-- A leaf's shapes, drawn for the room it was given. No function is
  left: these can be compared. -/
  | shapes (room : Extent) (shapes : List Shape)
  /-- Something that can be chosen, and the room its box asked for: for
  the pointer, and for the outline of what's selected. -/
  | occ (occ : Occ) (room : Extent) (kid : Placed)
  /-- Each with where the left end of its baseline is from the left end
  of the group's. -/
  | group (kids : List (Point × Placed))
  deriving Inhabited

/-- A chosen box, placed. This is where a leaf's `draw` is called, once,
with the room the boxes around it give. -/
opaque place : Chosen → Placed

/-- A rectangle, with the baseline of what's in it. -/
structure Rect where
  x : Int
  y : Int
  extent : Extent
  deriving DecidableEq, Inhabited

/-- Each thing that can be chosen, with its rectangle from the root's
corner: the offsets added up on the way down. For scrolling to the
selection, and for looking at when something isn't where it's expected;
nothing keeps it. -/
opaque Placed.rects : Placed → List (Occ × Rect)
```

What each box gives the boxes in it:

- A column gives each the column's width, so a bar goes across.
- A row gives each the row's ascent and descent, so a bracket is as tall
  as what it's beside.
- Layers give each the whole.
- Padding gives what it's given, less itself.
- A mark gives what it's given. Its own rectangle, where a click chooses
  it and where it's outlined, is the room its box asked for, so it
  doesn't stretch.

The law this is for: no leaf draws for less room than it asked, in
width, ascent or descent.

From these: the scene, each leaf's shapes in a group at its offset;
where the pointer is, found on the way down by taking each offset off
it, the innermost `occ` whose room has it; the selection's outline, the
`occ` with its path; scrolling to it.

## What isn't decided

1. **A shape's points.** Layout is in whole pixels. A small curve's
   bends in whole pixels are coarse where a unit is one pixel. Nothing
   in layout adds a shape's points up, so they could be finer than a
   pixel without touching a law.
2. **Up and Down.** The Rust version goes to the first stop of the line
   above or below. This port goes to what's nearest the column. The
   draft takes the Rust version's.
3. **Text being typed.** A text leaf with the caret drawn over it, as
   now, or a leaf of its own.
4. **Where it's cut for derivatives.** Today each value is a frame with
   its own `Doc`, and `slot` stands for a kid's. Boxes need the same
   cut; what's kept for each piece would be its extent and its `Lines`.
5. **What's over the document.** The picker's card and the menus float
   over what's under them. The Rust version attaches one box to another
   with a function of where the first landed. Not in the draft.
6. **Drawing shapes.** The scene has fills, rings and labels. It needs
   an outline to fill. The native side fills glyphs' outlines already.
7. **Colours.** A shape takes a colour. Today's spans take a face, which
   the theme turns into one. One or the other, for text and shapes
   alike.
8. **A function in a leaf.** Two boxes can't be compared or printed,
   only what they draw once placed. If that's in the way, the other
   course is a few named ways to stretch in place of a function.
