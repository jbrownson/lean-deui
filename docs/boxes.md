# Boxes

The editor's layout today is text in lines (`Deui.Fit.Doc`: spans in rows
and columns, laid into `Line`s). This is its replacement, after the Rust
version's: boxes measured by width, ascent and descent; rows, columns and
layers; forms in order of preference; a leaf that asks for room and draws
once it knows the room it got; and the arrow keys' stops folded from the
layout that was chosen, never from where things landed.

The first part is built and nothing uses it yet. The editor still draws
from text in lines.

## What's built

`Deui/Pixels.lean` and `Deui/Box.lean`. Read the types and the laws
there; this says what they are.

**Pixels.** Every size is a whole number of the display's pixels, so
adding up is exact and nothing lands between two. `Pixels` can't be made
from a number: one comes from the density (`Density.px`, a stated length
to the nearest pixel), from a font measuring text, or from the system
saying something in pixels. A length nobody scaled doesn't compile.

**A box** (`Box`) is a leaf, boxes put together, or a choice.

- A leaf is the room it asks for and a function from the room it's given
  to its shapes. Text is a shape among fills and strokes.
- A row is side by side, baselines or middles level. A row with tops
  level and a column are the boxes before, the one whose baseline is
  taken, and the boxes after.
- `layers` is one over another; `pad` is room around; `marked` says the
  box is something that can be chosen.
- `either` is preferred forms in order and a last form; `flow` is side
  by side, going on to another line where one is full.

**Asking goes up and giving goes down.** `Box.natural` is what a box asks
for, from its leaves up. `Box.choose` takes the room and the ribbon and
makes every choice; its result is a `Chosen`, a box with the proof that
nothing is left to choose. `Chosen.place` gives every leaf its room, has
it draw, and gives back a tree in which each thing is placed from the
group it's in. What a box asks for never depends on what it's given.

What each box gives the boxes in it: a column, its width; a row, its
height; layers, the whole; padding and a mark, what they were given. A
group gives by its own size whatever it was given itself, as the Rust
version does.

**The laws.**

- `choose_first`: what fits is left as it asks to be. Where a box asks
  for no more than the room and the ribbon, every `either` in it takes
  its first form and every `flow` stays on one line.
- `choose_fits`: what can fit does. Where the least a box can come to is
  within the room and the ribbon, the box chosen is within the room.
- `choose_settled`, in `Chosen`'s type: choosing leaves nothing to
  choose. `choose_same`: choosing again changes nothing.
- `least_le_natural`: the least a box can come to is no more than it
  asks for.
- `place_guarded`: no leaf draws for less room than it asked. Said as:
  have every leaf draw nothing where it's given less than it asked, and
  what's placed is the same.

No law says that a column gives its width or a row its height: a row
that gave each box only its own height would pass them all. What's
proved is that nothing is given less than it asked.

## Where it isn't the Rust version's

- **An `either` has a last form by its type**, so there's no empty one.
- **The least an `either` can come to** counts its preferred forms as
  they ask to be, with what its last form can come to. The Rust version
  takes the least of every form's least, and a preferred form is only
  ever taken as it asks to be, so that's less than it can come to.
- **The ribbon is given once**, with the room, not held by each choice.
- **Nothing is centred across.** The Rust version has a wrapper that
  puts a box in the middle of the room it's given; a fraction's
  numerator needs it. A leaf here is given room and can't hand it to a
  box. It wants a box that places its kid in what it's given.

## Navigation: a draft, not built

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
