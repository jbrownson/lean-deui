# Boxes

The editor's layout today is text in lines (`Deui.Fit.Doc`: spans in rows
and columns, laid into `Line`s). This is its replacement, after the Rust
version's: boxes measured by width, ascent and descent; rows, columns and
layers; forms in order of preference; a leaf that asks for room and draws
once it knows the room it got; and the arrow keys' stops folded from the
layout that was chosen, never from where things landed.

Sizes, choosing, placing, navigation and drawing are built, and an
example window uses them (`boxes_window`). The editor still draws from
text in lines.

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

## Navigation

`Deui/Stops.lean`. The stops are worked out from what was chosen:
`Chosen.stops` takes a `Chosen`, which has no places in it and whose
leaves haven't drawn, so it can't read where anything is. That
navigation is the layout's structure and not its result is what the type
says, not something to keep to.

It's the Rust version's fold (`navigation/logical.rs`) as a function.
Marked boxes are the stops, and the view says which marks are
(`stopOf`). A column's lines are its boxes' one after another; a row's
are its boxes' joined line by line, their baselines' lines to each
other. A value comes before what's inside it: on the same line where
what's inside takes one, and on an entry line above where it takes
several, which moves nothing beside it.

A list `[1, 2, 3]` on one line is one line of stops: the list, 1, 2, 3.
Stacked, the lines are the list, then 1, then 2, then 3. With a label to
the right of the stacked list they're the list, then 1 and the label,
then 2, then 3: Right goes list, 1, label, 2.

Tab goes through the marks the view says are places (`tabOf`), in the
order the boxes are in, a box before what's inside it.

**The laws.**

- `stops_all`: every stop is in the lines once. In reading order are
  the stops the box marks, each as often as it's marked, and no others.
- `arrows_reading`: Left and Right go through every stop in reading
  order. From a stop, Left is the stop before it and Right the stop
  after.
- `arrows_lines`: Up and Down go to the first stop of the line above or
  below.

Where it isn't the Rust version's:

- **It keeps every stop.** The Rust collector keeps each line's ends
  and the selection's neighbours and drops the rest as it passes, to
  save memory in a frame it builds sixty times a second. Here the lines
  are a value, and what's kept of them will be kept with a proof.
- **A value that draws its own stop** inside it (a number's digits after
  its name) has no second one in the Rust version, which notices the
  stop inside. Here the view says which of the two marks is the stop.

A column's baseline line is counted in lines of stops, so a box with no
stops in it, a fraction's bar, counts for none, and what's beside the
fraction is on the denominator's line. The Rust version does the same.

## Drawing

`Deui/Shape.lean`, `Deui/Placed.lean`, and the native side
(`native/screen.c`).

A shape is an outline filled, an outline stroked, or text on its
baseline, by points in whole pixels. The scene holds shapes
(`Scene.shape`), and `Placed.scene` is what's placed as a scene: a group
for each group and each leaf, at its place in the group it's in.
`Placed.marksAt` is the marks whose room the pointer is in, innermost
first.

A stroke is centred on its outline, so a border one pixel wide drawn as
a stroke along whole pixels would lie half in each of two. A border is a
fill between two outlines (`frame`): all of it on whole pixels.

**A window in pixels.** `Window.open … (pixels := true)` gives a window
that measures in the display's pixels: the scene is drawn as it is, the
pointer and the window's size come in pixels, and the window says its
density (`Window.density`, and the `density` event when it changes, as
when the window goes to another display). The density is the system's
scale for what's shown, which on some systems comes as more pixels to a
unit and on others as a factor with a pixel to a unit; either way it's
pixels to a stated unit. The size a window is opened at is in units.

`boxes_window` (`Examples/Boxes.lean`) is a page in such a window: a
heading in two sizes on one baseline, a paragraph in a `flow`, and a list
of lists, each an `either` of one line or stacked. The arrows and Tab
move what's chosen through `Chosen.stops` and `Chosen.tabStops`, a click
chooses through `marksAt`, and the width settles the forms. It was run
under Xvfb at a density of 1 and of 1.5. It draws from nothing after each
event; nothing of the boxes has a derivative yet.

The one law here is `Shape.moved_moved`: moving a shape twice is moving
it once by both, which is why the screen may move what it keeps by
adding.

**What's there only until the editor moves.** A window measures one of
two ways, because the editor's lengths are still bare numbers in the
system's units and the screen scales them. A group's place in the scene
and what a `translate` moves by are 32-bit numbers, as the fills, labels
and rings from before are, and a shape's points are `Offset`s. When the
editor draws from boxes there's one way to measure, the scene is groups
and shapes, and its numbers are pixels by their type.

## What isn't decided

1. **A shape's points.** Layout is in whole pixels, and so are a
   shape's points. A corner rounded by 4 pixels is one curve with bends
   on whole pixels, and looks right at 1 and at 1.5. Nothing in layout
   adds a shape's points up, so they could be finer than a pixel without
   touching a law, if something drawn needs it.
2. **Up and Down.** The Rust version goes to the first stop of the line
   above or below, and so do the boxes. The editor today goes to what's
   nearest the column.
3. **Text being typed.** A text leaf with the caret drawn over it, as
   now, or a leaf of its own.
4. **Where it's cut for derivatives.** Today each value is a frame with
   its own `Doc`, and `slot` stands for a kid's. Boxes need the same
   cut; what's kept for each piece would be its extent and its `Lines`.
   What it costs from nothing, tried by putting the editor's frames
   through boxes span by span (a trial, not in the repository): the
   tour's 1,137 boxes are chosen, placed and made a scene in 0.2 ms; a
   list of 20,000 items is 480,014 boxes that way, and takes 17 ms to ask, 37 to
   choose, 97 to place and make a scene, and 19 for the stops. So an
   ordinary document could be laid out whole at every key, and a long
   one can't.
5. **The forms, as boxes.** The same trial drew the tour as the editor
   draws it wherever a form is on one line. Stacked forms came out
   wrong, as they must: a row of text goes on from where the part before
   ended, and its later lines start back at the row's left, and a row of
   boxes is boxes side by side. The forms in `Progred/Display.lean` have
   to say their stacked ways as columns and rows of boxes, as the Rust
   version's do; they can't be carried over.
6. **What's over the document.** The picker's card and the menus float
   over what's under them. The Rust version attaches one box to another
   with a function of where the first landed. Not in the draft.
7. **Colours.** A shape takes a colour. Today's spans take a face, which
   the theme turns into one. One or the other, for text and shapes
   alike.
8. **A function in a leaf.** Two boxes can't be compared or printed,
   only what they draw once placed. If that's in the way, the other
   course is a few named ways to stretch in place of a function.
