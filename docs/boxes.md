# Boxes

The editor's layout today is text in lines (`Deui.Fit.Doc`: spans in rows
and columns, laid into `Line`s). This is its replacement, after the Rust
version's: boxes measured by width, ascent and descent; rows, columns and
layers; forms in order of preference; a leaf that asks for room and draws
once it knows the room it got; and the arrow keys' stops folded from the
layout that was chosen, never from where things landed.

Sizes, choosing, placing, navigation and drawing are built, and an
example window uses them (`boxes_window`). The editor's forms are
written as boxes too, and `progred_boxes` is the editor drawn with them:
the same handlers, reading the boxes, with the caret, the picker's card,
the menus and the file cards. `progred` itself still draws from text in
lines, and nothing drawn as boxes has a derivative yet.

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
  box is something that can be chosen. A mark's room is what its box
  asked for, so an outline hugs what it's round; or, where the box says
  so (`given`), what it was given, so a gap between a column's boxes can
  be pressed across the column's whole width.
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

A shape is an outline filled, an outline stroked, text on its baseline,
or one side of a delimiter, by points in whole pixels. A delimiter (a
parenthesis, a bracket or a brace) is given the height to be drawn at,
as text is given its size, and its curve is made where glyphs' are, on
the native side (`native/delim.c`, after the Rust version's
`delim.rs`): a parenthesis's bow is finer than a pixel. The scene holds shapes
(`Scene.shape`), and `Placed.scene` is what's placed as a scene: a group
for each group and each leaf, at its place in the group it's in.
`Placed.marksAt` is the marks whose room the pointer is in, innermost
first, and `Placed.rooms` is every mark with where its room is, which is
what an outline is drawn round.

- `marksAt_rooms`: the marks at a point are the marks whose rooms hold
  it. A press inside something's outline finds it, and finds nothing
  whose outline it isn't inside.
- `revealed` is how far a page is scrolled for something to show.
  `revealed_same`: what shows already isn't scrolled. `revealed_shows`:
  what fits the window is all in it once revealed.

What a room holds (`Extent.holds`) is a definition: its left and top
edges and not its right and bottom. No law ties it to the shapes an
outline is drawn with.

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

## The editor's forms

`Progred/Form.lean` and `Progred/Boxed.lean`. `progred` doesn't draw
with them yet: `progred_boxes file.gid` is the editor drawn with them
(below), to use beside it and the Rust version.

**A form** (`Form`) is a value's own drawing with places for its kids:

```lean
inductive Form where
  | text (text : String) (face : Face) (mono : Bool := false)
  | line (path : Path) (text : String) (face : Face) (query : Bool := false)
  | frame | point | space (width : Nat)
  | strip (height : Nat) (place : Option Occ := none)
  | row (parts : List Form)
  | col (parts : List Form) (gap : Nat := 0) (on : Nat := 0)
  | indent (form : Form)
  | alt (flat stacked : Form)
  | around (delim : Delim) (form : Form)
  | marked (occ : Occ) (form : Form)
  | slot (i : Nat)
```

It's plain data, where a box holds a function, and `Form.box` makes its
boxes given its kids'. Text takes a face; a `Look` (the window's density
and the theme's color for each face) turns it into pixels and a color.
The text of a line that's typed in place (a text, a number, a name, or
a query in its place) is a form of its own (`line`), with the path of
what it's the text of: its box is marked as that text, which is where
the caret is drawn and where a press finds a place among its characters.

**The forms are cut per value** (`Boxed.shape`): a node of a part's tree
(`Progred/Derived/Tree.lean`) has its own form, from its label, the
definitions its keys look up, and the selection where it's at the node
or a step in. A `slot` is the kid's place among the value's own elements
or fields; where a value has none, the node draws the hole itself. That
is the cut `Progred/Derived/Forms.lean` makes for text in lines, and the
laws about which nodes an edit can change are the same ones, proved for
any forms (`Derived.owned_ok`): `Boxed.forms` is a part's tree of forms,
kept, and `forms_ok` its law. There's one definition of these forms; a
part's boxes from nothing (`Boxed.part`) are made from that tree.

What they draw is what `Progred/Display.lean` does for text in lines,
each written again: what was a line running on is a row, and what was
lines is a column. After the Rust version's:

- What's between delimiters is a row of the opening side, the content,
  and the closing side, and each side is drawn as tall as the row. A
  list stacked is one bracket down its left and one down its right.
- A list is its items on a line with commas, or one under another, 4
  apart, with half that before the first and after the last. The commas
  and the gaps are the places to add an item (`Elements`): a comma is
  marked as the place between its two items, and a gap is a `strip`,
  marked across the width the column gives it. Before the first item on
  a line and after the last, the place is a point with no width, reached
  by Tab.
- A record's fields are on a line with commas, or one under another, 2
  apart; stacked, a field is its label and then its value beside it, or
  under it and set in by 20 where that doesn't fit (`hug`). So a
  document of records in records goes down the page and not off its
  right.

**The arrow keys' stops.** A mark is the text of a line, or an
occurrence and whether the keys stop there:

```lean
inductive Mark where
  | occ (occ : Occ) (stop : Bool)
  | text (path : Path)
```

They stop where the form draws something of its own (`Form.own`), which
is the rule the text in lines has. `progred_boxes
check` compares the two for each part of a document, at two widths and
with each of the selections its occurrences give: the same occurrences
are stops, as often. It holds for the two examples here and the Rust
version's example files.

**The selection, moved by what's drawn** (`Progred/Moves.lean`). What an
occurrence selects and which occurrence a selection is are the editor's
as they were (`Model.select`, `Model.isSelected`). Where the stops come
from is the boxes chosen:

- `arrowed`: the arrow keys, through `Chosen.stops`. The stops are the
  values and holes that draw something of their own, and what's selected
  whatever it is, so the arrows go on from it.
- `tabbed`: Tab, through the marks in the order the boxes are in, to the
  next hole, place in a list, record's end or place for an entry.
- `pressed`: a press selects the innermost occurrence under the pointer
  that draws something of its own (`marksAt`), and a press on nothing
  selects nothing. On a line of text the press is the text's (below).
  `under` is that occurrence and its room, for showing what the pointer
  is on.
- `outlines`: the selection's outline, round its room: 2 out from it,
  corners rounded by 4, washed and ringed, after the Rust version's. It
  takes no room and is drawn under the page.

The arrows and Tab read no places. A press, an outline and the caret
do, and nothing else.

**Against the text in lines** (`progred_boxes walk`): pressed from
nothing selected until they stop, Right and Tab go through the same
selections by boxes as by lines, and Left takes each Right back. Tab's
order is the same. Right's isn't, and isn't meant to be: by boxes a
value comes before what's in it, where by lines it came where its own
text starts, so an evaluation `(1 + 2) → …` is now before its expression
and was after it. That's so on the two examples here and 29 of the
Rust version's example files; its two longest weren't walked to the end. Up and Down go by the Rust version's rule, to the
first stop of the line above or below, and a value on several lines has
a line of its own above them: Up from inside a stacked lambda's first
line goes to the lambda, and Up again leaves it.

**What it costs from nothing** (`progred_boxes time`): the tour is 367
boxes once chosen, and takes 0.35 ms to make its boxes, 0.08 to choose,
0.15 to place and make a scene. A list of 20,000 numbers takes 1.1 s to
make its boxes and 0.07 to choose. The Rust version's `toolpaths.gid`,
records nested deep, 18,964 boxes once chosen: 0.02 s to make them and
0.30 to choose. Choosing is what grows with depth: a box doesn't keep
what it asks for, so each choice on the way down asks all that's under
it again.

## The editor, drawn as boxes

`Progred/Window.lean`, `Progred/Cards.lean`, and the rest of
`Progred/Moves.lean`. `progred_boxes file.gid` is the editor in a window
drawn this way: everything `progred` does, by the same handlers.

**The handlers read what's drawn through one value.** What a key does to
the document and the selection is `Progred/Editing.lean`'s, as it was.
What those handlers ask of a layout is three things:

```lean
structure Reading where
  drawn : Model → Bool
  step : Model → (forward tab start : Bool) → Model
  line : Model → (down : Bool) → Model
```

whether a model's selection is drawn somewhere, where an arrow or Tab
takes it, and where Up or Down does. `Reading.ofLines` answers from the
text in lines, for `progred`; `Boxed.reading` answers from the boxes
chosen, by `arrowed` and `tabbed`. A press in text is told the same way:
`Model.pressedText` and `Model.draggedTo` take where the text's carets
stand and how far along it the pointer is, and each editor says that
from what it drew.

**Text being typed.** The caret is the selection: a selected line has
one. Its text's room is found by its mark (`textRoom`), HarfBuzz says
where the carets stand in it (`Font.caretsAt`), and the caret and the
wash on what's selected of the text are shapes drawn under the page over
that room (`caretShapes`), as the outline is. Moving the caret lays
nothing out. A press puts the caret at the nearest place, a second
selects the word and a third the line, and the pointer held down and
moved selects as far as it goes: `Deui.Field`'s rules, as before.
Where something's being typed in, its outline is a ring with no wash, to
show where the text ends.

**What's over the document** (`Progred/Cards.lean`) is each a box of its
own, not a part of the page's and not a new kind of box: the card of
offers, the menu bar, the menu that's open, and the card a prompt asks
on. Their boxes are marked with what a press on them is, in the words
the handlers are told it in:

```lean
inductive Target where
  | offer (index : Nat)
  | menu (on : Nat)
  | prompt (on : Nat)
```

The window places each from the room of what it's for (`Window.laid`):
the offers under the caret, the menu under its heading's room in the
bar, a prompt across the window's middle. A press goes to the topmost
of them it's on, and else to the page. A card's width is worked out
before its rows are made, so a row is a leaf as wide as the card that
draws its text at both ends.

**The window** (`Progred/Window.lean`) is the editor's state and what of
the window isn't the editor's:

```lean
structure Window where
  m : Model
  d : Density
  width : Pixels
  height : Pixels
  scroll : Offset := 0
  pointer : Option Point := none
```

`Window.respond` answers an event: the window's size, density, pointer
and wheel are its own, and the rest goes to the handlers, as
`Editor.event` sends it. `Window.settled` is what follows: a selection
that isn't drawn rests on the nearest thing above it that is, or nothing
is selected, and the window scrolls to a selection that was asked to be
shown (`revealed`). `Window.scene` is the page, with the outlines and
the caret under it, then the bar and the cards. Files, the clipboard and
what Lean gives come in as edits from outside, as they do for `progred`
(`Outside.edits`).

**Checked by running it.** `progred_boxes play file.gid steps` plays
keys and the pointer with no window and says what's selected after each:
on the tour, the steps `progred_play` is checked with leave the same
selections. `progred_boxes fuzz file.gid runs seed` plays forty steps at
random a run and says where a handler left the selection somewhere that
isn't drawn: none in 300 runs on the tour and 100 on the projections
example. With holes made to draw nothing, every run is caught.

**What's not proved here.** The editor's law that the selection is
always somewhere drawn (`play_grounded`) is about the text in lines.
For the boxes it holds by `settled`, which lands a selection that isn't
drawn, and the fuzz looks for handlers that leave one to be landed; the
law itself is to be stated when the editor draws from boxes. Nothing
ties what `Form.own` marks as a stop to what the text in lines does but
`progred_boxes check`.

**What isn't the Rust version's, or isn't there.** The forms that
aren't raw (an evaluation, a lambda, a call, a section) stack as this
editor's did, as columns. The window lays everything out again at every
event and every drawing: nothing here has a derivative, and nothing's
kept.

## What isn't decided

1. **A shape's points.** Layout is in whole pixels, and so are a
   shape's points. A corner rounded by 4 pixels is one curve with bends
   on whole pixels, and looks right at 1 and at 1.5. Nothing in layout
   adds a shape's points up, so they could be finer than a pixel without
   touching a law, if something drawn needs it. A delimiter's curve did,
   and it's a shape of its own whose points are made on the native side,
   as a glyph's are.
2. **Where it's cut for derivatives.** Today each value is a frame with
   its own `Doc`, and `slot` stands for a kid's. A `Form` is cut the
   same way. What's kept for each piece would be its extent and its
   `Lines`, and a kept extent is also what stops choosing from asking
   again (above).
3. **What a box asks for, kept.** Apart from derivatives, a box could
   hold what it asks for with the proof that it's that, so choosing asks
   once. Not done: it's the same thing the cut for derivatives keeps.
4. **A function in a leaf.** Two boxes can't be compared or printed,
   only what they draw once placed. The editor's forms are compared as
   `Form`s, before they're boxes. If that isn't enough, the other course
   is a few named ways to stretch in place of a function.

## What was decided

- **What's over the document** is boxes of its own, placed by the window
  from the room of what each is for, as the selection's outline is. The
  Rust version attaches one box to another with a function of where the
  first landed; here nothing in a box depends on where another landed,
  and there's no new kind of box.
- **A mark's room** is what its box asked for, unless the box says it's
  what it was given (`Box.marked`'s `given`). A gap between a stacked
  list's items is the one thing that says so.
