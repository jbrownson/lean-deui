# Boxes

The editor's layout was text in lines (spans in rows and columns, laid
into lines). This is what replaced it, after the Rust version's: boxes
measured by width, ascent and descent; rows, columns and layers; forms
in order of preference; a leaf that asks for room and draws once it
knows the room it got; and the arrow keys' stops folded from the layout
that was chosen, never from where things landed.

`progred` draws from boxes, and the text in lines is deleted: its
layout (`Deui/Fit.lean`, `Deui/Text.lean`), the projection onto it, the
lines view and its laws. The handlers are the ones they were, reading
the boxes. The page is kept between events, part by part and, inside a
part, value by value, with the law that what's kept is what laying it
all out from nothing gives (below, "Value by value" and "The page,
kept"); and the law that the selection is always somewhere that's drawn
is stated and proved of the window that draws the boxes ("The editor,
drawn as boxes").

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

**Found without looking everywhere.** A group of what's placed says how
many marks are in it and the room everything in it was given:

```lean
structure Reach where      -- from the left end of a baseline: how far left and right, above and below
  left : Offset
  right : Offset
  top : Offset
  bottom : Offset
structure Measure where
  marks : Nat
  reach : Option Reach     -- none: there's nothing

| group (measure : Measure) (kids : List (Point × Placed M))   -- in `Placed`

def Placed.roomAt (n : Nat) : Placed M → Option (M × Point × Extent)        -- the mark at a position, by the counts
def Placed.roomsAt (p : Point) : Placed M → List (M × Point × Extent)       -- the marks at a point, by the reaches
def Placed.cut (top bottom : Offset) : Placed M → Placed M                  -- what shows between two heights
```

Each goes only into the groups what it's after is in. `Placed.sound`
says every group's measure is what the things in it come to, and what
`Box.place` gives is (`Box.place_sound`). For such:

- `roomAt_rooms`: the mark found at a position is the one
  `Placed.rooms` has there.
- `roomsAt_rooms`: the marks found at a point are the marks whose rooms
  hold it, the innermost first.
- `cut_rooms`, `cut_leaves`: what's cut to two heights has every mark
  and every leaf whose room shows between them, where it was, and none
  that wasn't there.

"Shows" is by the room a leaf was given, not by its shapes: a leaf that
draws outside its room, with the room out of sight, isn't drawn. The
window asks for a little more than it shows.

A stroke is centred on its outline, so a border one pixel wide drawn as
a stroke along whole pixels would lie half in each of two. A border is a
fill between two outlines (`frame`): all of it on whole pixels.

**A window is in pixels.** A window (`Window.open`) measures in the
display's pixels: the scene is drawn as it is, the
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
event.

The one law here is `Shape.moved_moved`: moving a shape twice is moving
it once by both, which is why the screen may move what it keeps by
adding.

**One way to measure.** A scene (`Deui/Scene.lean`) is shapes, targets
and groups:

```lean
inductive Scene where
  | target (at_ : Point) (width height : Pixels) (tag : UInt32)
  | group (at_ : Point) (children : List Scene)
  | shape (s : Shape)
```

A group's place, a target's place and size, and what an edit moves by
(`SceneEdit.translate`, `shift`) are `Point`s and `Pixels`, as a shape's
points are: nothing in a scene is a bare number but a color and a tag.
The to-do examples state their lengths in units and scale them by their
window's density, as `progred` and `boxes_window` do. They're made for
the density and the size their window opened with, and don't follow a
change of either.

What still counts in bare whole numbers is the scrolled list under the
to-do examples (`Deui/Scroll.lean`, `Deui/Drawing.lean`): a row's height
is a `Nat` and how far it's scrolled an `Int`, and `Deui/Drawn.lean`
turns those into `Offset`s where it makes the scene.

## The editor's forms

`Progred/Form.lean` and `Progred/Boxed.lean`: what `progred` draws.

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
or fields; where a value has none, the node draws the hole itself. The
laws about which nodes an edit can change are `Progred/Derived/Own.lean`'s,
proved for any forms cut this way (`Derived.owned_ok`): `Boxed.forms` is
a part's tree of forms, kept, and `forms_ok` its law. There's one definition of these forms; a
part's boxes from nothing (`Boxed.part`) are made from that tree.

What they draw is after the Rust version's:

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
is the rule the text in lines had. Before that was deleted the two were
compared for each part of a document, at two widths and with each of
the selections its occurrences give: the same occurrences were stops,
as often, on the two examples here and the Rust version's example
files.

**The selection, moved by what's drawn** (`Progred/Moves.lean`). What an
occurrence selects and which occurrence a selection is are the editor's
as they were (`Model.select`, `Model.isSelected`). Where the stops come
from is the boxes chosen, part by part ("The page, kept", below):

- `arrowed`: the arrow keys, through each part's `Chosen.stops`, one
  part's lines after another's. The stops are the values and holes that
  draw something of their own, and what's selected whatever it is, so
  the arrows go on from it.
- `tabbed`: Tab, through the marks in the order the boxes are in, to the
  next hole, place in a list, record's end or place for an entry.
  `Piece.seek` skips repeated drawings of a field because the selection
  lands on its first drawing. Both directions use that same position.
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

**Against the text in lines**, before it was deleted: pressed from
nothing selected until they stopped, Right and Tab went through the same
selections by boxes as by lines, and Left took each Right back. Tab's
order was the same. Right's wasn't, and isn't meant to be: by boxes a
value comes before what's in it, where by lines it came where its own
text starts, so an evaluation `(1 + 2) → …` is before its expression and
was after it. That was so on the two examples here and 29 of the Rust
version's example files; its two longest weren't walked to the end. Up
and Down go by the Rust version's rule, to the first stop of the line
above or below, and a value on several lines has a line of its own
above them: Up from inside a stacked lambda's first line goes to the
lambda, and Up again leaves it.

**What it costs from nothing** (`progred_measure`): the tour is 366
boxes once chosen, and takes 0.5 ms to make its boxes, 0.09 to choose,
0.15 to place and make a scene. A list of 20,000 numbers, 160,007 boxes:
0.05 s to make them, 0.04 to choose, 0.09 to place. The Rust version's
`toolpaths.gid`, records nested deep, 18,963 boxes once chosen: 0.02 s
to make them, 0.29 to choose, 0.05 to place. Choosing a box whole is
what grows with depth: a box doesn't keep what it asks for, so each
choice on the way down asks all that's under it again. Chosen value by
value (next), each value's size is kept and the same document takes
0.08 s for all of it.

## Value by value

`Deui/Slots.lean` and `Deui/Nested.lean`. A tree of values has boxes:
each node's own, with its kids' boxes in places in them. Chosen and
placed whole, any change chooses and places all of it again. Here each
value keeps what it did, and is asked again only if it changed or is
asked something else.

**A slot** is one more kind of box:

```lean
| slot (i : Nat) (asks : Extent) (least : Pixels)   -- in `Box`
def Box.fill (kid : Nat → Option (Box M)) : Box M → Box M
```

It's the place for another value's boxes, and says the room that value
asks for and the least width it comes to. `Box.fill` puts boxes in the
slots. Left as it is, a slot stands for its kid as two sizes: the room
it asks for where that fits, else its least width. So every law above
holds of a box with slots in it, and a box filled asks for what it
asked and comes to the least it came to, where its slots said truly
(`fill_natural`, `fill_least`).

**Each value's own boxes** are made with a slot for each kid:

```lean
structure Sized (M : Type) where
  box : Box M        -- its own boxes, a slot where each kid goes
  asks : Extent      -- the room they ask for
  least : Pixels     -- the least width they come to

def sizes (own : L → List (Box M) → Box M) (t : Tree L) : Tree (Sized M)
def whole (own : L → List (Box M) → Box M) (t : Tree L) : Box M

structure Plain (own : L → List (Box M) → Box M) : Prop   -- `own` only puts its kids' boxes in places
theorem sizes_whole (plain : Plain own) (t : Tree L) :
    (Tree.top (sizes own t)).asks = (whole own t).natural ∧ (Tree.top (sizes own t)).least = (whole own t).least
```

`own` is the function that made a node's boxes from its kids' before;
nothing about it changes. Given a slot for each kid in place of the
kid's boxes, it makes the value's own boxes, and those are made again
only when a kid's size changes, not when anything else in the kid does
(`sizes` is a fold kept at every node). `whole` is the tree's boxes as
one box, as before. `Plain own` says `own` looks at nothing in the
boxes it's given: with slots it makes boxes that have those slots and
no others, and filled they're what it makes of the kids' boxes. The
editor's forms are (`boxed_plain`).

**What a value chose, and where it was put**:

```lean
structure Choice (M N : Type) [Notes M N] where     -- what a value chose, asked for a room and a ribbon
  room : Pixels
  ribbon : Pixels
  made : Box M        -- its own boxes chosen; each slot says which kid asked it holds, and that kid's room
  full : Box M        -- its boxes chosen, whole
  extent : Extent
  asked : List Nat    -- which of the value's kids each kid asked is
abbrev Chose (M N : Type) [Notes M N] := Tree (Choice M N)   -- and under it what each kid asked chose

structure Place (M : Type) where      -- where a value was put, given a room
  given : Extent
  placed : Placed M   -- its chosen boxes placed, whole
  slots : List Nat
abbrev Put (M : Type) := Tree (Place M)

def Chose.of (t : Tree (Sized M)) (room ribbon : Pixels) : Chose M N
def Put.of : Chose M N → Extent → Put M
```

Choosing a value's own boxes goes as `Box.choose` does, and at a slot
asks the kid there to choose for the room it's left (`Box.chooseBy`);
placing asks each kid to place itself in the room its slot is given
(`Box.placeBy`). A kid that fits is always asked for its own width,
which by `choose_first` chooses what any room it fits in would: so a
value that fits before and after a change around it is asked the same
thing, and answers what it answered.

```lean
theorem Chose.of_full (plain : Plain own) (t : Tree L) (room ribbon : Pixels) :
    (Tree.top (Chose.of (sizes own t) room ribbon)).full = (whole own t).choose room ribbon
theorem Put.of_placed (plain : Plain own) (t : Tree L) (room ribbon : Pixels) (given : Extent) :
    (Tree.top (Put.of (Chose.of (sizes own t) room ribbon) given)).placed =
      ((whole own t).choose room ribbon).place given
```

What comes of it value by value is the whole chosen and placed.

**Kept between edits.** A value asked again is asked with what's known
of it from before: the value as it was, what it chose, where that was
put, and the edits of it since.

```lean
structure Hint (L M N : Type) [Notes M N] where
  tree : Tree (Sized M)
  chose : Chose M N
  put : Option (Put M)
  run : List (Tree.Edit L)

def Fit.again : Option (Hint L M N) → Tree (Sized M) → Pixels → Pixels → Fit M N   -- a `Fit` is what was chosen, and how it's put
def Put.again : Put M → Chose M N → Extent → Put M

theorem Fit.again_of (own) (t : Tree (Sized M)) (hint : Option (Hint L M N)) :
    (∀ h, hint = some h → h.Sound own t) → ∀ room ribbon, Fit.again hint t room ribbon = Fit.of t room ribbon
theorem Put.again_of (c : Chose M N) (p : Put M) (g given : Extent) :
    p = Put.of c g → Put.again p c given = Put.of c given
```

With no edit since, asked for the room it was asked for, a value
answers what it answered and nothing in it is looked at. Else its own
boxes are chosen again and each kid is asked with what's known of it:
the edits say which kid it was and what happened to it since
(`Origin`), so nothing is compared to find that out. A value that chose
as before and is given the room it was given is where it was put; given
other room, its own boxes are placed again and each kid is asked the
same. `Hint.Sound` says the hint is true of the value; `again_of` says
that then the answer is the one from nothing.

```lean
structure Laid (M N : Type) [Notes M N] where   -- boxes fitted
  chosen : Box M
  extent : Extent
  placed : Placed M
  chose : Chose M N
  stops : Lines (Notes.Stop M)
  stops_eq : stops = chosen.stops Notes.stopOf

def fitted (own) (same : L → L → Bool) (give : Pixels → Extent → Extent) :
    Cached (prod (latest (Pixels × Pixels)) (runs (Tree.edits L))) (runs (latest (Laid M N)))
theorem fitted_ok (own) (same) (give) (sound : ∀ a b, same a b = true → a = b) : (fitted own same give).ok
theorem fitted_of (plain : Plain own) (same) (give) (room ribbon : Pixels) (t : Tree L) :
    ((fitted own same give).f ((room, ribbon), t)).1 = Laid.of give own t room ribbon
```

`fitted` is a tree's boxes fitted to a room and a ribbon, as an
incremental function of them and the tree. It keeps the tree, each
value's own boxes, what each chose and where each was put. `fitted_ok`
says its derivative gives, from what was kept, what it gives from
nothing for the edited tree and the new room, result and what's kept
alike; `fitted_of` says that's the whole tree's boxes chosen and
placed.

**What a value keeps of its marks.** `Deui/Items.lean` and
`Deui/Read.lean`. A value that chose keeps its own marks and slots in
order, how many marks its boxes have, whole, and what's noted of them:

```lean
class Notes (M : Type) (N : outParam Type) where   -- what's noted of marks
  note : M → N
  join : N → N → N
  none : N
  Stop : Type := Empty
  stopOf : M → Option Stop := fun _ => Option.none

-- in `Choice`:
  items : List (M ⊕ Nat)   -- its own marks and slots, in the order the boxes are in
  marks : Nat              -- how many marks are in its boxes, whole
  note : N                 -- what's noted of them all
  lines : Lines (Notes.Stop M)
  lines_eq : lines = full.stops Notes.stopOf

def Chose.first (pred : M → Bool) (may : N → Bool) : Chose M N → Nat → Option (Nat × M)
def Chose.last (pred : M → Bool) (may : N → Bool) : Chose M N → Nat → Option (Nat × M)

structure Skips (pred : M → Bool) (may : N → Bool) : Prop   -- `may` says truly of a note whether any mark may be one `pred` accepts
theorem Chose.first_marks (sk : Skips pred may) (c : Chose M N) : c.Reads →
    ∀ from_, c.first pred may from_ = firstFrom pred (Tree.top c).full.marks 0 from_
theorem Chose.last_marks (sk : Skips pred may) (c : Chose M N) : c.Reads →
    ∀ before, c.last pred may before = lastBefore pred (Tree.top c).full.marks 0 before
```

`Chose.first` is the first mark, at a position or after, that `pred`
accepts, with its position among the whole's marks; `Chose.last` the
last before a position. A value all before the position is passed by
its count, and one whose note says it has none (`may`), without being
looked in. `first_marks` and `last_marks` say that's what looking
through every mark of the whole finds (`firstFrom`, `lastBefore`: plain
functions of a list). `Chose.Reads` says what a value keeps of its
marks is true, and what `fitted` gives does (`Laid.of_reads`). A mark's
position among the whole's marks is its position among what's placed
(`Box.place_marks`), so its room is `Placed.roomAt` of it.

What an edit costs: the own boxes of the values it changes and of
those above them whose kids' sizes it changes are made again; the
values on the way from the root to what changed choose their own boxes
again and place them; every other value answers what it answered,
unless the room it's left or given changed. Another width asks again
the values that don't fit in it.

## The editor, drawn as boxes

`Progred/Window.lean`, `Progred/Cards.lean`, and the rest of
`Progred/Moves.lean`. `progred file.gid` is the editor in a window drawn
this way (`Progred/Main.lean`).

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
takes it, and where Up or Down does. `Boxed.reading` answers from the
boxes chosen, by `arrowed` and `tabbed`. A press in text is told the
same way: `Model.pressedText` and `Model.draggedTo` take where the
text's carets stand and how far along it the pointer is, and the window
says that from what it drew.

**Text being typed.** The caret is the selection: a selected line has
one. Its text's room is found by its mark (`Page.textIn`), HarfBuzz says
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
  takenUp : m.base = m.toRead := by rfl
  d : Density
  width : Pixels
  height : Pixels
  scroll : Offset := 0
  pointer : Option Point := none
  layout : Kept (settingOf d width) m := Kept.of _ _
```

Its model is one taken up, with no change noted (`takenUp`): a handler
makes its model from that one, so the edits the handler's model comes to
say all it did (`Editor.emitted_all`). And its page, laid out, is by its
type this model's at this density and width (below).

`Window.respond` answers an event: the window's size, density, pointer
and wheel are its own, and the rest goes to the handlers. `Window.step`
is an event answered, the model edited as the handler's says, and the
window settled. Files, the clipboard and what Lean gives come in as
edits from outside (`Outside.edits`), and are settled the same
(`Outside.given`). `Window.scene` is the pieces of the page that show in
the window, with the outlines and the caret under them, then the bar and
the cards; what an evaluation's error is about is washed red. It's the
scene from nothing, and the definition: the screen is set to it once and
then sent what changes ("The screen keeps the parts", below).

**The selection is somewhere drawn.** `Window.settled` is what follows
an edit of the model, or a new size or density:

```lean
def grounding (w : Window) : Model × Bool     -- the model settled on, and whether to scroll to its selection
def settled (w : Window) : Window :=
  let made := w.grounding
  (w.edited ({ made.1 with reveal := false, toTop := false } : Model).emitted).scrolledTo made.1.toTop made.2

def Grounded (w : Window) : Prop := w.m.selection.isSome → w.page.drawn = true
```

`grounding` puts the caret in a line that's selected, and where the
selection isn't drawn in the page of that model, rests it on the
nearest thing above it that is, or selects nothing. The laws:

```lean
theorem pageFor_eq (w : Window) (m : Model) (h : m.base = w.m.toRead) :
    w.pageFor m = ⟨Boxed.pieces w.setting m.doc m.seen m.selection⟩
theorem settled_grounded (w : Window) : w.settled.Grounded
theorem step_grounded (w : Window) (e : App.Event) (g : w.Grounded) : (w.step e).Grounded
theorem play_grounded (es : List App.Event) (w : Window) (g : w.Grounded) : (es.foldl step w).Grounded
theorem start_grounded (w : Window) (none : w.m.selection = none) : w.Grounded
```

`pageFor_eq`: the page a handler reads, for a model it made of the
window's, is that model's page laid out from nothing. `settled_grounded`:
whatever window is settled, its selection is drawn in the page it draws,
or nothing's selected. It needs nothing of the handlers, which is the
point: a handler that leaves the selection somewhere odd is landed, not
trusted. `step_grounded` and `play_grounded`: so it is after any event
and any run of them, if it was before, and `start_grounded`: at launch it
is. The events that aren't settled (the wheel, the pointer leaving, one
no handler answers) touch neither the page nor the model.

"Drawn" is `Page.drawn`: in some part, one of the occurrences the keys
stop at is what the selection selects (`Piece.of_drawn`), and the
outline goes round that mark's room (`Piece.of_room`). That the outline
is then in view is `revealing`'s, and isn't a law.

**Checked by running it.** `progred_play file.gid steps` plays keys and
the pointer with no window and prints the page as text after each, with
what's selected and what's offered. After every step it looks at three
things the laws say (`wrong`): the page kept reads as the one laid out
from nothing, no change is left noted that no edit said, and the
selection is somewhere drawn. `progred_play file.gid fuzz runs seed`
plays forty steps at random a run, checks those, says where a handler
left the selection for settling to land, writes the document and reads
it back, and takes every step back to the document it began from:
nothing wrong in 300 runs on the tour, 300 on the projections example
and 200 from an empty document. A step in ten or so is the window
resized, from 120 pixels wide to 1,400, or its density changed. `gid_show` prints a file's page as text
at a width, and `progred_measure` times laying out and each kind of
event.

**What's not proved here.** That the two alternatives of a form mark
the same stops, so a selection drawn at one width is drawn at another:
a new size is settled, so the law doesn't need it, but a resize that
moved the selection would be a form's mistake and nothing says there's
none. That a handler leaves the selection drawn itself: the fuzz looks
for ones that don't. And nothing ties the text the tools print to the
pixels but the eye: the page as text is read off the shapes placed
(`Spike/Shown.lean`).

**What isn't the Rust version's, or isn't there.** The forms that
aren't raw (an evaluation, a lambda, a call, a section) stack as this
editor's did, as columns. What's over the document is laid out again at
every event and every drawing.

## The page, kept

`Progred/Page.lean` is the page from nothing and what's read of it;
`Progred/Laid.lean` keeps it between events.

**The page is its parts**, each laid out on its own, one under another.
It isn't one box: a part's layout is a function of that part, of what
the page is laid out for, and of the selection if it's in the part, and
of no other part.

```lean
structure Setting where          -- what a page is laid out for
  density : Density
  room : Pixels
  ribbon : Pixels

structure Scope where            -- what's noted of some marks
  under : Option Path            -- what every one's path starts with
  tab : Bool                     -- whether any is a place Tab stops at
  panes : Bool                   -- whether scrolling can move a pane in this part

abbrev Fitted : Type := Laid Mark Scope   -- a part's boxes fitted to the room

structure Piece where            -- a part laid out, read for the selection
  fitted : Fitted
  selection : Option Selection   -- the selection, if it's in the part
  at_ : Option Nat               -- where among the part's marks the selection's is, if it's drawn
  room : Option (Point × Extent) -- where the selection is drawn in it

structure Page where
  pieces : List Piece
```

`Fitted.of s forms` is a part's boxes chosen whole for the room and
placed, in the room they ask for or all the room across where they ask
for less, so a place between two parts is found right across the page;
with what each value chose. `Piece.of fitted selection` reads that for
a selection: the selection's mark is looked for only in the values
whose marks' paths it may be among (`Fitted.find`, by `Scope`), and its
room is found by its position (`Fitted.roomAt`). `pieces s doc seen
selection` is every part's piece from nothing, and it's what the page
is defined to be.

```lean
theorem Fitted.find_of (s) (t) (path) (pred) (at_ : ∀ m, pred m = true → m.path = path) :
    (Fitted.of s t).find path pred = (Fitted.of s t).chosen.marks.findIdx? pred
theorem Piece.of_drawn (s) (t) (selection) :
    (Piece.of (Fitted.of s t) selection).at_.isSome =
      selection.any fun sel => (Fitted.of s t).occs.any (Model.isSelected sel)
theorem Piece.of_room (s) (t) (selection) :
    (Piece.of (Fitted.of s t) selection).room =
      selection.bind fun sel =>
        (Fitted.of s t).placed.rooms.findSome? fun x => if selected sel x.1 then some x.2 else none
theorem Fitted.tab_of (s) (t) (i) :
    (Fitted.of s t).chose.first tabStop Scope.tab i = firstFrom tabStop (Fitted.of s t).chosen.marks 0 i ∧
      (Fitted.of s t).chose.last tabStop Scope.tab i = lastBefore tabStop (Fitted.of s t).chosen.marks 0 i
```

What's found value by value is what the part's boxes have, whole: the
selection is drawn where one of the occurrences the keys stop at is
what it selects; its room is the room of the first mark placed that's
such a stop; and the places Tab stops at are the ones the marks have,
in order.

**What's read of the page is read of its pieces.** The arrows start
from the first piece the selection is drawn in, and go on to the last
line of the nearest piece above that has a stop and the first line of
the nearest below (`arrowed`). Tab goes on through the pieces after it
(`tabbed`). The pointer is on the piece whose height it's at, and what
it's on is found in that piece (`Page.pieceAt`, `under`). The scene is
the pieces that show in the window (`Page.between`). So none of these
looks through a part it doesn't concern. In a piece, Tab asks for the
first place it stops at after the selection's position or the last
before it (`Piece.seek`), the pointer for the
marks whose reach it's in (`Placed.roomsAt`), and the scene for what
shows (`Placed.cut`). A part uses the selection it was given, which is
the model's where `Derived.within` says the selection is in the part.

**Arrow stops depend on the boxes and sometimes the selection.** At an
edge, the selection can only select a value or a hole. Both are already
stops. A value keeps the lines of those stops with its chosen boxes.
It reads its own marks and joins each kid's lines at its slot. A kid
whose choice stands supplies its lines without another walk. A wide
parent chosen again still has to join all its kids' lines.

`Box.stopsBy_fill` says that joining at slots gives exactly what
`Box.stops` reads from the filled boxes, including the baseline and
the entry lines of blocks. `Choice.lines_eq` says this of each value
and `Laid.stops_eq` of the part. For a pending selection or a field
label, `Piece.stops` reads the whole part again since an insertion or a
field end may need a stop. `Piece.lines_eq` covers both cases.

The search reads one drawn row at a time. It carries the last nonempty
line forward, and at the first selected stop needs only the next
nonempty line to finish. `Lines.between_eq` says it gives the same
answer as flattening all the rows first. `Piece.arrows_eq` says all
four destinations agree with a fresh walk of the boxes, including the
lines from neighbouring pieces. If the same occurrence is drawn on the
line above the piece, that drawing still comes first.

**What's kept, and at what size.**

- For each value drawn, its form (`Boxed.forms`, by `Derived.owned`):
  an edit works out again the forms of the values it touches.
- For each value drawn, its own boxes with a slot for each kid, what
  it chose and where it was put (`fit`, which is `Deui.Boxes.fitted` of
  the editor's forms: "Value by value", above). A form that comes out
  as it was changes nothing (`Tree.Edit.trim`, by `Form.same`): most
  forms don't depend on where the selection is, and are taken again
  when it moves. When only descendants change, `Boxed.resizeSlots`
  fills the existing boxes with the new child sizes. `Form.box_fill`
  proves this gives the same boxes as rebuilding the parent, the
  obligation for `Tree.Edit.refoldRun_run`.
- For each part, its `Fitted` and its `Piece` (`laid`): the part is
  fitted again, by `fit`, when a form in it changes or the room does,
  and only read again when what of the selection is its own changes.
  Its edit says which (`Piece.Edit.laid`, `Piece.Edit.read`), so what's
  made of a part's boxes needn't ask whether they changed.
  Reading is finding the selection's mark and its room, value by value.
  At another density or across the pane breakpoint every box is made again.
- For the page, the list of pieces (`Lists.mapUnder`): a part an edit
  doesn't touch is asked whether what it's drawn with, the selection in
  it and the setting are as they were, and nothing else.

**The laws.**

```lean
theorem Form.same_sound : ∀ a b : Form, a.same b = true → a = b
theorem boxed_plain (l : Look) : Plain (boxed l)
theorem fit_ok (l : Look) : (fit l).ok
theorem fit_of (l : Look) (room ribbon : Pixels) (t : Tree Form) :
    ((fit l).f ((room, ribbon), t)).1 = Laid.of give (boxed l) t room ribbon
theorem laid_ok : laid.ok
theorem piece_of (s) (selection) (seen) (cells) (e) :
    (piece.f ((s, selection, (seen, cells)), e)).1 =
      Piece.of (Fitted.of s (partForms seen cells e)) (selection.filter (Derived.within e))
theorem paged_ok : paged.ok
theorem paged_pieces (s : Setting) (m : Model) : (paged.f (s, m)).1 = pieces s m.doc m.seen m.selection
```

`Fitted.of s forms` is still the definition: the part's boxes as one
box, chosen and placed whole. `piece_of` and `paged_pieces` used to hold
by unfolding; now they're theorems, by `fit_of`: what's worked out value
by value is that.

`paged : Cached (prod (latest Setting) (runs Editor.edits)) Pieces` is
the page as an incremental function of the setting and the model.
`paged_ok` says its derivative, from what was kept for one model and
setting, gives what `paged.f` gives for the next from nothing, pieces
and what's kept alike; `paged_pieces` says that's the page as defined.

```lean
structure Kept (s : Setting) (m : Model) where
  made : List Piece × paged.Cache
  fresh : made = paged.f (s, m)

def Kept.next (k : Kept s m) (s' : Setting) (es : List Model.Edit) :
    Kept s' (run Editor.edits es m) × Pieces.Edit       -- the page moved, and its pieces' edits
def Kept.moved (k : Kept s m) (s' : Setting) (es : List Model.Edit) : Kept s' (run Editor.edits es m)
theorem Kept.pieces_eq (k : Kept s m) : k.pieces = pieces s m.doc m.seen m.selection
```

A `Kept s m` is the page of `m` laid out for `s`, with what the layout
keeps, and the proof that it's that. The window holds a `Kept` of its
own model, density and width, so a window whose page is another
model's can't be made. An event's edits move it (`Window.edited`), a
new size or density moves it with no edits (`Window.sized`), and a
handler that asks about a model it's passing through is answered by
moving it by the edits that model has come to (`Window.pageFor`).

**What an event takes** (`progred_measure 1000 …`, each event answered,
settled, the page moved and what the screen is to do for its parts noted;
in parentheses, the editor that drew text in lines, measured before it
was deleted, which also made its scene's edits):

| | the tour, 14 parts | a notebook of 1,000 entries | `toolpaths.gid`, one part |
|---|---|---|---|
| the first page | 1.8 ms | 0.52 s | 0.08 s |
| an arrow key | 22 µs (40) | 0.6 ms (0.08) | 0.2 ms (0.05) |
| the pointer moved | 6 µs | 6 µs | 13 µs |
| the wheel | under 1 µs | 74 µs | 0.13 ms |
| typing a character | 42 µs (109) | 1.2 ms (0.8) | 0.4 ms (0.18) |
| a function added | 38 µs (99) | 2.0 ms (1.8) | 0.26 ms (0.11) |
| undo, and redo | 52 µs (108) | 2.2 ms (3.3) | 0.42 ms (0.19) |
| the window made narrower | 76 µs | 0.07 s | 0.13 ms |
| the frame after an event | 60 to 75 µs | 0.14 to 0.2 ms; 0.5 to 0.8 with offers showing | 0.16 to 0.23 ms |
| the window's scene, from nothing | 0.1 ms | 0.4 to 0.75 ms | 0.35 to 0.48 ms |

In a document of many parts an event costs what its part costs, and a
little for each other part to say it's untouched: an arrow key in the
notebook is half a millisecond, most of it a thousand parts asked two or
three times over. In a document that's one part, an event costs what it
touches: before values kept what they chose, typing a character in
`toolpaths.gid` (18,963 boxes) took 0.37 s; before what's read was found
value by value, 17 ms, and the window's scene 8 to 35 ms. A new width in the
notebook is a thousand parts each given another room; the parts that
fit before and after aren't chosen again. The frame is what's sent to
the screen after the events since the last one: what was noted, and
what's under and over the parts afresh ("The screen keeps the parts",
below, which says what it saves and what it doesn't).

**What's not proved, or not there.**

- Even when the ordinary lines are kept, the arrows search them from
  the top for the first selected stop. Finding the room of text outside
  a part's own selection can also take a walk through the whole part.
- That the editor's forms keep a value's marks' paths under one path
  isn't needed for any law and isn't proved: a scope is worked out from
  the marks there are (`Notes`), so a form that marked a path somewhere
  odd would only be looked in more often.
- Whether a value kept from before is found where it's looked for
  isn't proved, only that what's used of it is right: a kid's choice is
  looked for where it is when each kid was asked once in order, then by
  going through them; where it was put, only where it is when the kids
  were put in the order they were asked, and a kid not found there is
  put from nothing. The timings say they're found.
- There's no page as one box any more, so there's no law that reading
  piece by piece is reading the whole: the pieces are the definition.
  That the keys and the pointer do what they did when the page was one
  column was checked by playing 2,880 steps at random through both and
  comparing what was selected after each, and by comparing the windows'
  pixels.
- A part reads the selection only where `Derived.within` says the
  selection is in the part. No law says a part never marks an occurrence
  of a selection that isn't in it.
- The window's model after an event is the handler's edits run on the
  model before (`Window.edited`), which is the handler's model if the
  handler made it from the one it was given (`Editor.emitted_all`). The
  window's own is one taken up, by its type; that each handler's model
  is made from it is proved of the ones settling uses
  (`Window.grounding_base`), and for the rest the tools look after every
  step that no change is left noted.

## The screen keeps the parts

`Progred/Shown.lean` is the page's parts on the screen, as an
incremental function; `Deui/Rows.lean` is what it's made with; the end of
`Progred/Window.lean` is the window noting what the screen is to do.

Until this, the window's scene was made from nothing for every frame and
the screen read all of it again. Now the screen is set once, when the
window opens, and after that it's sent edits.

**The scene.** A part in view has a row; a part out of view has none.

```lean
structure View where             -- what of the page shows: what's between two heights down it
  top : Offset
  bottom : Offset
  pin : Offset                   -- position of the top margin on the page
  available : Pixels             -- height left under the margin

inductive Seen where             -- how much of a part shows
  | whole
  | between (top bottom pin : Offset) (available : Pixels)  -- offsets from its baseline

def seen (v : View) (top : Offset) (f : Fitted) : Option Seen      -- none of it, all of it, or what's between the view's edges
def row (v : View) (top : Offset) (f : Fitted) : Option Scene :=   -- what shows of it, at its baseline
  (seen v top f).map fun how => .group ⟨0, top + f.extent.ascent⟩ [how.drawn f]
def rows (v : View) : Offset → List Piece → List Scene              -- one for each part that shows

def Window.framed (w : Window) (below above : Scene) : Scene :=
  .group ⟨0, 0⟩ [.group w.origin [below, parts.f (w.view, w.page.pieces)], above]
def Window.scene (w : Window) : Scene :=
  let laid := w.laid
  w.framed (w.below laid) (above laid)
```

A part all in view is drawn whole, and one partly in view is cut to what
shows, as before. `below` is the washes, the outlines and the caret;
`above` is the menu bar and the cards.

**A part's edit says what happened to it.**

```lean
inductive Piece.Edit where
  | laid (p : Piece)                         -- laid out again
  | read (selection : Option Selection)      -- read again for the selection, its boxes as they were

abbrev Pieces := runs (Lists.editStructure (runs Piece.edits))
```

A piece's edit used to be the new piece. Then an arrow key, which reads
two parts again and lays none out, would have looked to the screen like
two parts that might have changed, and telling would have meant
comparing their boxes. The layout knows which it did, so it says
(`laidNext`), and a part only read again costs the screen nothing
(`rows_read`): the selection is drawn under the parts, not in them.

**What becomes of a row** (`Deui/Rows.lean`):

```lean
inductive Becomes where
  | same                         -- as it was, there or not
  | moved (by_ : Point)          -- as it was, moved, if it was there
  | drawn (now : Option Scene)   -- drawn again: this, or nothing

def edits : Nat → List (Bool × Becomes) → List SceneEdit    -- each child: whether it was there, and what becomes of it
theorem edits_ok (at_ : Point) (pre : List Scene) (rows : List (Option Scene × Becomes)) :
    run sceneEdits (edits pre.length (rows.map fun r => (r.1.isSome, r.2))) (.group at_ (pre ++ rows.filterMap (·.1))) =
      .group at_ (pre ++ rows.filterMap fun r => r.2.of r.1)
```

The edits are made from whether each child was there and what becomes of
it, and from nothing that was drawn. For a part, what becomes of its row
is worked out from how much of it showed and how much shows
(`becomes`): the same amount at the same place is `same`, the same
amount elsewhere is `moved`, and anything else is `drawn`. That's
arithmetic on the part's place and height. No scene is compared with
another.

```lean
def parts : Inc (prod (latest View) Pieces) (runs sceneEdits)
theorem parts_ok : parts.ok
```

`parts.f (v, pieces)` is `.group ⟨0, 0⟩ (rows v 0 pieces)`. Its
derivative, for the page's edits and a new view:

- A part inserted, deleted or laid out again has its row drawn, and the
  rows under it move by what its height changed by, the ones that come
  into view or leave it drawn or dropped.
- A part only read again: nothing.
- A new view (a scroll, a new height): each part is asked how much of it
  shows now. The rows that were all in view and still are stay as they
  are: the document's group moves, and they move with it. Rows at the
  window's edges are drawn again, cut to what shows now.
- More than 16 edits of the page's parts at once (a new width, which
  gives every part another room): the rows are deleted and drawn
  afresh.

**The window notes it as it changes.**

```lean
structure Window where
  …
  pending : List SceneEdit := []      -- what the screen is to do for its parts to be this window's

def edited (w : Window) (es : List Model.Edit) : Window
def sized (w : Window) (d : Density) (width height : Pixels) : Window
def scrolled (w : Window) (to : Offset) (across : Offset := w.across) : Window
def pointed (w : Window) (to : Option Point) : Window

def frame (w : Window) : List SceneEdit :=
  let laid := w.laid
  w.pending ++ [.update 0 (.delete 0), .update 0 (.insert 0 (w.below laid)), .delete 1, .insert 1 (above laid)]
def sent (w : Window) : Window := { w with pending := [] }
```

Those four are how a window's model, size, scroll and pointer are
changed, and each adds to `pending` what the parts' derivative makes of
the change (`pointed` adds nothing: the pointer isn't in the parts). A
frame is what's pending, then `below` and `above` replaced. The program
(`Progred/Main.lean`) sets the screen to `w.scene` once, and then each
turn sends `w.frame`, draws, and goes on from `w.sent`.

A `panes` projection uses a top-aligned row on wide pages and a column
on narrow pages. Crossing that breakpoint changes the look used to make
boxes. The wide form marks both the row height given to each pane and
its contents' natural height. `Scope.panes` lets a part without those
marks skip the work of moving a pane on scroll. The view gives
`Fitted.inView` the top margin relative to the part's baseline and the
height left below it. It moves the contents and their marks together
before cutting the scene to the viewport. `Window.presented` uses the
same positions for the pointer, caret and overlays. The kept layout
still describes the whole unscrolled page.

```lean
def Follows (a b : Window) : Prop :=
  ∃ es, b.pending = a.pending ++ es ∧
    ∀ below above, run sceneEdits es (a.framed below above) = b.framed below above

theorem step_follows (w : Window) (e : App.Event) : w.Follows (w.step e)
theorem frame_ok (a b : Window) (follows : a.Follows b) (clean : a.pending = []) :
    run sceneEdits b.frame a.scene = b.scene
theorem play_frame (es : List App.Event) (w : Window) (clean : w.pending = []) :
    run sceneEdits (es.foldl step w).frame w.scene = (es.foldl step w).scene
```

`Follows a b` says `b` is `a` further on as the screen is told it: what
`b` noted since `a` takes `a`'s parts on the screen to `b`'s, whatever
is under and over them. Every way a window changes follows
(`edited_follows`, `sized_follows`, `scrolled_follows`,
`pointed_follows`, `settled_follows`), so a step does, and any run of
them. `play_frame` is the law for the loop: from a window that was sent,
after any events, the frame takes the scene the screen holds to the
scene of the window as it is, made from nothing.

**What it costs.** `progred` under Xvfb, drawing with a software
Vulkan: the time from the events answered to the scene on the native
side, a frame, before and after (the median of 20 to 40 frames).

| | the tour | the notebook of 1,000 | `toolpaths.gid` | the 1,000 entries as one part |
|---|---|---|---|---|
| an arrow key | 1.04 → 0.24 ms | 1.79 → 0.76 ms | 1.59 → 0.70 ms | 2.94 → 1.71 ms |
| the wheel | 1.20 → 0.41 ms | 1.79 → 0.82 ms | 2.61 → 1.95 ms | 3.03 → 2.57 ms |
| typing a character | 0.91 → 0.20 ms | 1.38 → 0.55 ms | 1.67 → 0.60 ms | 2.38 → 1.38 ms |

Most of what's saved is the screen not reading the parts again and
making their paints again. Making the frame in Lean isn't much less work
than making the scene was (the table above: 0.2 ms against 0.4 to 0.75
in the notebook), because what's left for each frame was most of it:
finding which parts show, and what's under them. And drawing takes 10 to
16 ms a frame on that machine before and after, where ThorVG renders
without a graphics card: nothing here could be measured on a real one.

**What's not proved, or not there.**

- That the screen does what an edit says is outside the proofs
  (`native/screen.c` applies them as `SceneEdit.apply` does). It was
  checked by playing the same 22 steps of keys, typing, the wheel,
  presses and resizes through this program and the one that set the
  whole scene every frame, on four documents, and comparing the windows'
  pixels after each step: 88 pairs, all the same. `progred_play` checks
  after every event that the frame takes the scene before to the scene
  after, which is `play_frame` seen in the built program.
- The program's loop, and edits from outside (`Outside.given`, which is
  `edited` and then `settled`, each of which follows), are in `IO`, and
  no law is about them: `progred_play` goes through the same
  `Outside.given`.
- What's under the parts and over the document is made from nothing for
  every frame. Under them that's each part that shows cut to the window
  again for its marks' rooms, which is most of a frame's 0.2 ms.
- Nothing goes inside a part. A part laid out again has its row drawn
  again, all that shows of it; and a part taller than the window is
  drawn again, cut, at every scroll. So in `toolpaths.gid`, which is one
  part, a keystroke or a turn of the wheel sends the screen everything
  that shows (800 to 1,000 shapes and groups), and the screen keeping
  it saves only what an arrow key or the pointer costs.
- Every event still asks each part how much of it showed and shows: the
  wheel in the notebook is 74 µs where it was 5. The page isn't held
  split at the window's top, as `Deui/Scroll.lean` holds a list.

## What isn't decided

1. **A shape's points.** Layout is in whole pixels, and so are a
   shape's points. A corner rounded by 4 pixels is one curve with bends
   on whole pixels, and looks right at 1 and at 1.5. Nothing in layout
   adds a shape's points up, so they could be finer than a pixel without
   touching a law, if something drawn needs it. A delimiter's curve did,
   and it's a shape of its own whose points are made on the native side,
   as a glyph's are.
2. **Skipping rows on the way to a stop.** Near the end of a long
   part every arrow still reads nearly every row. A group of rows
   could say which paths it covers, as a value's marks do. To skip
   it we also need its last nonempty line for Up and Left, and a
   proof that no earlier drawing of the selection was passed over.
3. **A function in a leaf.** Two boxes can't be compared or printed,
   only what they draw once placed. The editor's forms are compared as
   `Form`s, before they're boxes. If that isn't enough, the other course
   is a few named ways to stretch in place of a function.

## What was decided

- **The screen is sent what changed, and the window notes it as it
  changes.** A frame's events are several, so what's sent isn't one
  derivative applied once: each way a window changes appends what the
  parts' derivative makes of it, and the law is about the run
  (`Window.play_frame`). What's under the parts and over the document
  is a few shapes and is replaced each frame; a derivative for them
  would be for the selection's outline and the menu bar.
- **A part's edit says whether it was laid out again or only read
  again**, where it used to be the new piece. The layout knows; without
  it said, the screen's side would have had to compare boxes to find
  out, which is the information thrown away and then looked for.
- **What becomes of a row is decided from how much of its part showed
  and how much shows**, never by comparing what was drawn with what's
  drawn now.
- **A window measures in pixels, and there's no other kind.** The window
  that measured in the system's units and had the screen scale what it
  drew is gone, with the scene's fills, labels and rings, whose places
  were 32-bit numbers: the to-do examples draw shapes, and state their
  lengths through the density.
- **What only the text in lines used is deleted from `Deui`**:
  `Anchored.lean`, `Join.lean`, `Redraw.lean`, `Spans.lean` and
  `Cached.lift`. What `Spans.lean` proved of a list about one position
  is at the end of `Lists.lean`.
- **The text in lines is deleted**, with everything only it used:
  `Deui/Fit.lean` and `Deui/Text.lean`, the projection onto them in
  `Progred/Display.lean`, the lines view and its app in
  `Progred/Editor.lean`, and their laws (`view_ok`, `part_ok`,
  `lines_ok` and the rest). `Editor.lean` keeps what the boxes use: the
  model's edits and `emitted_all`, and the document's parts as edits
  (`source`). `Progred/Layout.lean` is `Progred/Occ.lean`, what an
  occurrence is; `Progred/Derived/Forms.lean` is `Derived/Own.lean`.
- **A window's model is one taken up, by its type**, where it could have
  been a hypothesis of each law. A window that held a model with
  changes noted would run them twice.
- **A new size or density is settled**, as an edit is: nothing proves a
  selection drawn at one width is drawn at another, and settled it
  needn't be proved.
- **A document opened is shown from its top** by a mark on the model
  (`toTop`) that settling reads, where the lines view was sent a scroll.
  And **what an error is about is washed red**, by its room, as the
  selection is outlined.

- **A value's own boxes have a slot where each kid goes**, a kind of
  box that says the kid's size, and the whole is what filling them
  gives. The other course was a second kind of tree beside `Box`. With
  a slot in `Box`, the function that makes a value's boxes is the one
  it was, the laws about choosing hold of a value's own boxes as of any
  box, and "value by value gives the whole" is a law about `Box.fill`.
- **What's kept of a value is the last thing it was asked and what it
  answered**: the room and ribbon with what it chose, the room it was
  given with where it was put. Not a table of answers by room. One that
  fits is asked for its own width, so most values are asked the same
  thing every time.
- **Which kept value is whose comes from the edits**, not from
  comparing: an edit of a tree says which kid each kid was and what
  changed in it (`Origin.run`, and the law that it says so truly,
  `Origin.Tracks.run`).
- **Finding marks and rooms.** A value keeps its
  marks' count and what's noted of them, a group of what's placed its
  count and its reach, and a search goes by those. The other course
  was each value keeping its own lists of stops and rooms, joined into
  its parent's: every list above a change would be made again. Nothing
  here is a list of a whole part but the arrows' lines.
- **A mark is known by its position among the part's marks.** It's
  found among what was chosen, and its room among what was placed, by
  the same number (`Box.place_marks`): what's placed needs no notes of
  its own, only counts.
- **What's noted of marks is the editor's to say** (`Notes`): Deui asks
  only that a search's `may` be true of it (`Skips`).
- **A part fitted holds its chosen boxes as a `Box`**, not a `Chosen`:
  what's worked out value by value is equal to what `Box.choose` gives,
  by `fit_of`, and isn't made by it, so it doesn't come with the proof
  that nothing's left to choose.
- **The page is its parts, not a column of them.** A part is chosen for
  the window's room and placed on its own, so an edit in one part
  doesn't lay out another. A part narrower than the room is placed in
  all the room, where as a column it had the widest part's width: a
  place between two parts is pressed anywhere across the page.
- **A form taken again is compared with the one kept** (`Form.same`),
  and one that's the same changes nothing. The laws say which values an
  edit can touch, not which come out different, and a selection moving
  touches the values on its way that mostly draw the same. The other
  course is for each value to read only what of the selection is its
  own, so the comparison isn't needed.
- **What's over the document** is boxes of its own, placed by the window
  from the room of what each is for, as the selection's outline is. The
  Rust version attaches one box to another with a function of where the
  first landed; here nothing in a box depends on where another landed,
  and there's no new kind of box.
- **A mark's room** is what its box asked for, unless the box says it's
  what it was given (`Box.marked`'s `given`). A gap between a stacked
  list's items is the one thing that says so.
