# deui for Lean

deui, said "dewey": dUI, the change in the UI. A view is a pure function of
one state, and deui gives it a derivative: from the state and a change to
it, the change to the screen. A law says the derivative is right, that
applying its change gives what drawing again would, and Lean checks it. The
work a frame does is then the size of the change, not the size of the view.
[Two Piles of State](https://jbrownson.github.io/two-piles/) explains why.

This began as [bend-deui](https://github.com/jbrownson/bend-deui), in Bend,
and continues here.

## Files

`Deui/`, the library. Each module's laws are its theorems, each with a
docstring saying what it promises; reading them is enough to know what the
module does.

- `Change.lean`: edits to any value. An edit structure says how a type's
  values are edited: the values (`Value`), their edits (`Edit`), and how to
  apply one. `runs` makes runs of edits, and `whole` adds replacing the
  value. An `Inc` pairs a function with its derivative, which gives the
  edit to the result from the value before and its edit (`Inc.ok` says
  it's correct); `lift`, `whole.lift` and `recompute` build them. A
  `Cached` function keeps what its derivative needs instead of taking the
  value before, so composing two (`compose`) never runs the first again;
  `cached` makes one of an `Inc` by keeping its input. The laws say that
  lifting, caching and composing correct ones gives correct ones.
- `Lists.lean`: a list's edits (insert, delete, and update an element in
  place), `patch`, `diff` from any list to any other, and `map.inc`, which
  maps an `Inc` over lists, with its derivative `dmap`. From
  [lean-puri](https://github.com/jbrownson/lean-puri)'s port.
- `Scene.lean`: what's on the screen. A scene is a tree of fills, labels,
  targets, rings, shapes and groups, each at an offset from its group, so moving anything
  is one edit. A group's children are edited by position, and `shift`
  translates every child from a position on, so a column takes a change in
  one edit. `hit` finds the topmost target under a point, as its path
  through each group's children and its tag.
- `Column.lean`: rows stacked from the top, each as tall as it says. Its
  derivative turns an edit to the rows into a few edits to its scene:
  inserting a row inserts it and shifts the rows below down, deleting one
  shifts them back up, and replacing one with one as tall swaps it in
  place. `one_ok` and `inc_ok` say it's correct for every edit and every
  run of them.
- `Drawing.lean`, `Scroll.lean`: a long list seen through a window, from
  lean-puri: the list held split at the first row that shows, so scrolling
  touches only the rows that enter or leave, and its view, the drawing of
  the rows that show (`Lists.Scrolled.view`), with its law (`view_ok`).
- `Drawn.lean`: a drawing on the screen, as a column's children. Its
  derivative turns each drawing edit into scene edits, without needing the
  drawing (`inc_ok`).
- `Combine.lean`, `Spans.lean`, `Under.lean`, `Join.lean`,
  `Anchored.lean`: what a view is put together from, each correct if its
  parts are. `mapUnder` is a list mapped under a context by a function
  that keeps what it needs for each element: a context edit is given to
  each element, which makes of it what it's sensitive to, and nothing
  where it isn't; an element's own edit goes to it alone. `join` joins
  lists that are each edited as a list, so one line of one part changed is
  one line of the whole changed. `anchored` puts rows at an offset into
  the scrolled list; `layers` and `keyed` put scenes one over another, and
  draw one afresh when its key changes, or when an edit is large enough
  that drawing afresh costs less. Nothing here compares a list with what
  it was to find a change: a change arrives as an edit.
- `Text.lean`: text as lines of cells, made from tokens in reading order.
  Its edit is a splice: so much taken out at a place, lines down and cells
  along, and tokens put in. `splice_ok` is what makes it right: at the
  end of `A`, taking out the size of `M`, a splice turns the lines of
  `A ++ M ++ B` into the lines of `A ++ M' ++ B`. `rows` gives the lines
  as a list, edited line by line.
- `Fit.lean`: layout, by derivative. A tree of frames, each with a doc
  that says how its own pieces and its kids may go (side by side, one
  under another, indented, or the first of two ways that fits the ribbon),
  is laid out as text, and kept as it's laid: each frame with where it
  started and each kid as it was laid there. When a frame is replaced,
  only the frames above it are walked again, each taking its other kids as
  they stand. A frame can also be reshaped: given a new doc, and kids that
  are each one it had or a new one; or given a run of edits for each of
  its kids, and walked once for all of them. What comes out is a splice
  of the text between what a frame's walk has in common with what was
  kept, at the front and at the end.
  `fit_ok` says the splices take the text to the edited tree's, and that
  what's kept is what laying that out from nothing keeps.
- `Tree.lean`: a tree taken node by node: each node's own part of what's
  drawn, from its label and a context, with places in it for its kids'.
  What a node's own is isn't said there: a doc for `Fit.lean`, whose
  frames such a tree becomes, or a form for boxes. An edit of the tree
  is the same edit of the result (`map_run`). An edit of the context
  takes again the nodes it makes stale, their kids kept: a node says
  whether an edit could change its own, and `drawn_ok` holds it to
  that. A node drawn from what its keys look up is stale when an edit
  touches one of its keys (`reading_touched`); nothing is recorded while
  drawing; `reading2` is the same for a node that reads through a first
  answer to a second. Which keys a node reads is a function of the tree,
  and a summary of it can be kept beside the tree: a note for each node,
  of itself and everything under it (`notes`), kept by the tree's own
  edits (`Edit.note_ok`, `renote_ok`). A walk can then be guided two
  ways at once: by the notes, which say what's read under a node, and by
  the node's own label, where how the nodes under it stand to it is
  known from how the tree is made (`nested`). It passes a subtree both
  say nothing's stale in, and gives what the walk of every node gives
  (`refreshGuided_eq`). What's worked out from the leaves up, a node's
  result from its label and its kids' results, is kept at every node
  beside the tree (`folds`, `Edit.fold_ok`), and an edit that gives a
  node the label it had is told apart before anything is made of it
  (`Edit.trim_ok`); `folded_ok` is the two as one incremental function.
  Progred's view is built on it (`Progred/Derived/`).
- `App.lean`: an app: a state, a `Cached` view from runs of its edits to
  runs of the scene's, and handlers, from the state and what a press hit,
  a key, text typed or the wheel, to edits; a handler also reads what the
  view keeps, and `settle` adds the edits that depend on the view of the
  new state. An event's edits go to the state, and
  through the view's derivative to the scene on screen. `play_shows` says
  that if the derivative is correct, the scene on screen is always the view
  of the state, as if it had run again. `play_keeps` says that whatever
  settling makes true of any state is true of the state after every
  event: an app has one place to see to it, and its handlers needn't. `turns` gives the scene edits a
  batch of events made, and `turns_edits` says they take the scene on
  screen before the events to the one after.
- `Screen.lean`, `native/screen.c`: a window. The screen keeps a copy of
  the scene, set at launch and then changed only by the edits `turns`
  gives, which `screen.c` applies as `SceneEdit.apply` does, reading them
  as Lean values; ThorVG keeps a paint for each part that's drawn, and a
  frame only asks it to draw them. [SDL3](https://libsdl.org) gives the
  window, its events, the clipboard and the platform's dialogs, [wgpu-native](https://github.com/gfx-rs/wgpu-native)
  WebGPU, and [ThorVG](https://www.thorvg.org)'s WebGPU engine draws. Outside
  the proofs: what's proved stops at the scene edits sent to the screen.
- `Font.lean`, `native/text.c`: text. A label names one of two fonts, a
  proportional one and a monospace one, and `Font.width` says how wide a
  text is set in one, in pixels: what a layout measures with, and the same
  shaping the screen then draws. [HarfBuzz](https://harfbuzz.github.io)
  shapes (kerning, ligatures, marks) and gives the glyphs' outlines, which
  ThorVG fills as paths. The fonts are
  [Noto Sans and Noto Sans Mono](https://notofonts.github.io), built into
  the program from `assets/`, so a width is a function of the text alone;
  a character one of them lacks is taken from the other. Nothing here
  remembers a width; what asks for one keeps it, as Progred's spans do,
  each with a proof that the width it keeps is its text's. Not here: text
  that runs right to left, the system's fonts, and widths finer than a
  pixel.
- `Field.lean`: a line of text being edited, as its text, a caret, and
  the other end of what's selected. The caret moves, what's selected is
  replaced or taken away, and its laws say the caret stays in the text
  and that a replacement leaves the text before, what was put, and the
  text after.
- `Breaks.lean`: where a caret can stand in a text (a letter with its
  accents is one place to a reader, and so is an emoji made of several
  characters) and where its words are. [ICU](https://icu.unicode.org)
  says, by Unicode's rules; what's built on its answers is clamped, so a
  step back never goes forward whatever it says. `Font.carets` says where
  each of those places is drawn.
- `Pixels.lean`, `Shape.lean`, `Box.lean`, `Stops.lean`, `Placed.lean`,
  `Slots.lean`, `Items.lean`, `Nested.lean`, `Read.lean`:
  boxes, the layout the editor is moving to (`docs/boxes.md`). Sizes are
  whole pixels of the display, a type that can't be made from a bare
  number: a stated length is scaled by the window's density. A box asks
  for room from its leaves up, the width there is settles its forms, and
  placing gives each leaf its room and has it draw shapes: outlines
  filled or stroked, text on its baseline, and delimiters drawn as tall
  as what's between them. The arrow keys' stops come
  from the layout chosen, not from where things landed. A window opened
  with `pixels` measures in pixels and draws shapes as they are. A
  tree of values' boxes are chosen and placed value by value, each
  value keeping what it chose and where it was put, with the law that
  what's kept is the whole chosen and placed (`fitted_ok`,
  `fitted_of`). What's read of them is found without looking
  everywhere: a mark by its position, the marks at a point, what shows
  between two heights, and the first mark of a kind after a position,
  each with the law that it's what looking through the whole finds.
- `Axioms.lean`: the laws' axioms, checked by `lake build`, which fails on
  a `sorry` or a new axiom.

`Examples/`:

- `Todo.lean`: a to-do list, in a window that shows what fits. Click an
  item's box to tick it and its x to delete it; Return starts a new item at
  the top, typing writes into it, Backspace takes a letter back, and the
  wheel scrolls. Its view is what shows of the scrolled list, then those
  rows on the screen, each `cached` and joined by `compose`, so its law
  (`viewOk`) follows from theirs. Only the rows that show are in the
  scene.
- `TodoPlay.lean` (`todo`): plays events through the to-do list, and prints
  the items left and whether the scene on screen is their view.
- `TodoWindow.lean` (`todo_window`): the to-do list in a window.
- `TodoLong.lean` (`todo_long`): the to-do list with 10,000 items.
- `Boxes.lean` (`boxes_window`): boxes in a window that measures in
  pixels (`docs/boxes.md`).

## Progred

`Progred/` is a projectional editor on deui: the core of
[Progred](https://github.com/jbrownson/progred), in Lean, with Skinny, a
subset of Lean, as its language in place of Grap. It's a separate library that depends
on `Deui`, never the reverse. `docs/progred-port.md` says what the Rust
version does, what this one decides, and what isn't here yet.

- `Gid.lean`, `Kinds.lean`, `Builtin.lean`: the data. A document is a root
  value and a table of cells; a value is a cell, a blob, a list or a record
  whose labels are cells. A record's fields can only be in label order,
  with no label twice, and a list's elements only in position order, with
  no position twice: that's their type (`Ordered`, one type for both), not
  something kept up. Kinds, literals and names are conventions on top,
  with the Rust version's cell ids, and the built-in library names them and
  holds the functions Lean supplies.
- `GidText.lean`: documents as text files; the Rust version's files read.
  `load_write` is its law: a document saved and loaded is the document.
  It's three laws end to end, one for each step between a document and
  its characters: `GidText/Token.lean` (characters and tokens),
  `GidText/Syntax.lean` (tokens and the tree of what's written) and
  `GidText/Values.lean` (the tree and the document, cells by their
  names).
- `Layout.lean`, `Display.lean`, `Derived/Forms.lean`: the projection. A
  value is drawn by the form of its kind (text, numbers, notebook,
  section, evaluation, lambda, call, value wrapper), the generic
  `kind name {fields}`, else raw, in proportional text, on one line where
  it fits the window's width, else stacked; a blob's bytes are monospace. Every drawn thing is an occurrence, which its
  spans carry, so selections, keys and clicks find their place. The
  document is drawn in parts, an entry of the root notebook each.
  `Display.lean` has what the editor's state and a part are, and the
  forms the view was first grown from, which `progred_derived` checks the
  forms it's drawn by now against.
- `Form.lean`, `Boxed.lean`, `Page.lean`, `Laid.lean`, `Moves.lean`,
  `Cards.lean`, `Window.lean`: the editor drawn as boxes
  (`docs/boxes.md`). The same forms as boxes; the page, which is the
  document's parts each laid out on its own, and kept between events
  with the law that what's kept is what laying it out from nothing gives
  (`paged_ok`), part by part and inside a part value by value: an edit
  chooses and places again the values on the way to what it changed;
  the selection moved by reading the
  pieces, the arrow keys and Tab through their stops and a press to
  what's placed under the pointer; the caret in the text being typed;
  the picker's card, the menu bar and a prompt's card, each a box of its
  own placed from the room of what it's for; and the window, whose
  events go to the editor's own handlers (`Editing.lean`), which read
  what's drawn through a `Reading`. `progred` doesn't draw with them
  yet: `progred_boxes` is the editor drawn this way, played with no
  window, checked against the text in lines, and timed.
- `Writes.lean`, `Derived/`: a part of the document, drawn by derivative.
  A part's value is a tree that mirrors it (`Derived/Tree.lean`), each
  node labelled with its path, how its place asks it to be drawn, and its
  value without what's inside. A write is an edit of the tree where it
  lands (`rewrite_ok`). A cell drawn open has its definition's tree hung
  under it (`Derived/Links.lean`, `treed_df_ok`). A form draws a node's
  own doc from its label, the definitions its keys look up, and the
  selection where it's at the node or a step in (`Derived/Forms.lean`); so
  an edit draws again the nodes that could show it, and no others. A part
  keeps notes of which cells its nodes read, a few bits a node, so a
  definition written goes only to the nodes whose notes have it, and the
  selection goes only to the nodes its path passes (`owned_ok`, which is
  for any forms: the ones for text in lines are what it's used with). `part_ok` is the law of a part's lines
  (`Derived/Part.lean`); a part is drawn with the selection, the folds
  and the errors that are in it (`tree_inside`).
- `Menu.lean`: the commands, each with its name and its key, and the
  menus they're in. The keys and the menu bar are both read from it.
- `Model.lean`, `Editing.lean`: the editor: selection, navigation by what's
  drawn, holes answered by offers as you type, lines typed in place, and
  undo, which is the changes that take a step back: a write taken back
  gives the document as it was (`write_undone`), a run of typing as one
  step (`enact_joined`). What the view reads
  can't be set directly, only changed with the change noted, so a
  model's edits say all a handler did (`emitted_all`). A line's text is kept
  once, in the document: the caret in it is two places, and after typing
  the text the caret is in is the text typed (`retype_typed`). The
  handlers ask three things of what's drawn (`Reading`: whether the
  selection is drawn, where a step lands, where a line's move does), so
  they're the same handlers whether it's drawn as text in lines or as
  boxes.
- `Skinny.lean`, `Prelude.lean`, `Run.lean`: the language, Skinny. An
  expression becomes Lean `Syntax`, built with quotations, never text, and
  is elaborated and run by Lean at run time, in an environment loaded
  once, with the prelude, so a document's code gives this program's own
  values. A parameter can have a type and a lambda what it returns; a
  lambda that calls itself needs both. Errors come back at the node
  they're about, which is drawn on red.
- `Editor.lean`, `Outside.lean`, `Main.lean`: the editor as a deui app; what
  reaches it from outside (fresh ids, evaluations' results, what
  projections that are functions give, the clipboard, files read and
  written); and the
  program. The view is deui's pieces composed, and `view_ok` follows from
  theirs: the scene on screen is the view of the model. The model's edits
  say what changed (`Model.lean`): a handler changes what the view reads
  only by a `Change`, which the model notes, so the state the app holds is
  the model the handler made. `Entries.lean` turns those edits into edits
  of the document's parts: an entry written within is its part written at
  that path. Each part keeps its own: the cells it asked for, its frames,
  and how they're laid out (`Deui/Fit.lean`). A definition written grows
  again only the parts that asked for it (`item_untouched`); typing grows
  again the one frame it's in, and what's laid out again is the frames
  above it, each walked once; a selection that only moves is a wash under
  the text, and lays nothing out.

A kind's records are drawn by its def's `projection`, written in the
document: a layout (`row`, `column`, `indent`, `either`, `words`, `faint`,
and `part`, which draws the record's own value at a field, where it's
edited), or a function of the record that gives one. A layout as it stands
is read with no code run; a function is run by Lean on each record of the
kind. `examples/projections.gid` has one of each: a fraction, and a bar as
long as its amount.

On a notebook of 3,300 lines in 300 entries (`progred_measure 300`): the
wheel takes about 40 µs, 60 with the pointer over the document, an arrow
key 75 µs, the pointer moved onto something else 20 µs, a keystroke of typing 0.2 to
0.35 ms, a function added 0.5 ms, and writing a definition that a tenth of
the entries reach 6 ms, against 30 ms to lay the document out from
nothing. On the same entries as one part, a list at the root
(`progred_measure 300 one`): an arrow key 75 µs, a keystroke 0.3 to
0.5 ms, a function added 0.8 ms. `docs/progred-port.md`
says what each of those is made of, and what's owed.

Keys: Tab and Shift+Tab go to the next and previous place a value can go;
type to fill it, and Return takes the chosen offer (Up and Down choose).
`[`, `{` and `(` in an empty place make a list, a record and a cell; a
leading `"` makes text. The arrows move over what's drawn. A record, a
list or a cell is selected whole, and washed. A text, a number or a name
isn't: selected, it has the caret in it, and the caret is the selection,
with the text's bounds outlined to show where it ends. An arrow that
arrives at one from its left puts the caret at its start, and from
anywhere else at its end; a press puts it where the press was. A line
with the caret in it, and the path a prompt asks for, behave as the Rust
version's text box does.
Left and Right step the caret, by a word with Ctrl or Alt and to the
line's ends with Cmd, and Home and End take it to the ends; an arrow that
has nowhere left to go in the line moves on from it. Shift with any of
those selects, as does Shift with a press, and the pointer held and moved.
A second press selects a word, and held and moved, by words; a third
selects the line. What the pointer is on is outlined, faintly; and with a
hole open, a press with Ctrl or Cmd on any value puts that value in it. Ctrl+A selects all of it, and with Shift none. Typing
replaces what's selected; Backspace and Delete take it away, or a
character, a word with Ctrl or Alt, or the rest of the line with Cmd, and
on an empty line the value itself. Ctrl+C and Ctrl+X copy and cut what's
selected of the text, or with none selected the value; Ctrl+V puts text
into the line, and a copied record, list or cell in the line's place.
Return on a value adds a peer after
it (Shift: before), Ctrl+Return adds within it; in a line where
something's been typed or the caret moved, Return first ends that. Escape
lets go of the selection. Backspace deletes a record, a list or a cell,
leaving a hole, and again removes the hole. Space folds or opens a cell.
Ctrl+C, Ctrl+X and Ctrl+V copy, cut and paste a value, as GID text on the
system clipboard. Ctrl+Z undoes, Ctrl+Shift+Z redoes. Ctrl+N starts a new
document, Ctrl+O opens a file, Ctrl+S saves and Ctrl+Shift+S saves as
another, Ctrl+Q quits. A file is asked for in the platform's dialog, or
where there's none by its path, typed in the window; the file's name is in
the window's title and at the bar's right, marked while there are changes
that aren't saved, and what would lose those asks first.
The menu bar has all of these, each with its key: click a heading, or
press F10 and use the arrows, Return to take an entry, Escape to leave. A
colon on a parameter gives it a type, and on a lambda what it returns.

## Building

```bash
lake build                                   # checks every law
lake build todo && .lake/build/bin/todo      # plays events through the to-do list
lake build todo_window && .lake/build/bin/todo_window   # the to-do list in a window
lake build todo_long && .lake/build/bin/todo_long       # with 10,000 items
lake build boxes_window && .lake/build/bin/boxes_window # boxes, in pixels
lake build progred && .lake/build/bin/progred examples/tour.gid # Progred, on a notebook that says what to try
.lake/build/bin/progred notes.gid                       # or on a file it makes or opens
lake build progred_play && .lake/build/bin/progred_play # plays keys through Progred, with no window
.lake/build/bin/progred_play '<tab> note <enter> eva <enter> add <enter> 1 <enter> <tab> 2 <enter>' # or keys of your own
.lake/build/bin/progred_play examples/tour.gid fuzz 300 # or keys picked at random, saying only what went wrong
.lake/build/bin/progred examples/projections.gid        # kinds drawn by projections in the document
lake build progred_measure && .lake/build/bin/progred_measure 300  # what events cost, on a notebook of 300 entries
lake build progred_derived && .lake/build/bin/progred_derived where examples/tour.gid  # the forms the view is drawn by, against the ones it was first grown from
lake build progred_boxes && .lake/build/bin/progred_boxes examples/tour.gid   # the editor drawn as boxes, on the tour
.lake/build/bin/progred_boxes play examples/tour.gid '<tab>' 7 '<enter>' '<down>'   # keys played through it with no window
.lake/build/bin/progred_boxes fuzz examples/tour.gid 300 7   # or steps picked at random, saying where the selection was left nowhere drawn
.lake/build/bin/progred_boxes check examples/tour.gid   # whether the boxes mark the occurrences the text in lines does
.lake/build/bin/progred_boxes walk examples/tour.gid 960 # whether the keys go through the selections they do by lines
.lake/build/bin/progred_boxes time 1000 examples/tour.gid 1000 # what laying out and each kind of event take, on the tour and a notebook of 1000 entries
```

Lean comes from [elan](https://github.com/leanprover/elan), at the version
in `lean-toolchain`. Progred runs Lean at run time, so `lean` has to be on
the `PATH` when it starts: it loads the toolchain's own library from there.
Its binary is large (about 235 MB), since Lean itself is linked in. Skinny's
prelude is loaded from the build's library, beside the program
(`.lake/build/lib/lean`); moved away from it, the program runs, without
the projections that are functions.
`gid_show` prints files as Progred shows them, and `gid_round_trip` reads
files, writes them and reads them again, and says whether that's the same
document: what `load_write` proves, seen in the built program.

The window needs, installed on the system, their headers to build and their
libraries to run:

- [SDL3](https://libsdl.org) (`libSDL3.so.0`), and a Vulkan driver.
- [wgpu-native](https://github.com/gfx-rs/wgpu-native) v29.0.1.1
  (`libwgpu_native.so`, and `webgpu/webgpu.h`), the version ThorVG is
  built against: its C API still changes between releases.
- [ThorVG](https://github.com/thorvg/thorvg) 1.1.4, built against that
  wgpu-native with its WebGPU engine and its C API
  (`libthorvg-1.so.1`, and `thorvg-1/thorvg_capi.h`): meson's
  `-Dengines=wg -Dbindings=capi`.

Everything that measures text, the window or not, needs
[HarfBuzz](https://harfbuzz.github.io) (`libharfbuzz.so.0`, and
`harfbuzz/hb.h` to build) and [ICU](https://icu.unicode.org)
(`libicuuc.so`, the version whose headers, `unicode/ubrk.h`, it was built
with), which most systems have.

The to-do list's view shows what fits the window's height at launch, and
doesn't follow a resize yet; Progred's does.

Tested with Lean 4.34.0, SDL 3.4.20, wgpu-native 29.0.1.1 and ThorVG 1.1.4,
on Mesa's software Vulkan driver, under Xvfb (driven by xdotool) and
headless Weston at scale 2, where it drew the same pixels as bend-deui
before the list scrolled. Only the rows that show are drawn, so the list's
length doesn't cost anything per frame: on Mesa's software Vulkan, a
keystroke costs about 23 ms of CPU with 10,000 items and ten rows showing,
and 15 ms with two items, all of it drawing.

The approach follows Phil Freeman's
[Purview](https://github.com/paf31/purescript-purview) and
[purescript-incremental-functions](https://github.com/paf31/purescript-incremental-functions),
from the theory in Cai, Giarrusso, Rendel and Ostermann, ["A Theory of
Changes for Higher-Order Languages"](https://arxiv.org/abs/1312.0658).
`Cached` is the cache-transfer style of Giarrusso, Régis-Gianas and
Schuster's "Incremental λ-Calculus in Cache-Transfer Style".
