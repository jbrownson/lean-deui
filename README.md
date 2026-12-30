# deui for Lean

deui, said "dewey": dUI, the change in the UI. A view is a pure function of
one state, and deui gives it a derivative: from the state and a change to
it, the change to the screen. A law says the derivative is right, that
applying its change gives what drawing again would, and Lean checks it. An
edit can then touch just the affected parts of the view.
[Two Piles of State](https://jbrownson.github.io/two-piles/) explains why.

This began as [bend-deui](https://github.com/jbrownson/bend-deui), in Bend,
and continues here.

## Progred structured editor

Progred demonstrates the same UI architecture as a general-purpose editor:
one graph, multiple editable projections. The extended examples include
mathematical code, a parametric implicit fidget cube and real CAM path
strategy, a woven analytic surface, a constraint puzzle, linked evidence,
programmable slicing and the editor's own Lean source.

**Start with [the native quick start](docs/native-first-use.md).** After
installing the platform prerequisites, `make run` opens the editor without
arguments. The [technical Progred guide](docs/complete-progred.md) describes
the examples, measured results and verification boundaries.
For the native direct Lean GID compiler and its bounded editing workflow,
see [authoritative Lean GID editing](docs/authoritative-lean.md).
For the actual GID-authoritative implementation modules and ordinary Lake
build, see [repository bootstrap](docs/repository-bootstrap.md).
To read the actual implementation natively, see the [trusted source workspace](docs/native-source-workspace.md).
For explicit native Lean proof feedback, see [check the current authoritative graph](docs/native-authoritative-check.md).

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
- `Scene.lean`: what's on the screen. A scene is a tree of shapes,
  targets and groups, a group at an offset from the group it's in, so moving anything
  is one edit. Every place and length in it is pixels, by its type. A group's children are edited by position, and `shift`
  translates every child from a position on, so a column takes a change in
  one edit. `hit` finds the topmost target under a point, as its path
  through each group's children and its tag. A clipped group constrains
  both drawing and hit testing to its rectangle.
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
- `Combine.lean`, `Under.lean`: what a view is put together from, each
  correct if its parts are. `mapUnder` is a list mapped under a context by
  a function that keeps what it needs for each element; `mapUnderAt` and
  `mapUnderAtU` back the cache with an `Array`, track an O(1) structural order
  invariant (`countBad`), maintain 64-entry chunked bloom-OR masks (`allBlocks`,
  rebuilt lazily on bulk diffs), and dispatch targeted context edits (selection,
  folds, and cell-definition writes) directly to only the affected indices
  (`mapUnderAt_ok`, `mapUnderAtU_ok`).
  `layers` and `keyed` put scenes one over another, and draw one afresh
  when its key changes, or when an edit is large enough that drawing afresh
  costs less. Nothing here compares a list with what it was to find a
  change: a change arrives as an edit.
- `Rows.lean`: a group's children, each there or not, taken from what
  they were to what they are. What's said of each is what becomes of it
  (it stays, it's moved, or it's drawn again, there or not), and the
  scene's edits are made from that alone, never by looking at what was
  drawn (`edits_ok`).
- `Tree.lean`: a tree taken node by node: each node's own part of what's
  drawn, from its label and a context, with places in it for its kids'.
  What a node's own is isn't said there: for Progred it's a form, which
  boxes are made of. An edit of the tree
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
  screen before the events to the one after. A handler that wants runs of
  motion or scroll samples can use `App.batches`. Each list keeps every
  sample in order, and expanding the batches gives the original input
  (`batches_events`).
- `Screen.lean`, `native/screen.c`: a window. The screen keeps a copy of
  the scene, set at launch and then changed only by the edits `turns`
  gives, which `screen.c` applies as `SceneEdit.apply` does, reading them
  as Lean values; ThorVG keeps a paint for each part that's drawn, and a
  frame only asks it to draw them. A window measures in the display's
  pixels and says its density, how many pixels a stated unit is. [SDL3](https://libsdl.org) gives the
  window, its events, the clipboard and the platform's dialogs, [wgpu-native](https://github.com/gfx-rs/wgpu-native)
  WebGPU, and [ThorVG](https://www.thorvg.org)'s WebGPU engine draws. Outside
  the proofs: what's proved stops at the scene edits sent to the screen.
- `Font.lean`, `native/text.c`: text. A text shape names a bundled
  proportional, monospace or semibold face, and `Font.width` says how wide a
  text is set in one, in pixels: what a layout measures with, and the same
  shaping the screen then draws. [HarfBuzz](https://harfbuzz.github.io)
  shapes (kerning, ligatures, marks) and gives the glyphs' outlines, which
  ThorVG fills as paths. The fonts are
  [Noto Sans, Noto Sans SemiBold and Noto Sans Mono](https://notofonts.github.io), built into
  the program from `assets/`, so a width is a function of the font, size and text alone;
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
  characters), where its words are and where a line can wrap.
  [ICU](https://icu.unicode.org) supplies the boundaries. A step back
  never goes forward and joining the pieces of a line always recovers
  the text, whatever ICU returns. `Font.carets` says where each caret
  position is drawn.
- `Pixels.lean`, `Shape.lean`, `Box.lean`, `Stops.lean`, `Placed.lean`,
  `Slots.lean`, `Items.lean`, `Nested.lean`, `Read.lean`:
  boxes, the layout the editor is moving to (`docs/boxes.md`). Sizes are
  whole pixels of the display, a type that can't be made from a bare
  number: a stated length is scaled by the window's density. A box asks
  for room from its leaves up, the width there is settles its forms, and
  placing gives each leaf its room and has it draw shapes: outlines
  filled or stroked, text on its baseline, and delimiters drawn as tall
  as what's between them. The arrow keys' stops come
  from the layout chosen, not from where things landed. A window
  measures in pixels and draws shapes as they are. A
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
  scene. Its lengths are stated in units and scaled by the window's
  density; it's made for the density and size its window opened with.
- `TodoPlay.lean` (`todo`): plays events through the to-do list, and prints
  the items left and whether the scene on screen is their view.
- `TodoWindow.lean` (`todo_window`): the to-do list in a window.
- `TodoLong.lean` (`todo_long`): the to-do list with 10,000 items.
- `Boxes.lean` (`boxes_window`): boxes in a window, their forms chosen
  for its width (`docs/boxes.md`).

## Progred

`Progred/` is a projectional editor on deui: the core of
[Progred](https://github.com/jbrownson/progred), in Lean. Slim is a read-first structured projection; the existing Skinny
notebook encoding covers a practical subset of Lean forms. A separate
bootstrap study encodes ordinary Lean's parser syntax in GID and feeds it
directly to the same Lean elaborator, rather than defining a new language. It's a separate library that depends
on `Deui`, never the reverse. `docs/progred-port.md` says what the Rust
version does, what this one decides, and what isn't here yet. `docs/laws.md`
is a draft of laws the editor might be held to, as Lean statements with
no proofs (`Spike/Candidates.lean`), and how each fared when looked at.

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
- `Occ.lean`, `Display.lean`: what's drawn of the document, before how.
  Every drawn thing is an occurrence (`Occ`): a path, what kind of place
  it is, and the face its text is in; selections, keys and clicks find
  their place by it. `Display.lean` has the selection and what's being
  typed at it, what Lean gave an evaluation, a projection's layout, how
  a value's place asks it to be drawn, and the document's parts, an
  entry of the root notebook each. A value is drawn by the form of its
  kind (text, numbers, notebook, section, evaluation, lambda, call,
  value wrapper), the generic `kind name {fields}`, else raw.
- `Form.lean`, `Boxed.lean`, `Page.lean`, `Laid.lean`, `Shown.lean`,
  `Moves.lean`, `Cards.lean`, `Window.lean`: the editor drawn as boxes
  (`docs/boxes.md`). A value is drawn by its form, in proportional text,
  on one line where it fits the window's width, else stacked; a blob's
  bytes are monospace. The page is the document's parts each laid out
  on its own, and kept between events with the law that what's kept is
  what laying it out from nothing gives (`paged_ok`), part by part and
  inside a part value by value: an edit chooses and places again the
  values on the way to what it changed. The selection is moved by
  reading the pieces, the arrow keys and Tab through their stops and a
  press to what's placed under the pointer; the caret is in the text
  being typed; the picker's card, the menu bar and a prompt's card are
  each a box of its own placed from the room of what it's for. The
  window's events go to the editor's handlers (`Editing.lean`), which
  read what's drawn through a `Reading`, and after any of them the
  selection is somewhere that's drawn, or nothing's selected
  (`Window.play_grounded`). The screen keeps the page's parts between
  frames: a part's row is in the scene while any of it shows, and the
  window notes, as it changes, what the screen is to do for the rows to
  be the ones it has (`Shown.lean`, `parts_ok`). What's sent for a frame
  takes the scene on the screen to the window's scene, drawn from nothing
  (`Window.play_frame`).
- `Writes.lean`, `Derived/`: a part of the document as a tree, kept by
  derivative. A part's value is a tree that mirrors it
  (`Derived/Tree.lean`), each node labelled with its path, how its place
  asks it to be drawn, and its value without what's inside. A write is
  an edit of the tree where it lands (`rewrite_ok`). A cell drawn open
  has its definition's tree hung under it (`Derived/Links.lean`,
  `treed_df_ok`). A node's own form is made from its label, the
  definitions its keys look up, and the selection where it's at the node
  or a step in (`Derived/Own.lean`); so an edit makes again the nodes
  that could show it, and no others. A part keeps notes of which cells
  its nodes read, a few bits a node, so a definition written goes only
  to the nodes whose notes have it, and the selection goes only to the
  nodes its path passes (`owned_ok`, which is for any forms cut this
  way). A part is drawn with the selection, the folds and the errors
  that are in it (`Derived/Part.lean`, `tree_inside`).
- `Graph.lean` lists cells and their sources, follows stored fields and
  elements, and finds reachable uses without looping through cycles.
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
  selection is drawn, where a step lands, where a line's move does), and
  know nothing else of the layout.
- `Skinny.lean`, `Prelude.lean`, `Run.lean`: the language, Skinny. An
  expression becomes Lean `Syntax`, built with quotations, never text, and
  is elaborated and run by Lean at run time, in an environment loaded
  once, with the prelude, so a document's code gives this program's own
  values. A parameter can have a type and a lambda what it returns; a
  lambda that calls itself needs both. Errors come back at the node
  they're about, which is drawn on red.
- [Spec.lean](Progred/Spec.lean) is the editor's behavioral contract.
  [Axioms.lean](Progred/Axioms.lean) checks every law there in the default
  build, alongside the guards for deui. [The law notes](docs/laws.md)
  distinguish proofs from examples and proposed laws that failed.
  - `Laws.lean` and `ActionLaws.lean` follow events through the window.
    `accounted` tracks the documents reached by undo and redo at every
    depth. `undo_history` and `redo_history` say which document the keys
    actually visit. `close_dirty` covers the window manager's close button.
  - `Storage.lean` follows paths to stored locations. `write_here` and
    `write_apart` say what a write puts there and what it leaves alone.
    `typed_text` connects that guarantee to typing through `Window.step`.
  - `Protocol.lean` covers files, the clipboard and background replies.
    `save_snapshot` ties the bytes written to the document marked clean.
    `Evaluation.lean` proves reuse of raw answers for a fixed evaluator.
  - `Projection.lean` compares the page kept across edits with a fresh
    drawing that lets each form look up any definition. Both the model
    and the drawing consult the document first, then extra libraries,
    then built-ins.
  - `ViewLaws.lean` covers menus, presets, split panes, custom offers and
    the inline and stacked choices of built-in forms. A user projection
    can supply alternatives with different stops. `choose_stopMarks_eq`
    requires matching stops throughout the box. `Page.lean` proves that
    Tab advances through a fixed piece even when a field occurs twice.
- `Editor.lean`, `Entries.lean`, `Outside.lean`, `Main.lean`: the
  model's edits; a thin `IO` runner (`Outside.lean`, delegating all state
  transitions to the pure `Progred/Protocol.lean`) for what reaches the editor
  from outside (fresh ids, evaluations' results, function projections and
  errors, external `.gid` libraries via `--lib` or a document's `libraries`
  field, the clipboard, platform dialogs, files read and written); and the
  program, which runs Skinny evaluation and projection functions asynchronously
  on a background task (`Outside.editsAsync`) so typing never blocks. The model's
  edits say what changed (`Model.lean`): a handler changes what's drawn only
  by a `Change`, which the model notes, so the state the window holds is
  the model the handler made (`emitted_all`). `Entries.lean` turns those
  edits into edits of the document's parts: an entry written within is
  its part written at that path. Each part keeps its own tree, forms and
  boxes; typing makes again the forms on the way to what's typed, and
  chooses and places again the values those are in; a selection that
  only moves is an outline under the page, and lays out only the values
  whose forms show it.

A kind's records are drawn by its def's `projection`, written in the
document: a layout (`row`, `column`, `panes`, `indent`, `either`, `words`, `faint`,
`center`, `rule`, `pad`, `border`, `drawing`, and `part`, which draws a field
where it's edited), or a function of the record that gives one. The editor
can read a layout before its drawing layers run. For a projection function,
Lean computes the layout for each distinct record of the kind. A failure
appears on the affected records. `examples/projections.gid` shows both
with a centered fraction and a tally that draws one dot per count.

Try adding a note to the fraction. Press Ctrl+5 for Custom Projections, then
Right to select the first fraction, then Ctrl+Return. Type `note`, press
Return, type `"hello` and press Return. The note appears in braces beside
the fraction or below it if space is tight. Press Ctrl+P to see the note
alongside `over` and `under` on the record. Both fractions now show their
fields and the tally still draws dots. Press Ctrl+P again to restore the
fractions. The View menu names the nearest custom kind at the selection.
Each pane can inspect its own set of kinds. Ctrl+1 restores normal presentation in that pane.

To select a whole expression from inside it, use **Edit → Select Parent**
(Ctrl+U). For example, from the `3` in `(2 + 3)`, press Ctrl+U and Ctrl+C
to copy the addition. Repeated Ctrl+U walks up through visible values,
stopping at the notebook entry.

Normal presentation follows the graph: authored kind projections take precedence,
and registered native forms cover the core vocabulary. There is no code mode
to choose. The View menu offers **Normal View** (`Ctrl+1`), **Inspect Fields**
(`Ctrl+2`, kinds and literals with projected forms disabled), and **Inspect Raw GID**
(`Ctrl+3`, short IDs, hex blobs, lists, records and scalar encodings) for inspecting
the same graph. Split Pane (`Ctrl+\`, switch with
`Ctrl+Shift+\` or clicking the other pane) shows two views of the same document
side by side. Each pane has its own folds, inspection choices and scroll position.
Use **Open Selection Beside** (`Ctrl+E`) on a value to work on it in the other
pane. On a reference or cell name it opens the definition. Both panes edit
the same document and share the selection and undo history. Close the split
with `Ctrl+\` to see the whole document again. Opening a document resets
both views to the top left.

The **Navigate** menu works across the document and its libraries.

- **Go to Definition** (`Ctrl+G`) follows a selected reference in this pane.
  **Go Back** (`Ctrl+[` or the Back button) returns to the last place you
  jumped from in this pane, skipping deleted places. Undo a deletion before
  going back and you can return there again. Back reveals the destination
  in the current layout. Selecting and scrolling add no history entries.
- **Field Definition** (`Ctrl+Shift+L`) opens the definition of the selected
  field's key. You can also Ctrl-click its label. A plain click selects the
  value. For a local definition with a text name, choose **Rename…** to
  change the name everywhere in one undo step. Escape cancels. When filling
  a slot, Ctrl-click still picks the label into that slot.
- **Find References** (`Ctrl+Shift+G`) lists uses of the selected cell,
  including field keys. Each row highlights the use in a one-line preview
  and shows its path when there's room. Search by path or preview text.
  For example, in the observatory tracker, filtering Ravi's references
  by `dome` finds the owner of “Test dome controls”. Choosing a row jumps
  to that use. A shared definition is searched once, even if several
  references lead to it.
- **Browse Cells and Libraries** (`Ctrl+L`) searches by name, abbreviation,
  cell ID or operator. Try `*` or `×` to find `multiply`.
  Choose **Libraries** or press Tab to see imported files and
  built-ins. Use the wheel or arrow keys, then click a row or press Return
  to inspect a cell or follow a link. `Ctrl+[` restores the previous search.
  Escape closes the browser. **Open definition** appears when a path from
  the document root reaches that cell. Disconnected cells can still be
  inspected in the browser.

In `examples/print-shop.gid`, try `Ctrl+L`, type `sbttl` and press Return.
Choose **Find references**, then the call in `quote`. Follow it with
`Ctrl+G` and use Back to return to the call.

A field's `offers` can supply custom picker suggestions, external `.gid` files
can be loaded as read-only libraries (`--lib <file.gid>` or a document's
`libraries` field), and Skinny supports `let` bindings, record and list helpers
(`hasField`, `isKind`, `elements`, `head`, `tail`, `isEmpty`, `nth`, `>`, `≤`,
`concat`), math and color builtins (`rgb`, `opacity`, `sin`, `cos`, `sqrt`, `pi`,
`neg`, `toFloat`, `toNat`), repeatable draws (`random key`, `random between`),
and live 2D vector drawings (`drawing`, `line`, `circle`, `rect`,
`point`, `polygon`, `polyline`, `label`, `linked`) rendered directly in
evaluation outcomes and projections.

In an empty document, click the prompt or press Tab or Return to choose a
starting point. Return on Notebook makes one and opens its first entry.
If you cancel the entry, click **+ Add entry** or press Tab or Return
to start again. Or, in the starting point picker, type `draw`
and press Return for an editable drawing. Tab there opens the first shape.
Typing searches ordinary values too. For instance, `not` finds the
function before `notebook`. You can also type `ntbk` to find `notebook`.
The picker underlines matching letters and puts adjacent matches before
abbreviations. Raw GID keeps the ordinary picker.

[Planning](examples/tasks.gid) defines a Task, gives it a row projection
and defines `capacity` in Lean. [The schedule](examples/schedule.gid)
imports that library. Open the schedule and edit a title, owner or number
of hours in place. Ctrl+2 reveals the records. Ctrl+1 restores the rows.

To make a library, choose **Library** at an empty root. Name it and Tab
into the first definition. Choose **new def**, name it and Tab through
its field names. Tab past the empty insertion point to reach
`projection`. Choose `row`, then `part` for an editable field or
`faint` for a caption. A part offers this definition's fields first.
The library's functions list accepts named lambdas.

For a static reusable definition, use **File → Attach Library…** in the
consumer and **Reload Libraries** after editing the source file. A selected
local static definition can also be exported as a small standalone library
rather than saving a whole notebook. See [static libraries](docs/static-libraries.md)
for closure, readonly source and validation rules. The older manually authored
`libraries` path-list format is still a document encoding, not the preferred
first-use workflow.

For an eligible computed projection, choose **Edit → Use Bounded
Projection** on its kind, then export that actual local definition as
`.portable.gid`. Attach it in a different notebook and edit new
instances there; the imported source is readonly and evaluated only by
the bounded profile. Open the source file to edit it, Save, then Reload
in the consumer. See [reusing computed projections](docs/kind-authoring.md#reuse-a-computed-projection-in-another-document)
for the exact native workflow and v1 limits.

A library can contribute a template with a **starting point** cell.
Give it a name and a value. Choosing it puts that value at the root in
one undo step. Cell references still point to the same definitions, so
keep the library loaded if the value depends on it. To try both sides
with the headless editor, run

```sh
.lake/build/bin/progred_play '<tab> starting <enter> greeting <enter> <tab> "hello <enter>' '>/tmp/greetings.gid'
.lake/build/bin/progred_play --lib /tmp/greetings.gid '<tab>' 'greet <enter>' '<c-z>'
```

Press Ctrl+6 for `examples/iop-tree.gid`, the flowering tree inspired by
Bret Victor’s *Inventing on Principle*. Ctrl/Cmd-drag **branch length** to
grow the tree or **blossom radius** to change the flowers. Horizontal motion
changes the value, vertical motion changes the precision, and one Undo
reverses the drag. Ctrl/Cmd-click a branch or blossom to select its
parameter. Scroll down to **Program** to edit the functions that generate
the scene. Use a horizontal wheel or trackpad to pan across long expressions.

The tree's root is a record whose projection calls `panes` with a drawing
on the left and a column of editable fields on the right. The pair shares
one scroll position. A side that fits vertically stays in view until the
other side ends. Below 600 logical units of page width the two stack in
reading order. A projection can nest pairs or put one in a notebook entry.
The arrangement travels with the document. The scroll position, selection
and View menu settings belong to the window.

The canvas and controls are available as soon as the document opens.
In a projection's `drawing`, the shapes can include literal graphics and
expressions returning lists of graphics. Wrap a layer in
`{isa: async, expression: …}` to display the rest of the layout without
waiting for it. The tree uses three such layers. Change **petals** and
Lean runs only the tree again. The sky and mountains keep their answers.
A failed layer leaves the others and the editable program in place.

A whole projection function can also be wrapped in `async`. Ordinary
projection code runs first. The window waits up to 32 ms for it, then
remains usable even if the function never returns. Notebook evaluations
run in the background as before.

When Lean marks a value in red, hover over the evaluation error to
highlight that value. Click the error to select it and bring it into
view. A message without a visible source has no link.

With O(log N) binary-search targeted part dispatch and 64-entry chunked
bloom-mask cell-write skipping (`Deui.Lists.mapUnderAtU` + `Progred/Derived/Own.lean`
+ `Progred/Laid.lean`), O(1) incrementally cached page height (`Kept.height`),
array-backed bulk piece updates (`applyFastWithHeight`), zero-allocation
early-exit `Page` queries (`Progred/Page.lean`), and single-pass early-exit
viewport row updates (`Progred/Shown.lean`), the following sample timings
were measured with `progred_measure 1000`. The figures cover selected
events in a notebook split into entries. They exclude native drawing and
run before live projections evaluate. To measure the loaded tree, run
`progred --bench-draw examples/iop-tree.gid`. Its scroll timing includes
scene edits and drawing, with four wheel movements per frame. Check the
reported distance since frames at the end of a page can be stationary.

- **1,000 entries** (164,002 boxes): wheel `30 µs` (+ `135 µs` frame), arrow
  key `46–49 µs` (+ `135–151 µs` frame), pointer move `0 µs` (+ `144 µs` frame),
  press `101 µs` (+ `155 µs` frame), typing `190–245 µs` (+ `301–311 µs`
  frame), function added `394 µs`, undo/redo `520 µs`, window resize `853 µs`
  (+ `156 µs` frame, 22 parts).
- **10,000 entries** (1,640,002 boxes): wheel `36 µs` (+ `139 µs` frame),
  arrow key `69–131 µs` (+ `149–161 µs` frame), pointer move `0 µs` (+ `152 µs`
  frame), press `110 µs` (+ `165 µs` frame), typing `238–331 µs`
  (+ `179–333 µs` frame), function added `373 µs` (40× faster than full scan),
  undo/redo `511 µs` (45× faster than full scan).

The size of a part matters. The same 1,000 entries can be laid out as
a notebook or as one list (`one`). These are median times in milliseconds
from three paired runs on the same CPU core at width 1,000. Both builds
used the same `progred_measure` script. The earlier build (`3ecd515`)
read a part's lines on the first arrow. Now each value keeps its lines
with its chosen boxes. Times exclude the frame and native drawing.

| Event | Notebook before | Notebook after | One part before | One part after |
|---|---:|---:|---:|---:|
| First page | 757 | 772 | 941 | 958 |
| First Down | 0.253 | 0.130 | 32.4 | 1.54 |
| Next 19 Down keys, each | 0.027 | 0.020 | 0.073 | 0.066 |
| Rename the last entry with the selection near the top | — | — | 9.43 | 10.67 |
| First Down after that rename | — | — | 27.49 | 0.110 |
| First Up from the last entry | — | — | 43.0 | 10.5 |
| Next 19 Up keys, each | — | — | 11.7 | 9.86 |
| Typing a character | 0.163 | 0.176 | 8.66 | 9.18 |
| Undo or redo | 0.429 | 0.496 | 23.2 | 26.4 |
| Writing every definition | 891 | 830 | 1,025 | 1,066 |

The rename and the following Down together took 36.9 ms before and
10.8 ms after. Typing and undo also pay for joining the lines, even
if no arrow follows. Moving near the end still searches rows from the
top. Timings vary, especially for edits of newly minted cells whose
bits may coincide with other cells' bits. In one notebook run with
the new build, undo and redo took 42.6 ms each. The equality proofs
give no bound on the cost of an edit.
`docs/boxes.md` says what each stage of the box pipeline is made of.

Tab and Shift+Tab go to the next and previous place a value can go.
With nothing selected they start at the first and last place respectively.
Type to fill it, use Up and Down to choose an offer, and press Return to take it.
Tab also takes a typed choice. If that opens a new field, typing continues
there. Try `=` Tab `+` Tab `2` Tab `3` Return in a blank notebook entry.
The first `=` starts a calculation. Inside it, `=` compares two values.
Select the plus sign and type `*` Return to multiply the same two numbers.
Escape cancels a pending change and Ctrl+Z undoes a completed one.

Type `0x` followed by two hex digits per byte to make a blob. In Raw GID
you can edit the bytes directly. An unfinished byte stays in the editor
until you complete it or leave the field.

An integer fits in 64 unsigned bits. Typing a decimal point or a minus
sign in an integer changes it to a Float. It stays a Float if you later
type a whole number. While a number is incomplete, the editor shows the
last valid value, which is what calculations and saving use. Return
leaves the draft open for correction. Escape drops the unfinished
spelling. Use Ctrl+Z to undo the whole edit.

When you add a field to a record, the new name is provisional until you
supply its value. Escape at the empty value drops the name too. One
Ctrl+Z removes a newly completed field and its new name together.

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
selects the line.

With a hole open, Ctrl/Cmd-click a value to put it in the hole. Otherwise,
hold Ctrl or Cmd to outline draggable numbers. Keep the key down and drag
left or right to adjust a number. A horizontal arrow appears during the drag. Move
down for finer steps or up for coarser ones. Changing height leaves the
value already reached alone. One Undo restores the number you started
with. Hovering or Ctrl/Cmd-clicking a linked graphic in a live 2D drawing highlights or jumps to
its source expression (and vice versa).

Ctrl+A selects the text of the current field. Press it again to select
the root of the active pane. Outside a field, or in an empty field,
Ctrl+A goes straight to that root. Ctrl+Shift+A clears a text selection.
Typing replaces what's selected. Backspace and Delete take it away, or a
character, a word with Ctrl or Alt, or the rest of the line with Cmd, and
on an empty line the value itself. Ctrl+C and Ctrl+X copy and cut what's
selected of the text, or with none selected the value; Ctrl+V puts text
into the line, and a copied record, list or cell in the line's place.
In the completion list, pasting one line of plain text edits the search.
Move the pointer over a match or use the arrows to choose it. Return
takes the highlighted row. To paste a note, type `"` before pasting
and press Return. A copied value or a multiline note fills an empty
value slot directly. Text literals keep pasted line breaks. Shift+Return
inserts one.
Home and End move within the current line. Ctrl+Home and Ctrl+End reach
the ends of the entire field. Up and Down aim for the same horizontal
position even when passing through a shorter line.
Saving or moving the caret ends a run of typing. Cut and paste each get
their own undo step when they change the document. Pasting with an empty
clipboard leaves the selection alone. Pasting the same text over itself
keeps Redo available. Undo or redo back to the saved version clears the
unsaved marker.

Return on a value adds a peer after it. Shift+Return adds one before it,
and Ctrl+Return adds within it. After typing or moving the caret in a line,
Return first ends that edit. Escape cancels a list insertion and returns
to the element you started from. Backspace on a selected value deletes it,
leaving a hole where the projection allows one. In a list, Backspace leaves
the hole towards the previous element and Delete towards the next.

Space folds or opens a selected cell, section, ordinary list or record
without a kind. In Raw it works on all records. Use Ctrl+Up to collapse
or Ctrl+Down to expand from the keyboard. Click the triangle on a collapsed
list or record to reopen it. A section's triangle toggles its body and its
title stays editable. Following a drawing link into a folded container
reveals it until the selection leaves. Each pane keeps its own folds.
Folding leaves the saved document and undo history unchanged.

Ctrl+C, Ctrl+X and Ctrl+V copy, cut and paste values. After a cut, Paste
fills the same hole, including when Undo or Redo brings that hole back.
If the projection hides it, the selection clears and Paste has no target.
If the clipboard refuses the copy, the value stays in place. The clipboard offers
a copied value as both a tagged structure and GID text. Text copied from
a line stays plain text even if it spells a GID file. Ctrl+Z undoes, Ctrl+Shift+Z redoes. Ctrl+N starts a new
document, Ctrl+O opens a file, Ctrl+S saves and Ctrl+Shift+S saves as
another, Ctrl+Q quits. A file is asked for in the platform's dialog, or
where there's none by its path, typed in the window; the file's name is in
the window's title and at the bar's right, marked while there are changes
that aren't saved, and what would lose those asks first.
Click a menu heading, or press F10 and use the arrows, Return to take
an entry, Escape to leave. Home and End jump to the first and last
enabled entries. Command shortcuts still work with a menu open.
In a narrow window, click **Menu** and use
the arrows beside the title to switch menus. In a short window, the up
and down arrows on the menu turn pages. Shortcuts appear where they fit.

Try [the observatory tracker](examples/observatory.gid) for a graph made
entirely in the editor. Click Ravi on a task and press Ctrl+Shift+G.
Two tasks and one milestone refer to the same person. Press Escape,
then Ctrl+G to visit the definition. Edit the name, then use Navigate
→ Go Back to see all three references change. Ctrl+Z undoes the rename.
The Task and Milestone definitions at the top supply the fields for new
records. In a new entry, both `Tas` and `Task` highlight **new Task**,
which creates a record and opens its title. **Task** refers to the
existing definition. **new cell “Task”** creates a separate cell with
that name, and **"Task"** inserts plain text.

A colon on a parameter or let binding gives it a type. In the normal view,
press colon again after choosing a parameter's type to set the function's
return type. A colon on the function or its parameter list also works.

Try [the print shop](examples/print-shop.gid). Change the discount
threshold from 50 to 51. Only the middle quote changes, from 1,425
to 1,550 cents. Undo, then click `copies` in the parameter list of
`quote`, press Ctrl+A and type `quantity`. Its uses and the labels on
all three calls change with it. The parameter of `subtotal` keeps its
own name. When entering an expression, the picker puts the nearest
matching parameter or let binding first among cells and marks it
`local`. A binding it shadows is marked `outer`.

[Sum of odd squares](examples/odd-squares.gid) passes functions to
`filter`, `map`, and `fold`. In a function field, typing a function's name
offers the function itself first. In an expression, the same name starts
a call. Change the range count from 10 to 12 to include 11² in the sum.

The **Examples** menu opens the Editor Tour (Ctrl+4), Custom Projections
(Ctrl+5), or the Inventing on Principle Tree (Ctrl+6). Each opens in the
current window as an untitled copy in its normal presentation. If you
have unsaved changes, the editor asks before replacing them. Ctrl+S asks
where to save your copy.

## Building

On an Apple-silicon Mac or x86-64 Linux, after installing the prerequisites
for your platform, launch the editor without parameters:

```bash
make run
```

Choose an existing GID using File → Open, ordinary Lean with File → Import,
a workspace through File → Open Lean workspace, or a bundled document through
Examples. Missing system prerequisites are reported, not installed. The Mac launcher
provisions pinned project-local native dependencies; Linux checks a
manually installed compatible SDK. Both build the `progred` target
incrementally. Use `make check-deps` to check prerequisites without
installing or building anything. See [native Mac](docs/native-macos.md)
or [native Linux](docs/native-linux.md) for the platform prerequisites.
Other platforms are not supported by the developer launcher. For ordinary
headless proof and development targets, use the Lake commands below.

```bash
lake build                                   # checks Deui and Progred, including both sets of axiom guards
lake build todo && .lake/build/bin/todo      # plays events through the to-do list
lake build todo_window && .lake/build/bin/todo_window   # the to-do list in a window
lake build todo_long && .lake/build/bin/todo_long       # with 10,000 items
lake build boxes_window && .lake/build/bin/boxes_window # boxes, in pixels
make run                                              # native Progred; choose Examples → Editor Tour
lake test                                    # edit, save, reopen and exercise the editor examples
lake exe completion_probe                    # experiment with Lean's expected types and candidate checking
lake build progred progred_integrity && bash Spike/window.sh   # check the native window under Xvfb
lake build progred_play && .lake/build/bin/progred_play # plays keys through Progred, with no window
.lake/build/bin/progred_play '<tab> note <enter> eva <enter> add <enter> 1 <enter> <tab> 2 <enter>' # or keys of your own
.lake/build/bin/progred_play examples/projections.gid walk # Tab and arrows in all four presets at three widths
.lake/build/bin/progred_play examples/tour.gid fuzz 300 # or keys, the pointer and the window's size picked at random, saying only what went wrong
.lake/build/bin/progred_play examples/tour.gid fuzz 300 7 candidates # and how the candidate laws of docs/laws.md fared
.lake/build/bin/progred examples/projections.gid        # kinds drawn by projections in the document
.lake/build/bin/progred examples/print-shop.gid         # two functions and three live quotes in cents
.lake/build/bin/progred examples/odd-squares.gid        # filter, map, and fold over a range
.lake/build/bin/progred examples/iop-tree.gid           # live Inventing on Principle tree: 2D number scrubbing + vector drawings + source↔drawing links
.lake/build/bin/progred --bench-draw examples/iop-tree.gid  # evaluated drawing and wheel frames, including the renderer
lake build gid_show && .lake/build/bin/gid_show 400 examples/tour.gid  # a file's page as text, at a width
lake build progred_measure && .lake/build/bin/progred_measure 1000 examples/tour.gid 1000  # the tour and a notebook of 1000 entries
.lake/build/bin/progred_measure 1000 one examples/tour.gid 1000  # the same entries in one part, including arrows near the end
```

Lean comes from [elan](https://github.com/leanprover/elan), at the version
in `lean-toolchain`. Progred runs Lean at run time, so `lean` has to be on
the `PATH` when it starts: it loads the toolchain's own library from there.
Its binary is large (about 235 MB), since Lean itself is linked in. Skinny's
prelude is loaded from the build's library, beside the program
(`.lake/build/lib/lean`); a missing or incomplete runtime module tree
is a startup error, never a partially functional editor. The same required
layout applies to native source/check workers. See the
[local runtime staging plan](docs/runtime-layout.md).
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

For editor changes, run `lake test`, `bash Spike/integrity.sh` and
`bash Spike/window.sh` after building the editor. The integrity script builds
the native probes and injects file failures. The window script uses `xvfb-run`, `xdotool`, and ImageMagick
to exercise the real clipboard, file and window title. It compares the
pixels after paste, undo and reopening in a fresh process. It also checks
that scrolling one pane leaves the other in place. It prints the
temporary directory with the screenshots for visual review.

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
