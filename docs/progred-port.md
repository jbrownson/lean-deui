# Progred in Lean: the port's notes

Progred is a projectional editor ([jbrownson/progred](https://github.com/jbrownson/progred),
in Rust). `Progred/` here is its core, in Lean, on deui, with Skinny, a subset
of Lean, in place of its language Grap. This file records what the Rust version does
(surveyed from its docs and code, November 2026) and what this port decides.
The Rust paths are under `progred/` in that repository.

## What the Rust version does

### Data (GID), `gid/src/`

- `CellId`: 128 random bits, written as exactly 32 lowercase hex digits. Minted
  only from the OS's random numbers, never derived from a name.
- `Value`: `Cell(CellId) | Blob(bytes) | List | Record`. No string or number
  atoms.
- `Record`: `CellId` label to `Value`, sorted by label, unique.
- `List`: values keyed by a `Position`: a non-empty byte string whose last byte
  is non-zero, read as a binary fraction, ordered lexicographically.
  `between(low, high)` mints one strictly between; `(None, None)` gives `[0x80]`;
  `spread(n)` gives n evenly spread. List equality ignores positions.
- `Document`: `root : Option Value` and `cells : CellId -> Value`. A cell with no
  entry is bare. A place with no value is a hole, never a stored value.
- `Step`: `Key(CellId) | Element(Position) | Follow`; a path is a list of steps.

Conventions, with fixed ids:

| Convention | Shape | Id |
|---|---|---|
| kind | field `isa` holding a kind cell | `isa = dbd7e1a38e30425fb1b408b2e446bb1b` |
| literal | `{isa: <kind>, bytes: <blob>}`, other fields allowed | `bytes = fe06bf0459d2598aa29b30302e3b29b8` |
| text | literal, UTF-8 | `text = 332529b8ea83a7ba10fd7f6d942e5016` |
| f64 | literal, 8 little-endian bytes | `f64 = ed11fde03b7c2c1ba2fccc3cdba5d561` |
| name | field `name` on a cell's definition; text | `name = 02e562654d6d0828d3a7559e6f75fffe` |
| kind definition | `{isa: def, name, fields: [cells], projection}` | |
| section | `{isa: section, name, body}` | `body = ac7cc432…` |
| notebook | `{isa: notebook, entries: [values]}` | |

An unnamed cell shows as `…` and its last 5 hex digits.

### GID text, `progred/src/gid_text.rs`

One envelope with optional quoted keys `"binders"`, `"cells"`, `"root"`, binders
first:

```
{
  "binders": { "name": 02e562654d6d0828d3a7559e6f75fffe, "isa": dbd7e1a3…, },
  "cells": { over: {name: "over"}, half: {isa: fraction, over: {isa: f64, bytes: 0x000000000000f03f}}, },
  "root": { isa: notebook, entries: [ half, ] },
}
```

- `value := "text" | 0x<even hex> | bare | { label: value, … } | [ (0x<pos>:)? value, … ]`
- `bare` is `[A-Za-z0-9_]+`: a cell id if exactly 32 hex digits, else a binder.
- Quoted text is sugar for `{isa: text, bytes}`; escapes `\" \\ \n \t`.
- A blob followed by `:` in a list is a position; all or none, strictly
  increasing; with none, `spread` assigns them.
- Lenient: hex case, trailing commas, missing envelope keys, unbound binders (a
  fresh id is minted on first use).
- Printer: binders sorted by name; cells named first by (name, id) then by id;
  record labels by id; list positions always written; two-space blocks with
  trailing commas; a value prints as quoted text only when it's a text literal
  with no other fields; every id gets a binder (loaded, else the sanitized name,
  else `_` and the last 5 hex digits, `_2`, `_3` on collision).

### Editor model

- `Model { doc, saved, selection, history, workspace }`; undo is whole-state
  snapshots (doc, selection, folds); an unchanged write records nothing; a run
  of line edits is one step.
- A location is a start (root or a cell) and a path; a write through a `Follow`
  lands in the followed cell's definition. An occurrence path is the path as
  drawn, from the root, so two drawings of one cell are two selections.
- Selection stages: `Edge` (a value), `Pending` (a value being authored where
  there is none), `Label` (a new field's label).
- All edits are `set_value(location, value)` and `delete_edge(location)`.

### Display

Projection choice, first that accepts: the kind's def's projection, the
projection registered for the kind, library partials, the generic kinded-record
form, Raw.

- Raw blob: `0x…` hex. Raw cell: `(definition)`; folded: `(kind name …)` or the
  short id; closed by default when it is a record's `isa`, in a cycle, or nested
  in another cell's value while holding cells. Raw list `[…]`: inline with dim
  `, `, else one per line. Raw record `{…}`: `label: value, …` inline, else a
  column; a value sits beside its label, else below it indented. Fields: named
  labels by name, then unnamed by id.
- Layout: alternatives, the first that fits a ribbon of about 70 characters,
  else stacked.
- Kinded record: `kind name {fields}`, the def's fields first, each a slot when
  missing. Text draws as `"…"`, a number as digits with a dim type tag.
- Colors: names blue (20,91,219), labels violet (123,63,199), strings orange
  (195,65,0), dim and ids grey (102,115,139), ink (33,43,65), delimiters
  (141,155,179), paper white. Selection: accent (0,122,255) wash at 0.22 with a
  ring. Read-only ground: faint blue. Absent or failed: red wash.
- Notebook: entries one under another, numbered in a dim margin. Section:
  `▾ name` over an indented body. Evaluation: `expression → result`, the result
  read-only.

### Interaction

- Arrows: every drawn occurrence is a stop, a container before its contents.
  Left/Right: the adjacent stop in reading order. Up/Down: the first stop on the
  adjacent line. In a line editor, arrows move the caret until an edge.
- Tab / Shift+Tab: only tab stops, in draw order: every writable hole, every
  list insertion point (before, between, after, and in an empty list), the end
  of each record with no `isa`, and a label being added. Arriving opens the
  place; leaving it untouched adds nothing. With text typed, Tab commits the
  chosen offer and moves on.
- Enter on a resting value adds a peer after it (Shift: before): a list sibling,
  or a new field on the record holding it. Cmd/Ctrl+Enter adds within: a field
  on a record, an element on a list (Shift: first), the first value of a bare
  cell. While typing, Enter ends typing.
- Backspace/Delete on a resting value: delete it, leaving its place selected as
  a hole; again on the empty hole: remove the hole (Backspace lands on the
  previous sibling, else the container; Delete on the next stop).
- Typing on a value drawn as a line (text, number, name, hex) edits it in
  place, written through on each valid parse. Typing on any other resting value
  opens a picker over it seeded with the character; Escape restores it.
- Picker: a card under the query, up to 8 rows; Up/Down choose; Enter or a
  click commits; rows show a dim `new` prefix, the text with matched spans, the
  kind, a detail. Ranking: prefix, substring, their case-insensitive forms,
  fuzzy. In an empty query, `(` makes a new cell, `[` a list, `{` a record. Raw
  offers: a reading that spells the query exactly, the constructors, typed
  readings (numbers when it parses), text `"query"` (for a label hole, a new
  label cell named as typed). A leading `"` forces text; `0x…` is a blob. A
  label hole offers only cells the record lacks; for a kinded record, the def's
  missing fields. An `isa` hole offers the document's defs.
- Escape: a picker returns to its origin; otherwise clears the selection.
- Space toggles the fold of the selected foldable.
- Mouse: click to select; a click on whitespace deselects; Cmd+click a value
  picks it into the open hole (how an existing cell is reused).
- Cmd/Ctrl+Z undo, +Shift redo; Cmd+C/X/V; Cmd+S save.

### What depended on Grap

Evaluation, value wrappers, the call and lambda projections, scope analysis for
completion, defs' `projection` and `offers`, handlers written in Grap.

## What this port decides

- **One repository for now.** `Progred` is a Lake library here that depends on
  `Deui`, never the reverse; it can move to its own repository.
- **Skinny in place of Grap.** A small functional subset of Lean, stored as GID
  in Grap's shapes (`lambda`, `call`, `value wrapper`, `evaluation`), is turned
  into Lean `Syntax` with quotations (`Progred/Skinny.lean`), never text,
  elaborated into an environment loaded at run time and run by Lean's
  interpreter (`Progred/Run.lean`). A syntax node's position is the number of
  the value it came from, so an error comes back at its node.
- **Types are expressions.** A parameter's `type` is on its definition and a
  lambda's `returns` on the lambda; Nat, Int, Float, Text, Bool, List and
  Function are in the library. They're optional, except that a lambda that
  refers to itself needs them, and becomes a `partial def`: Lean wants a
  recursive definition's type before its body, and without a proof that it
  ends, `partial` is what runs.
- **A projection is a layout, or a function that gives one.** A def's
  `projection` is a Skinny expression. Where it's a layout as it stands, calls
  of `row`, `column`, `indent`, `either`, `words`, `faint` and `part` with
  nothing to work out, it's read as data and no code runs, as the Rust
  version's templates are. Otherwise it's a function of the record: Lean runs
  it on each record of the kind, outside the pure update, and what it gives,
  a layout as a value, comes into the model as data (`Model.layouts`), as
  evaluations' results do. So the view stays a pure function of the model, and
  its derivative's law holds. `part` draws the record's own value at a field,
  so it's edited where it's drawn; a field with no value is a hole. A
  projection that fails leaves its records drawn as records.
- **Skinny's prelude is this program's own code.** `Progred/Prelude.lean` is
  built into the program and loaded, as the module the build made, into the
  environment code is elaborated in. A function a document defines takes and
  gives `Progred.Value`, with nothing converted between.
- **Functions Lean supplies** are cells of the built-in library, each with its
  parameters as cells, since a call labels its arguments by them: add,
  subtract, multiply, divide, remainder, equals, less, and, or, not, if,
  append, length, map, filter, fold, range, show (`Progred/Builtin.lean`).
- **Proportional text, measured as it's drawn.** Layout is in pixels: a doc
  chooses its inline or its stacked form against a ribbon, the window's
  width, as the Rust layout's alternatives do, by widths HarfBuzz gives for
  the fonts built into the program (`Deui/Font.lean`), the Rust version's
  two: Noto Sans for the document and the interface, and Noto Sans Mono
  for a blob's bytes, which read better in columns. A width is a function
  of its text, so the layout stays a function of the model and its laws
  don't change. Shaping costs more than anything else done with a text,
  so a span keeps its width from when it's made, with a proof that it's
  its text's (`Span.measured`, read as `measure_width`): a span can't be
  made, or its text changed, with a width that isn't, and the layout, the
  drawing and the keys read the one kept. Nothing else remembers a
  width: the same text in two spans is shaped twice, which is what laying
  a document out from nothing pays (30 ms, where a memo across spans, as
  the Rust version's `TextCache` is, would make it 21). Glyphs' outlines
  aren't kept either, having been measured: on a wheel turn that brings
  42 labels into the window, their outlines take 0.15 ms (3.6 µs a
  label, shaping included), ThorVG's own work on the new shapes 0.6 ms,
  and drawing the frame 12 ms on Mesa's software Vulkan. A label's
  outline is built once, when it comes into the window. A span's width
  is rounded to a pixel, and a span is shaped by itself, so there's no
  kerning across two spans.
- **A line being typed is a field, and the hard parts are libraries'.**
  What's typed in the document, and the path a prompt asks for, are a
  `Deui.Field`: text, a caret, and where what's selected is anchored,
  with one set of keys (`fieldKey`). Where a caret can stand and where
  words are is ICU's to say, and where a caret is drawn HarfBuzz's, from
  the text shaped whole, in one span. The behaviours
  are the Rust version's text box's (`ui/puri/src/edit.rs` there), with
  its keys: a press on a line selects it and starts typing in it, the
  caret at the nearest place to the press, and with Shift what's
  selected reaches there; the platform counts the presses of a row, and
  the second selects a word, the third the line (`Field.pressed`); the
  pointer held and moved selects, by words after a second press, the
  word pressed kept (`Field.dragged`, and the model's `drag`, which is
  the place pressed and which press it was). The laws say the second
  press selects the word and only that, the third everything, and that
  no move of the pointer loses the word pressed (`pressed_word`,
  `pressed_all`, `dragged_word`). A key that would change nothing in
  the line isn't the line's (`fieldKey` gives nothing), which is how an
  arrow at the line's end moves on from it. Cut with nothing of the
  text selected takes the value. What's pasted goes into the line,
  unless it's a document that's more than a line, which goes in the
  line's place: the Rust version tells the two apart by a clipboard
  format of its own, and here the clipboard is text, so text that
  spells a record is taken for one. The play harness presses and moves
  the pointer too (`@x,y`, `@2h:x,y`, `~x,y`, `^`), and the fuzz mixes
  those in. As in the Rust version, a line that's selected is always
  being typed in: there's no line selected whole with no caret, the
  caret is the selection, and what's selected is what's selected of the
  text. `withCaret` says so where a selection is made: one resting on
  a text, a number or a name that can be written has the caret at its
  end, and one an arrow arrived at from its left has it at its start;
  `caretIn`, after every event's handler, does the same for what a
  handler left resting. Return in a line where something's been
  typed, or the caret put somewhere, ends that, the caret back at the
  end and a number read as it was written; Return in one where nothing's
  been done (`Editing.rested`) adds a peer, as on any value. Escape lets
  go of a line with nothing selected, and a text is deleted by emptying
  it, or cut. The text's bounds are outlined, not
  washed (`Scene.ring`, a stroked rounded rectangle, which the scene
  didn't have); a value selected whole is washed as before. The Rust
  version's ring has a faint wash inside it too, left out here. The bounds
  are the text's own, as the Rust version's are (`highlight_outline`): the
  font's ascent to its descent (`Font.height`) and 2 pixels more each
  way, so the tails of g and y are inside; a line's text sits in the
  middle of its row by the same height (`Editor.textTop`). The ring is a
  few pixels taller than the row, drawn under the lines next to it. Before,
  the marks were sized by the row and the text sat low in it, so a ring cut
  through the tails. A place with no value is an empty frame, as the Rust
  version's is (`text_frame::empty`), where it was `_`: a rounded outline
  as tall as text and one and a half of its size wide (a span with
  `frame`, which `Line.plain` still writes as `_`). A query typed there
  is that wide at least (`Display.querying`), so pressing a frame to type
  in it moves nothing on its line. Left out: text that runs
  right to left, composing a character from several keys (an input
  method), and a line break in a text.
- **The model's edits say what changed, and nothing is compared to find it.**
  What the view reads of the model is changed only by a `Change`, which the
  model notes: a value written in a slot, or none (`Change.write`); a
  cell's definition written, or none (`Change.define`);
  the document whole; the selection, the folds, what Lean gave, the scroll,
  the window's size. A handler is still a function from model to model; its edits
  are the changes it noted, then the rest, which is all the view doesn't read
  (`Model.emitted`). So the state the app holds is the model the handler made.
  A handler says what it wants written (`Write`: a value set at a path, the
  value at a path taken away, a cell defined), and `Model.write` finds the
  place each lands at and notes the change there. A value is a blob, a
  list, a record, or a reference to a cell; stored data is a value that
  isn't a reference (`TreeValue`: the value itself with the proof), and
  a cell's definition is stored data, never a reference alone, so
  following a cell always comes to data (`definition_stored`). A cell
  that stands for another is a record that holds the reference. This
  gives a document two kinds of place (`Place`). A slot holds any value:
  the root, or steps within the root or within a cell's definition
  (`Slot`). A definition holds stored data. A path that ends in a
  `follow` leads to a definition, any other to a slot (`Document.place?`).
  The two are written differently because they aren't the same thing: a
  slot takes a reference and a definition doesn't, and with one kind of
  write for both, "a write made twice is the second" would fail where
  the second is a reference set as a definition. A path's step is a field, an
  element, or a `follow` from a cell to its definition (`Step`). A step
  within a stored value is a path's step that isn't a `follow`
  (`TreeStep`: the step itself with the proof, which isn't there when
  the program runs; a run of them, `TreePath`). A slot's steps are a `TreePath`, since a
  write lands within one value, so a slot can't be written down
  that leaves the value it starts at. A path is split
  at its last `follow` (`Document.split`, and `split_path`: the split
  loses nothing), and what's before is read against the document to
  find the cell. `place_value` says the value at the place a path
  leads to is the value the path leads to. Finding where a path lands is
  the one place a write can be refused (`Write.place?`): a path that
  leads nowhere, a write within that doesn't land, or a reference set as
  a definition. A step of several
  writes is all of them or none. `write_doc` says the document after is
  the writes made, one after another, and nothing else.
- **The view is a derivative, and each step is sensitive to what it reads**
  (`Progred/Editor.lean`). The model's edits are sorted by what they're
  asked of: the definitions written, what of the editor's state is drawn,
  and the document's parts, where a write is its part's by where it is: at
  steps beneath an entry of the root notebook it's that part written at
  the steps left, and an entry added or taken away is a part inserted or
  deleted (`Progred/Entries.lean`, `edits_ok`). Each part keeps its own, and
  is given every edit of what it's drawn under, of which it makes what it's
  sensitive to (`Deui/Under.lean`). A part's lines are edited line by
  line, joined with the other parts', the window shows the lines that
  fit, and each is a row of the scene. Every step is one of deui's,
  proved, and `view_ok` is their laws composed.
- **A part's value is a tree that mirrors it** (`Progred/Derived/Tree.lean`):
  a node for each list, record, cell, blob and literal, its kids its
  elements' and fields' nodes in the order the value holds them. A node's
  label is all its own doc is drawn from: its path, how its place asks it
  to be drawn (which its parent's kind and its own label say), and its
  value without what's inside its elements and fields. A node drawn from
  more than that has its whole value too: an evaluation, for what its
  expression gave, and a record of a kind a function may draw.
- **A form draws a node's own doc, its kids in slots**
  (`Progred/Derived/Forms.lean`). A slot is the kid's place among the
  value's own fields, so a record drawn in another order, or with only
  some fields, is another doc over the same kids. Where a value has none,
  the node draws the hole itself: a hole, a field or an element being
  added and a label being typed are the docs of the node they're in. The
  selection changes docs, and never the tree.
- **A form reads the definitions through `look`, which answers for the
  node's keys and no others** (`Tree.reading2`): the cells its own value
  names, and the cells the definitions of its kind, its function or
  itself name. So a definition written draws again the nodes with that
  key, their kids kept (`Tree.refresh`), and that holds for every form
  with no proof of its own. A key left out would show as a name not
  drawn.
- **A node sees the selection only at its own path, or a step in**
  (`seenBy`), and of what evaluations and functions gave, and of what
  errors are about, only what's for its own value (`view`). A keystroke
  is stale to the node it's typed at, and to its parent only where the
  parent draws the hole it's in (`differs`, `view_of_not_differs`). What
  an edit is, is worked out once for a walk, and most nodes are told
  they're nowhere near by a number in their label.
- **A write is an edit of the tree at the place it lands** (`rewrite`). It
  goes down the steps as the write does. A value set where one was, or put
  in, is the node's label and kids again, the others kept; a kid edited
  further in is that kid's edits, and the label again of a node drawn
  from its whole value; a kind set is the record's tree again, since its
  fields are drawn by its kind. `rewrite_ok` says the edits take the tree
  to the tree of the value after, whatever order a record's fields are in.
- **A cell drawn open has its definition's tree hung under it**
  (`Progred/Derived/Links.lean`), and a parameter its definition's, of
  which its type is drawn. So the tree is a function of the value, the
  definitions and the folds. An edit of the definitions or the folds
  walks the tree for its cells: one that opens or shuts, or whose
  definition is written, has what hangs under it made again; one that
  stays as it is is walked on into (`relinkCell`, `treed_df_ok`). The
  walk goes by the part's notes, and by the folds' paths: it passes a
  subtree whose note has none of the cells written and that no fold is
  set in, before the edit or after (`folded`, `folded_off`).
- **A part is drawn with what's its own** (`Progred/Derived/Part.lean`):
  the selection if it's in the part, the folds in it, and the values its
  evaluations' errors are about. An edit that writes no definition, isn't
  of the part and leaves that as it was is told so by the part, and goes
  no further (`part_ok`). A fold elsewhere isn't one of the part's cells',
  so the part hangs the same by its own folds as by all of them
  (`tree_inside`, `lines_inside`).
- **Which cells a part reads is kept, as a function of its tree.** Which
  definitions a node reads depends on its value: the cell it is, its
  record's labels, the kind it reads through. So a definition written
  can't be sent to the nodes that read it by anything known beforehand,
  and asking every node costs every node. A part keeps a note for each
  node beside the tree: a few bits, one for each cell the node reads or
  anything under it does (`Forms.lean`, `note`; `Deui/Tree.lean`,
  `notes`). The notes are what they'd be from nothing: the tree's edits
  edit them along the same path (`Edit.note_ok`), and a definition
  written has them taken again where it's read (`renote_ok`). A walk for
  a definition written goes only where a note has one of its bits, and
  gives what the walk of every node gives (`refreshGuided_eq`); a part
  whose top note has none is told so by one test. Two cells may share a bit:
  then a walk reaches a node it needn't have, which looks, and finds
  nothing to do.
- **The selection is followed by its path.** A node sees the selection
  only where it's at the node or a step in, and every node under a node
  is at a path that goes on from its own (`tree_nested`). So a node whose
  path the selection's doesn't start with has nothing under it that sees
  it, and a walk for the selection enters only the nodes on the way to
  where it was and to where it is, and none if it hasn't moved (`enters`,
  `differs_off`). Nothing is kept for this: the tree's shape is the
  index, known from how it's made. Which definitions a node reads isn't
  in the tree's shape, and that's what the notes are for. One walk goes
  by both: it passes a subtree that's off the selection's way and whose
  note has none of the cells written (`Deui/Tree.lean`,
  `refreshGuided_eq`), so a node that both sees the selection move and
  reads a cell just written is drawn once. Where what evaluations gave
  changed, or what errors are about, every node is still asked.
- **Nothing is logged while drawing, and nothing compared but tokens.** A
  part keeps its value, its tree and the tree's notes. The notes are
  defined from the tree, not gathered from what a drawing happened to
  ask; a part compares no node with what it saw before, and matches no
  kids by key. The one comparison left is the layout's, of tokens at the
  front and the end of a frame walked again (`Fit.mend`).
- **Layout is a derivative** (`Deui/Fit.lean`). A part's frames are laid
  out as text within the ribbon, and kept as they're laid: each frame with
  where it started, and each kid as it was laid there. A frame grown again
  is laid out where it stood; the frames above it are each walked once,
  taking their other kids as they stand, and if a frame comes out as it
  was but for the kid that changed, the kid's splice of the text is all
  there is. Where a frame now fits differently (it was on one line and
  isn't), that frame's text is replaced. A splice becomes edits of the
  lines it reaches.
- **A node drawn again keeps its kids.** Where a node's label is new
  (an element added or taken away, a field given a value), or its doc is
  (a hole opened or closed, a name it shows changed), its frame is
  reshaped: its doc is new, and each kid is one it had or a new one, as
  the edit says. The layout walks the frame again with the kids it had as
  they're kept, and splices the text between what came out the same at
  the front and at the end (`Deui/Fit.lean`, `mend`). An element added to
  a list of 300 lays out that element. A frame takes a run of edits for
  each of its kids in one walk (`Fit.Edit.each`).
- **Undo is the changes that take a step back.** Every change has one that
  takes it back, worked out from the model before it's made
  (`Model.back`): a write at a path by a write there of what was, an entry
  added by that entry taken away. A write keeps them, with the selection
  and the folds as they were, and undo makes them, keeping what takes
  those back for redo. So undo goes through the view as any edit does, and
  costs what it undoes. `back_ok` and `back_cells` say a change taken back
  gives the root, the selection, the folds and every definition as they
  were; from them, `write_undone`: a document written, and the write
  taken back, is the document as it was, with the folds, the selection at
  rest where it was, and the steps there were before. `undone_redone` and
  `redone_undone` say a step taken back and made again, or made again and
  taken back, leaves the document as it was. A run of typing is one
  step, the one its first keystroke made. A keystroke that joins it
  leaves that step as it is where the step's first change leaves
  nothing of the keystroke (`covers`), which is so where both are a
  write in the one slot, or both define the one cell. Nothing is compared
  but the two slots, or the two cells: a write made twice in a slot is the
  second write (`Document.written_written`), and a cell defined twice is
  the second definition (`Document.defined_defined`), so `covers_sameDoc`
  is proved from the slots and the cells alone. Where they differ, what takes the keystroke back
  goes before the step. `enact_joined`
  says that either way a step back after the keystroke gives the
  document a step back gave before it; so, with `write_undone` for the
  first keystroke, a run taken back is the document before the run.
  The join used to drop what took a keystroke back when it was at the
  same place as the step's first change, by the kind of change and its
  path, and that this was enough wasn't looked at or proved. A record's fields
  are in label order and a list's elements in position order by what
  they are (`Ordered`), so there's no list out of order for a write to
  be taken back wrongly in, and `back` looks at nothing after: a write
  in a slot is taken back by a write there of what was there, a
  value or none (`Document.written_back`: for every document, slot
  and write, the document written and then written back is the
  document), and a cell's definition by the definition it had, or none
  (`Document.defined_back`). `back` used to make its change and compare the root with
  what it was, putting the root back whole where they differed, and
  `covers` to compare two roots on every keystroke of a run; and a
  handler used to hand over a finished document with the path it was
  written at, which was checked by writing there again and comparing.
  All three are gone: a handler says its writes, and `back_ok`,
  `covers_sameDoc` and `write_doc` are proved from what the changes
  are. A step is made by `enact`, which is what `write` does with the
  writes it placed; the laws are about it, so a change to the document
  made any other way isn't in them. One was:
  a new field's label was a cell made outright, and no step back took it
  away. `progred_play`'s `fuzz` found it, by taking every step back
  after each run and comparing the document with the one it began from.
  Now it wouldn't compile: `change`, which a handler makes a change
  outright with, takes only the changes that aren't to the document
  (`Change.ofDocument`), and what makes any change is private to
  `Model.lean`.
- **A selection that rests is a wash, not a layout.** Only a selection
  being typed in, or one with a hole or a label drawn for it, is part of
  what a part is drawn with. One that rests on a value is washed under the
  text of the lines that show, a layer of its own, with the mark on the
  other places the selected cell is: an arrow key that lands on a record,
  a list or a cell lays nothing out, and draws the wash of the window's
  lines again.
- **The caret is drawn over the text, and isn't in it.** A line with the
  caret in it is the document's own text, laid out as it is with nothing
  selected: where the caret is, and what's selected of the text, is
  nothing the layout reads, so neither is in a span. The selection's
  layer draws them, over the span that shows the text
  (`Line.textSpan`), with the outline of the text's bounds. An arrow key
  that lands on a text, a caret moved, and the pointer dragged through a
  text lay nothing out: 75 µs, a record or a text alike. When the caret
  was kept in the span (`Span.typing` held its place), landing on a text
  laid its part out again, as a keystroke does, and cost 0.27 ms; the
  derivative was right, and was given something to depend on that the
  layout didn't. What's typed is drawn in the document's place only
  where it isn't the document's: a query, a label, and a number that
  doesn't read as one yet. A selection is made
  with its caret in one change (`withCaret`), not made and then given
  one, which drew the selection's layer twice. And a key in a line asks
  ICU where the caret could go only if it's a key that goes there: asked
  on every key, that was 20 to 40 µs of each, and the 1.4 ms ICU takes
  to load on the first.
- **A line's text is kept once, in the document.** What's being typed
  (`Editing`) is one of three things: a query, with its text; the caret
  in a line the document has, which is two places in the text and no
  text; or a draft, a line typed that the document doesn't have as
  typed (a number that doesn't read as one yet), with its text. The
  text the caret is in is read from the document when it's wanted
  (`typedIn`), so there's no copy of it to be out of step. It was a
  copy before, with a flag for whether the document had it as typed,
  and the fuzz checked that the flag was right; a line said to be
  written whose text wasn't the document's could be made, and now
  can't be written down. `retype`, which every change to typed text
  goes through, writes a line and keeps a draft only if the document
  then reads otherwise, and `retype_typed` says that either way the
  text the caret is then in is the text typed, with the caret where it
  was put: nothing typed is lost, and nothing's shown that wasn't
  typed. That law fails to compile if a number that doesn't parse is
  kept as a written line, which is the mistake the fuzz was there to
  catch. A caret past the end of a text that's changed under it is
  read as at its end (`typedIn_line_ok`).
- **What the view reads can't be set, only changed.** The state the app
  holds is the handler's edits applied, and a model's edits are the
  changes it noted, then the rest of it. So a handler that set the
  selection directly (`{ m with selection := … }`) made a change no edit
  said, and it was dropped without a word: only a rule said not to. Now
  what the view reads is a structure of its own (`Read`: the document,
  the library, the selection, the folds, what Lean gave, the window's
  size and the scroll), and a model holds, with what it read when it was
  taken up (`base`) and the changes noted since (`log`), the proof that
  what it reads now is those changes made to that (`noted`). Setting one
  of those fields leaves a proof about the old value where one about the
  new is wanted, and doesn't compile; `change` and a step make the
  change and note it together. One place did set one, the measuring
  tool, for a layout at a scroll, and stopped compiling. From the proof,
  `emitted_all`: a model's edits, made to the state it was taken up
  from, give the model, whole. The library has no change, so a model's
  is the one it started with. As with a span's width (`Span.measured`),
  the proof is a field no code reads, and it's gone when the program
  runs.
- **What the pointer is on isn't kept.** The model has where the pointer
  is, two numbers, and nothing about what's there. The marks are a layer
  of their own under the washes (`hoverLayer`), worked out from the
  pointer and the lines the window shows (`hoverMarks`: the line by its
  top, the span by where it reaches), and drawn again when they'd be
  different rectangles: the pointer onto something else, or the lines
  scrolled or edited under a pointer that hasn't moved. So there's no
  hovered thing to be out of step with the pointer, and no handler that
  has to remember to clear it. It's under `view_ok` with the rest. A
  move onto something else costs 20 µs, and one within the same thing
  10 µs, which is an edit of the model passing through every stage and
  changing nothing. Hover was first put in the selection's layer, with
  its key: then a wheel tick under the pointer drew every line's wash
  again, 111 µs for 45, since what's hovered changes with each tick. As
  a few rectangles of its own it's 60.
- **A part takes nothing from the parts beside it.** An entry being added is
  anchored to the entry it's before, or to the entries' end, and that part
  draws it. The place to add an entry is before each entry and at the end, and
  its position is worked out when it's chosen, from the document. Entries have
  no numbers: a number is the one thing every later entry would take from an
  entry added before it.
- **Handlers read what the view keeps.** Navigation and clicks use the lines
  the view kept for the model (`laidOf_view`), whose spans carry the
  occurrences they show: an arrow key reads on from where the selection
  starts until it finds the next. Where an edit needs the layout of a model
  it's passing through, the same derivative gives it, of the model its
  edits so far make (`relaid_view`). Scrolling to the selection follows an
  event's edits as `settle`, since it needs the layout of the new model.
- **The selection is always somewhere that's drawn.** A place is opened
  only where it's drawn: a list's element and a kind's field have a hole;
  whether a record draws a label being typed, or a cell its definition,
  is its form's to say, so there the layout of the model with the place
  open is asked, and the key does nothing if it isn't (`placed`). Leaving
  a place with Escape is leaving it with Backspace: on to the element
  after or before, or to what held it (`leave`). A definition deleted
  leaves the selection on its cell, which is drawn shut. A step taken
  back or made again keeps a place open that was (`Selection.rested`),
  and rests on the nearest thing drawn where the value it was at is gone
  (`restStepped`). A record given its kind is drawn as that kind, which
  may not draw the kind as a field: the selection settles in the record
  (`put`). That's what the handlers do, and nothing proves it of
  them. What's proved is the net under them: after an event's edits, or
  edits from outside, `settle` looks for the selection in the layout the
  view keeps, and where it isn't drawn lands it on the nearest thing
  above that is, in the layout of the state that makes, or selects
  nothing. `applied_grounded` and `play_grounded` say that whatever the
  edits were, the selection afterwards is somewhere the model's layout
  draws it (`Model.grounded`). They rest on `view_ok`, which is what says
  the layout kept is the model's, and on a law of deui's
  (`applied_keeps`): what settling makes true of every state is true
  after every edit. The handlers' code isn't read by the proof: the one
  that walks up to what's drawn is taken as any function at all, and its
  answer is checked. `progred_play`'s `fuzz` plays keys at random and
  says where a handler left the selection for settling to land. It
  found the one about a record's kind.
- **Outside the pure update:** fresh cell ids, evaluations, the clipboard and
  saving are done by the window's loop after each batch of events and come
  back as edits (`Progred/Outside.lean`); an evaluation is remembered by the
  Lean it became, so an edit elsewhere doesn't run it again.
- **A document saved and loaded is the document, and that's proved.**
  `GidText.load_write`: the text written for a document is read without
  error, as that document: `load others (write d lib) = .ok d`. The
  table of cells is a standard one in which two that hold the same
  definitions are the same table (`Std.ExtTreeMap`), which is what lets
  the law be an equality and not a list of what's the same.
  Writing goes down three steps, document to tree to tokens to
  characters, and reading comes back up them; each step has a law that
  the way up undoes the way down (`File.document_of`, `File.read_pieces`,
  `lex_spell`), and the law is the three end to end. The reader is plain
  functions: none is `partial` or takes fuel, each ends because what
  it's given gets smaller (the characters left, the tokens left, the
  tree), and only the new ids for unbound names are made outside
  (`parse` is `load` with those).
  - It's for every document there is; nothing is asked of one. A
    file's record is its fields in no order: they may be written in
    any, and are read into label order. A record in memory can only be
    in that order, so there's none that would come back rearranged.
    That's the record's type (`Ordered`, `Progred/Gid.lean`): a field is
    its label, its value, the fields after it, and a proof that its
    label is one allowed there, which for a field after another means
    later in the order of cells. `Ordered.ascending` says it of every
    record: each label is before every one after it, so none is there
    twice. A list is the same type with positions for labels. A
    record's fields may be written in any order, labels having none
    that means anything; a list's elements may not: a file says a
    list's order twice, by the order written and by the positions,
    and one whose positions don't increase is refused, as the Rust
    reader refuses it, not sorted (`Syn.itemsValue_order`: a list read
    has its elements in the order written). The proof is checked when the program is built and isn't
    there when it runs: a field is three words, the label, the value
    and the rest. It's our own type and not a standard one because the
    proof has to be about labels alone: Lean doesn't accept a type
    whose definition holds a proof about a container of that same
    type, which is what a standard sorted map of values in a value
    would be.
  - A cell defined as a reference to another cell is refused, with the
    cell named: a definition is a record, a list or a blob. The Rust
    version reads one, and its editor can make one. Two of its example
    files have them (`navigation.gid`, two; `sample.gid`, one) and
    aren't read here; of 710 definitions in the example files of both
    repositories, those three are the only ones. In the editor, no
    reference is offered at a cell's definition, and a kind picked
    there makes the record that cell's definition, not a new cell's.
  - The older way of writing a literal, `{f64: 0x…}`, isn't read as a
    literal: it's the record it says, of one field. The Rust version's
    reader still turns it into one. No file kept in either repository
    is written that way.
  - Two things are checked when writing where a proof would have been
    long. A record is written as a quoted text only if it is exactly
    the record that text is read as (`quoted?`), so nothing is proved
    about UTF-8. And the names chosen for cells (`bindersFor`, whose
    rule nothing is proved about) are used only if each is a name the
    reader takes for one and no two are the same (`usable`); if not,
    cells are written by their ids. Neither check has failed: what's
    written is, character for character, what was written before the
    proof, on the examples, the Rust version's files and 1,500 runs of
    the fuzz.
  - Read differently from before: binders bind their names through the
    whole file, the first binding of a name winning, where they bound
    from where they were written, the last winning. A mistake is said
    with the tokens it's at, or for a character or a text with none,
    where it was said with a character's number.
  - It costs memory: a file is read and written through lists of
    characters, at a hundred to two hundred times its size at the most
    (180 MB for a text of a million characters). A list of 200,000 elements is
    read and written in a second and a half; the reader before took six
    seconds for 20,000, being quadratic in a list's length.
- **The clipboard holds GID text.** A copy is a document of its own: the
  selected value as the root, with the definitions it reaches. A paste puts
  the root at the selection and adds the definitions the document doesn't
  have, so a reference stays a reference to the same cell. Text that isn't a
  document pastes as a number or a text; into a line being typed, as typing.
- **A cell opens one level deep.** A cell with a definition draws open as the
  root, a list's element, an evaluation's expression or a field of a record
  with no kind, and not inside another cell's definition; elsewhere, as a
  call's function or argument or a kind, it's its name. Space folds either
  way. The Rust version follows cells until a cycle.

## What the view costs

The view was first made by growing a part's frames and asking afterwards
what each one saw: a part kept the cells it had asked for, and a
definition written grew again every part that had asked for it. It's now
made the other way (the decisions above): the drawing is written so that
each edit has somewhere to go. `Progred/Display.lean` still has the forms
it was grown from, and `progred_derived` draws the example files both
ways: every part the same, with nothing selected, with each of 1,848
selections, and with what evaluations might have given. Two things are
drawn otherwise on purpose: a record's name is bare wherever it's drawn,
a layout's part too, which was in quotes; and the `: _` after a label
being typed is the record's own, where it was no occurrence.

`progred_measure`, on 300 entries: grown, as the view was first made, and
drawn by derivative, as it is:

| | a notebook: grown | by derivative | one list at the root: grown | by derivative |
|---|---|---|---|---|
| from nothing | 20 ms | 21 ms | 21 ms | 22 ms |
| the wheel | 23 µs | 21 µs | 30 µs | 27 µs |
| an arrow key | 51 µs | 52 µs | 48 µs | 47 µs |
| a keystroke, typing | 0.34 ms | 0.24 ms | 0.5 to 0.67 ms | 0.45 ms |
| a new entry, typed | 0.24 ms | 0.13 ms | 2.6 ms | 0.3 ms |
| a function added | 0.52 ms | 0.4 ms | 20 ms | 0.6 to 1.4 ms |
| typing in its definition | 0.24 ms | 0.08 ms | 0.5 ms | 0.27 ms |
| undo, and redo | 0.46 ms | 0.4 to 0.5 ms | 32 to 49 ms | 0.6 to 0.9 ms |
| a definition a tenth of the entries reach, written | 3.4 ms | 4.7 ms | 32 to 50 ms | 9 ms |
| every definition written at once | 61 ms | 46 ms | | 94 to 114 ms |
| a place for an element, the element, and gone | 0.2 to 0.6 ms | 0.1 to 0.3 ms | | 0.3 to 0.85 ms |
| a cell shut, or opened | | 0.13 ms | | 0.23 ms |

What that says, and what's owed:

- One long part no longer pays its whole length for a definition written
  or a function added, an undo of either, or a fold: a tenth to a
  twentieth of what it did.
- A definition written is followed by each part's notes of which cells
  its nodes read. Before the notes it cost every part two walks of its
  nodes, 4 µs a part: a function added 1.2 ms, the undo of it 2.1 ms.
  With a part an entry, a part that reads none of what's written now
  says so in one test, and a fold changed is told only to the part it's
  in: 0.4 ms each. A new cell shares a bit with a label every entry reads
  about one time in six (an entry here reads ten cells, of 62 bits);
  then each part is walked as far as the nodes with that bit, which look
  and find nothing, and that undo costs 1.4 to 3 ms. More bits a note
  would make that rarer.
- A part that reads a definition written, or has a fold changed in it,
  had its whole tree walked for its cells to hang again. That walk goes
  by the notes now, as the drawing does, and to the folds by their
  paths: a cell shut or opened in one long part, 0.6 ms to 0.23; an undo
  there, 1.0 to 1.7 ms to 0.6 to 0.9.
- A definition a tenth of the entries show gives 66 edits of lines where
  it gave 2 of the whole window. The lines after the layout are a list,
  and each edit of it walks to its place; many small edits at once cost
  more there than a few large ones did.
- A keystroke in one long part no longer asks every node whether it
  sees the selection: 6,000 nodes at 0.4 ms, most of it reaching them in
  memory, was most of the 1.2 to 1.6 ms it took. The walk goes by the
  selection's path. What's left of a keystroke there, 0.3 to 0.45 ms, is
  the lines: one list of 3,000, walked to the line that's edited, by
  the view and by the handlers that read it.
- A function added in one long part, or the undo of one, depends on the
  new cell's bit as a notebook's does: where it's a bit a label every
  record reads has, the walks reach every record, 1.4 ms for 0.6, and an
  undo 1.3 to 2.3.
- 300 nodes renamed in one part cost what growing the part again did. A
  frame takes a run of edits for each of its kids in one walk, so the
  layout is no longer what that costs; the lines are, 300 splices each
  made in a list of 3,300 lines by walking to its place.

`progred_measure` gives its model fresh cell ids, as the editor is given
them from outside. Without them every new cell had the one id, and what a
new cell's bits cost was the same on every run.

## Where it stands against the Rust version

Here, and tried (`progred_play` plays keys through the editor with no window,
and with `fuzz`, keys picked at random, checking after each that what the
view keeps is the model's view, and after each run that the document is
one a file can hold and is read back the same when written, and that
every step taken back gives the document it began from; the window was
driven under Xvfb):

- The data, and the text format: the Rust version's example files read,
  and read back the same after being written, which `load_write` proves
  of any document a file can hold; but for the two that define a cell
  as a reference to another, which are refused.
- The projection: raw cells, lists, records and blobs; text and numbers; the
  generic `kind name {fields}` with the kind's fields as places; notebook,
  section, evaluation, lambda, call (a function with a symbol goes between its
  two arguments), value wrapper. Inline where it fits, else stacked.
- Selection as a place; arrows over what's drawn; Tab over holes, list
  insertion points and records' ends; holes answered by offers as you type
  (numbers, text, list, record, cell, a new record of a kind, a cell by name,
  a call to a function, a new named cell; for a label, the kind's fields, the
  document's labels, a new label); Return, Shift+Return and Ctrl+Return;
  Backspace to a hole and then away; text, numbers and names typed in place and
  written through, a run of typing one undo step; undo and redo of the
  document, the selection and folds; Space folds a cell; clicks select, and
  take an offer; the wheel scrolls; the window resizes.
  Return on a call's argument or an evaluation's expression adds a peer of
  the entry they're in, not a field on the call. Up and Down go to what's
  nearest the column.
- Copy, cut and paste (Ctrl+C, Ctrl+X, Ctrl+V), through the system
  clipboard.
- The menu bar, drawn in the window as the Rust version draws its own:
  File (New, Open, Save, Save As, Quit) and Edit (Undo, Redo, Cut, Copy,
  Paste), each entry
  with its key, dimmed when it can't be done. A heading opens its menu
  and the pointer over another opens that one instead; F10 opens the
  first, the arrows move, Return or Space takes an entry, Escape or Tab
  leaves. The commands, their names and keys are one list
  (`Progred/Menu.lean`) that the keys and the bar both read. The bar is
  a layer of the view, drawn from the window's width, what's open and
  what can be done, and drawn again only when one of those changes; it's
  under `view_ok` with the rest.
- Files: New, Open, Save and Save As, with the file's path held in the
  model. A file is asked for in the platform's dialog, through SDL3,
  as the Rust version asks through its own library: on Linux that's the
  desktop's portal, or zenity. The dialog doesn't stop the app: the
  window waits, taking nothing but Escape, and the answer comes back as
  an edit from outside. Where the platform has no dialog the window
  asks instead, with a card that the path is typed into (a line of text
  with a line's keys, and Ctrl+V pastes into it). A path that can't be read, made sense
  of or written leaves the document as it is and the card says why.
  New, Open and Quit ask first when there are changes that aren't
  saved, in the platform's message box, or on a card where that can't
  be shown; Save with no file asks where to. The file's name is in the
  window's title and at the bar's right, marked while there are such
  changes. The dialog was tried here with a stand-in for zenity, there
  being no desktop: a file opened, one saved to, a dialog left. The
  message box was tried as X11 draws it. Neither has been seen on a
  desktop, or on macOS.
  A document opened isn't a step: it has nothing selected and no steps
  to take back (`opened_doc`). Reading and writing are outside
  (`Outside.edits`), through files that `progred_play` keeps in memory,
  so the fuzz opens and saves too, and after a run takes back every
  step since the last document opened.
- With a cell selected, or its name, the other places it is are marked:
  where it's a value, and where it's a field's label.
- Hover: what a press would select is washed and ringed under the
  pointer, fainter than the selection, a label apart from what it
  labels; and where that's a cell, the other places the cell is, fainter
  still. Nothing while a menu or a prompt is up, or on what's selected.
- A press with the command key (Ctrl or Cmd) picks the value pressed
  into the place that's open for one: a hole being filled takes any
  value, a label's cell too; a new field's label takes a cell, opening
  the field for its value, or selecting it if the record has it. With no
  place open it's a press.
- The language: literals, lists, lambdas, calls, named values, references, the
  supplied functions, evaluated by Lean, with the value and its type shown, or
  Lean's error, in the document's names, and the value it's about on red.
  Types on parameters and results, and a function that calls itself
  (`fact {n: 10} → 3628800 : Nat`).
- Projections defined in the document: a def's `projection` as a layout, and
  as a function of the record (`examples/projections.gid`), their parts edited
  in place.
- The view by derivative, down to a node's own doc. `progred_measure`, on a
  notebook of 3,300 lines in 300 entries, a tenth of which reach each of
  ten definitions: the wheel about 40 µs, 60 with the pointer over the
  document, an arrow key 75 µs, the pointer moved onto something else
  20 µs and within what it's on 10 µs, a keystroke
  0.1 to 0.3 ms, a function added 0.5 ms, a definition written 6 ms,
  against 30 ms to lay it out from nothing. On the same entries as one
  part, a list of 300 records at the root (`progred_measure 300 one`): an
  arrow key 75 µs, a keystroke 0.35 to 0.55 ms, a function added 0.8 ms, a
  definition written 9 ms. With a width shaped each time it's asked for,
  not kept with its span, each is about twice that. What the
  view costs, above, has the rest. `progred_measure 300 structure` times
  changes of structure one at a time.

Not here yet:

- Panes, and the Raw, Plain and All presets; number scrubbing; names made
  of parts.
- Of hover: what the pointer is on, where that takes several lines, is
  washed on each and not ringed round its bounds; the other places it is
  are marked for a cell only, the Rust version's also for the same place
  in a cell drawn twice, which one view doesn't do. An offers card that
  comes up under a pointer left still doesn't hide what's hovered
  beneath it until the pointer moves.
- Offers defined in the document (a field's `offers`); libraries as documents;
  the Rust layout's other nodes (`center`, `rule`, `pad`, `border`, `drawing`,
  `at`, `jump`, handlers); a place to see a projection's error, which goes to
  the terminal; a projection's fields it doesn't draw, which aren't shown.
- Definitions that refer to each other in a circle; `match`, `let`, structures:
  Skinny is expressions, lambdas, calls and types.
- Delimiters that span their block. Of text: scripts that run right to
  left, fonts beyond the two built in (the system's, for a character
  neither has), places finer than a pixel, input methods, and a text of
  more than one line.
- More than one window, so New Window and Close; Open here replaces the
  document in the one window, as the Rust version does on the web.
- The rest of the menus: Examples; View, Projections and Libraries, which
  are for what isn't here; Help. A tap of Alt to open the bar; the
  native menu on macOS.
- CAM, Fidget, the web and macOS targets.
- What the view still does in proportion to more than the change:
  - Its lists are linked lists, so an edit at a position costs the
    position: patching a list of lines, counting the rows above the window,
    finding a kid among a frame's kids. A frame on the way to a change is
    walked again to lay its kids out, the others taken as they stand, so
    it costs its width. In one large part of 3,000 lines that's what a
    keystroke's 0.3 to 0.45 ms is. A sequence held as a tree would make
    these the logarithm.
  - A fold changed sends the walk that hangs cells again to every place
    in the part a fold is set, before or after: the folds arrive whole,
    not as the one that changed.
  - What Lean gave, or what its errors are about, changed: every part
    asks every node whether it's stale, and a node that isn't drawn from
    its whole value says no at once. Which node shows a result depends
    on its value, as which definitions it reads does, and no note is
    kept of it.
  - A note is 62 bits, so two cells may share one: a walk for one of them
    written reaches the nodes that read the other, which look and find
    nothing. A new cell shares a bit with a label every entry reads about
    one time in six.
  - A write within an evaluation, or within a record drawn by a
    projection, draws that frame again with the kids it had, since those
    read their whole value.
  - A frame that follows another on its line, when that one's width
    changes, is laid out again where it now starts, though only an
    alternative that no longer fits could change it.
  - An arrow key reads the lines of its part from the top to where the
    selection starts, each time; the frames know where that is. Settling
    reads them so too, after any edits, to see the selection is drawn:
    8 µs of a wheel tick's 80 with the last of 3,000 lines selected. A
    wheel tick changes nothing the layout reads, and settling isn't told
    what the edits were.
- Laying a document out from nothing takes 20 ms where it took 16, and the
  wheel 25 µs where it took 12: frames, and a layer more.
- Where a comparison remains. A change of the selection, the folds or what
  Lean gave is asked of each part by whether what the part takes of it
  differs (`sameFor`): small values compared once each, and what Lean
  gave as one object before it's looked into. None is a search for what
  changed. Within a part no node is compared with what it was: a node
  says, from its label and the edit, whether it could be stale. A frame
  drawn again is told which kids it keeps; its tokens are compared with
  what was kept from the front and from the end, to splice only what's
  between (`Fit.mend`). A document written isn't compared with what it
  was: a write says where it is. A write in a root that isn't a
  notebook has the root it leaves looked at, for whether it has become
  one (`Entries.edits`), which is a question of the new root alone. A
  whole document, or a root written whole, has its parts cleared and
  filled again, with nothing matched against what was there.
- Entry numbers, which the Rust version shows in a margin.
- `emitted_all` says a model's edits give the model, for one that
  still has the base it was taken up with. Nothing says a handler gives
  such a one back: `taken`, `Change.apply` and `Edit.apply` start a
  model anew, and a handler that used one midway, or gave back another
  model altogether, would lose what was noted before. None does, and
  setting a field can't do it.
- Laws about Progred beyond its view: `view_ok` says the scene on screen is
  the view of the model, and `play_grounded` that the selection is
  somewhere drawn. That second one is a guard proved to be in the right
  place: it says where the selection can't be, not that a key leaves it
  where it should. `write_undone` says a step taken back gives the
  document back, and a change to the document that isn't a step doesn't
  compile; `write_doc` says the document after a step is the
  writes asked for and nothing else; nothing says a handler asks for
  the write where the selection was. A change kept for a step back
  holds a slot or a cell, and a value, as plain data, so nothing in its type
  ties it to the document it was made for: the laws are about a change
  made to that document, which is the only one `undone` and `redone`
  make it to. `retype_typed` says that typing in a line leaves
  the caret in the text typed, the document's or a draft's; that the
  span the caret is drawn over is that text's is found by looking for
  it (`Line.textSpan` matches a value's spans against the text), and no
  law says it's found. What
  runs outside the pure update (Lean, the files, the clipboard) isn't in
  any law, and Lean's results are remembered there by the code they came
  from.
