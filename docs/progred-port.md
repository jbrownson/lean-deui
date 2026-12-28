# Progred in Lean: the port's notes

Progred is a projectional editor ([jbrownson/progred](https://github.com/jbrownson/progred),
in Rust). `Progred/` here is its core, in Lean, on deui, with Skinny, a subset
of Lean, in place of its language Grap. This file records what the Rust version does
(surveyed from its docs and code, November 2026) and what this port decides.
The Rust paths are under `progred/` in that repository.

For the later source comparison, see the [Rust review](rust-review/README.md).
It separates behaviors to take, decisions to discuss, existing counterparts
and code outside this port. Its [acceptance cases](rust-review/cases.md)
include reproduced differences and proposed regression tests.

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
- **Proportional text, measured as it's drawn.** Layout is in pixels: a
  form chooses its inline or its stacked alternative against the room it's
  given and a ribbon, as the Rust layout's alternatives do, by widths
  HarfBuzz gives for the fonts built into the program (`Deui/Font.lean`),
  the Rust version's two: Noto Sans for the document and the interface,
  and Noto Sans Mono for a blob's bytes, which read better in columns. A
  width is a function of its text, so the layout stays a function of the
  model and its laws don't change. A text is shaped when its box is made,
  and the box holds its size; a value keeps what it chose, so a text is
  shaped again only when the form it's in is made again
  (`docs/boxes.md`). Nothing else remembers a width: the same text in two
  places is shaped twice. A text's width is rounded to a pixel, and a text
  is shaped by itself, so there's no kerning across two of them.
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
  line's place. Selected text stays text even when it spells a record.
  Both editors tag copied structures with a private clipboard format. The play harness presses and moves
  the pointer too (`@x,y`, `@2h:x,y`, `~x,y`, `^`), and resizes the
  window (`%w,h`) or changes its density (`%n`), and the fuzz mixes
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
  it, or cut. The text's bounds are outlined, not washed; a value
  selected whole is washed and outlined (`outlines`, `selectedOutline`).
  The outline is 2 pixels out from the text's room, which is the font's
  ascent to its descent, so the tails of g and y are inside. A place with
  no value is an empty frame, as the Rust version's is
  (`text_frame::empty`), where it was `_`: a rounded outline as tall as
  text and one and a half of its size wide (`Form.frame`; the tools that
  print the page as text write it `_`). A query typed there is that wide
  at least, so pressing a frame to type in it moves nothing on its line.
  Left out: text that runs
  right to left, composing a character from several keys (an input
  method), and a line break in a text.
- **The model's edits say what changed, and nothing is compared to find it.**
  What the view reads of the model is changed only by a `Change`, which the
  model notes: a write at a location, which is the root or a cell's
  definition and steps within it, with a value or none (`Change.write`);
  the document whole; the selection, the folds, what Lean gave. A handler
  is still a function from model to model; its edits are the changes it
  noted, then the rest, which is all the layout doesn't read
  (`Model.emitted`). So the state the window holds is the model the handler
  made.
  A handler says what it wants written (`Write`: a value set at a path, the
  value at a path taken away, a cell defined), and `Model.write` finds the
  location each lands at and notes a write there. A path's step is a field, an
  element, or a `follow` from a cell to its definition (`Step`). A step
  within a stored value is a path's step that isn't a `follow`
  (`TreeStep`: the step itself with the proof, which isn't there when
  the program runs; a run of them, `TreePath`). A location's steps are a `TreePath`, since a
  write lands within one value, so a location can't be written down
  that leaves the value it starts at. A path is split
  at its last `follow` (`Document.split`, and `split_path`: the split
  loses nothing), and what's before is read against the document to
  find the cell. `location_value` says the value at the place a path
  leads to is the value the path leads to. Finding where a path lands is
  the one place a write can be refused (`Write.place?`); a step of several
  writes is all of them or none. `write_doc` says the document after is
  the writes made, one after another, and nothing else.
- **The page is a derivative, and each step is sensitive to what it reads**
  (`Progred/Editor.lean`, `Progred/Laid.lean`). The model's edits are
  sorted by what they're asked of: the definitions written, what of the
  editor's state is drawn, and the document's parts, where a write is its
  part's by where it is: at steps beneath an entry of the root notebook
  it's that part written at the steps left, and an entry added or taken
  away is a part inserted or deleted (`Progred/Entries.lean`, `edits_ok`).
  Each part keeps its own, and is given every edit of what it's drawn
  under, of which it makes what it's sensitive to (`Deui/Under.lean`). A
  part's piece of the page is its tree, its forms, and its boxes chosen
  and placed, each kept and each moved by the edits of the one before
  (`paged`). Every step is one of deui's, proved, and `paged_ok` is their
  laws composed: the page kept is the page laid out from nothing.
- **A part's value is a tree that mirrors it** (`Progred/Derived/Tree.lean`):
  a node for each list, record, cell, blob and literal, its kids its
  elements' and fields' nodes in the order the value holds them. A node's
  label is all its own form is made from: its path, how its place asks it
  to be drawn (which its parent's kind and its own label say), and its
  value without what's inside its elements and fields. A node drawn from
  more than that has its whole value too: an evaluation, for what its
  expression gave, and a record of a kind a function may draw.
- **A node's own form has its kids in slots**
  (`Progred/Derived/Own.lean`, `Boxed.shape`). A slot is the kid's place
  among the value's own fields, so a record drawn in another order, or
  with only some fields, is another form over the same kids. Where a
  value has none, the node draws the hole itself: a hole, a field or an
  element being added and a label being typed are in the form of the node
  they're in. The selection changes forms, and never the tree.
- **A form reads the definitions through `look`, which answers for the
  node's keys and no others** (`Tree.reading2`): the cells its own value
  names, and the cells the definitions of its kind, its function or
  itself name. So a definition written draws again the nodes with that
  key, their kids kept (`Tree.refresh`), and that holds for every form
  independently of the form. For the actual forms, `Boxed.own_shape`
  proves that these keys are sufficient. `Spec.projected_page` compares
  the retained page with a fresh drawing whose forms may consult every
  definition. Omitting the name of a notebook's missing entries field
  broke this proof.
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
  no further (`partOf_ok`, `narrow_same`). A fold elsewhere isn't one of
  the part's cells', so the part hangs the same by its own folds as by all
  of them (`tree_inside`).
- **Which cells a part reads is kept, as a function of its tree.** Which
  definitions a node reads depends on its value: the cell it is, its
  record's labels, the kind it reads through. So a definition written
  can't be sent to the nodes that read it by anything known beforehand,
  and asking every node costs every node. A part keeps a note for each
  node beside the tree: a few bits, one for each cell the node reads or
  anything under it does (`Own.lean`, `note`; `Deui/Tree.lean`,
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
- **Nothing is logged while drawing.** A part keeps its value, its tree
  and the tree's notes. The notes are defined from the tree, not gathered
  from what a drawing happened to ask, and no kids are matched by key.
  The one comparison is of a node's form, taken again, with the one kept
  (`Form.same`): the laws say which nodes an edit can touch, not which
  come out different, and one that's the same is laid out no further.
- **Layout is boxes, kept value by value** (`docs/boxes.md`). A value's
  own boxes have a slot where each kid goes; a value keeps the last room
  it was asked to fit and what it chose, and where it was placed. An edit
  makes again the forms on the way to what changed, and chooses and
  places again the values those are in, the others taken as they stand
  (`Deui/Nested.lean`, `fitted_ok`; for the editor, `fit_of` and
  `piece_of`). An element added to a list lays out that element and the
  lists it's in. Before this the layout was text in lines, spliced
  (`Deui/Fit.lean`), which is deleted.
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
  write at the one location. Nothing is compared but the two locations:
  a write made twice at a location is the second write
  (`Document.written_written`), so `covers_sameDoc` is proved from the
  locations alone. Where they differ, what takes the keystroke back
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
  at a location is taken back by a write there of what was there, a
  value or none (`Document.written_back`: for every document, location
  and write, the document written and then written back is the
  document). `back` used to make its change and compare the root with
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
- **A resting selection is outlined under the page**, round the room of
  its mark (`outlines`), with a fainter wash on the selected cell's other
  occurrences. Moving the selection into or out of a folded container
  changes which folds the layout sees (`Display.visibleFolds`). Only
  queries, drafts, holes and labels need the selection in the form itself.
- **The caret is drawn under the text, and isn't in it.** A line with
  the caret in it is the document's own text, laid out as it is with
  nothing selected: where the caret is, and what's selected of the text,
  is nothing the layout reads, so neither is in a form. They're shapes
  drawn over the room of the text's mark (`caretShapes`, `Page.textIn`),
  with the outline of the text's bounds. An arrow key that lands on a
  text already in view, a caret moved, and the pointer dragged through a
  text leave its layout alone. A query, a label or a number that doesn't
  read as one yet can appear in place of the document's value. A selection
  is made with its caret in one change (`withCaret`),
  not made and then given one. And a key in a line asks ICU where the
  caret could go only if it's a key that goes there: asked on every key,
  that was 20 to 40 µs of each, and the 1.4 ms ICU takes to load on the
  first.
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
- **What the view reads can't be set, only changed.** The state the
  window holds is the handler's edits applied, and a model's edits are the
  changes it noted, then the rest of it. So a handler that set the
  selection directly (`{ m with selection := … }`) made a change no edit
  said, and it was dropped without a word: only a rule said not to. Now
  what the view reads is a structure of its own (`Read`: the document,
  the library, the selection, the folds, what Lean gave), and a model
  holds, with what it read when it was
  taken up (`base`) and the changes noted since (`log`), the proof that
  what it reads now is those changes made to that (`noted`). Setting one
  of those fields leaves a proof about the old value where one about the
  new is wanted, and doesn't compile; `change` and a step make the
  change and note it together. One place did set one, a measuring tool,
  and stopped compiling. From the proof, `emitted_all`: a model's edits,
  made to the state it was taken up from, give the model, whole. The
  window's model is one taken up, by its type (`Window.takenUp`), so a
  handler given it makes its model from that. The library has no change,
  so a model's is the one it started with. The proof is a field no code
  reads, and it's gone when the program runs.
- **What the pointer is on isn't kept.** The window has where the
  pointer is, two numbers, and nothing about what's there. What it's on
  is worked out when the window is drawn (`Window.hovered`,
  `pointerTarget`). A form gives the pointer a target on the parts
  a reader can point to. The enclosing occurrence gives the outline.
  So there's no hovered thing to be out of step with the pointer,
  and no handler that has to remember to clear it. A move of the pointer
  lays nothing out.
- **A part takes nothing from the parts beside it.** An entry being added is
  anchored to the entry it's before, or to the entries' end, and that part
  draws it. The place to add an entry is before each entry and at the end, and
  its position is worked out when it's chosen, from the document. Entries have
  no numbers: a number is the one thing every later entry would take from an
  entry added before it.
- **Handlers read what the window keeps.** Navigation and presses read
  the page the window kept for its model, whose marks are the occurrences
  drawn: the arrow keys and Tab go through the stops folded from the
  boxes chosen, and a press finds what's placed under it
  (`Progred/Moves.lean`). They ask through three questions (`Reading`),
  and know nothing else of the layout. Where a handler needs the layout
  of a model it's passing through, the same derivative gives it, of the
  model its edits so far make (`Window.pageFor`, `pageFor_eq`). Scrolling
  to the selection follows an event's edits (`Window.settled`), since it
  needs the layout of the new model.
- **The selection is always somewhere that's drawn.** A place is opened
  only where it's drawn: a list's element, a kind's field and the
  definition of a cell that has none have a hole;
  whether a record draws a label being typed, or a cell its definition,
  is its form's to say, so there the layout of the model with the place
  open is asked, and the key does nothing if it isn't (`placed`). Leaving
  a list insertion with Escape returns to the side it was opened from.
  Backspace prefers the preceding element and Delete the following one,
  falling back at either end (`leave`). A definition deleted
  leaves the selection in its cell's hole, as a value deleted leaves it
  in the value's when drawn. Undo and Redo restore a pending place
  (`Selection.rested`). Where the value is still missing, the selection
  stays at that exact place if visible and clears otherwise
  (`Spec.history_hole`). A record given its kind is drawn as that kind, which
  may not draw the kind as a field: the selection settles in the record
  (`put`). That's what the handlers do, and nothing proves it of
  them. What's proved is the net under them: after an event's edits,
  edits from outside, or a new size, `Window.settled` looks for the
  selection in the page of the model, and where it isn't drawn lands it
  on the nearest thing above that is, or selects nothing.
  `settled_grounded` says that whatever window is settled, its selection
  is somewhere its page draws it (`Window.Grounded`); `step_grounded` and
  `play_grounded`, that it's so after any event and any run of them. They
  rest on `Kept.pieces_eq`, which says the page kept is the model's, and
  on `emitted_all`. The handlers' code isn't read by the proof: of the one
  that walks up to what's drawn, only that it changes the selection by a
  change noted (`restDrawn_base`), and its answer is checked. `progred_play`'s `fuzz` plays keys at random and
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
    whole file. A repeated name is an error (`Spec.duplicate_binder`). A mistake is said
    with the tokens it's at, or for a character or a text with none,
    where it was said with a character's number.
  - It costs memory: a file is read and written through lists of
    characters, at a hundred to two hundred times its size at the most
    (180 MB for a text of a million characters). A list of 200,000 elements is
    read and written in a second and a half; the reader before took six
    seconds for 20,000, being quadratic in a list's length.
- Positions carry a proof that their last byte is nonzero. Allocation
  adds digits as the list grows. `Position.between_strict`,
  `Value.listOf_values` and `Spec.insert_preserves` cover fresh addresses,
  bulk construction and insertion at any gap. Explicit valid positions
  survive a round trip. A file with no explicit positions gets one
  ordered address per element (`Spec.position_import`). The reader
  rejects empty or zero-ending positions,
  duplicate binder names, repeated roots and trailing tokens. Only eight-byte
  payloads are editable as numbers (`Value.literal_sizes`). Other byte
  lengths remain available as raw data.
- Files written with the old allocator can have a leading `0x00:` at
  65,536 elements. The reader reports this invalid key. To recover the
  surviving elements, work on a copy and remove all position prefixes
  in that list, leaving the values in order. The new addresses will
  differ. Only an earlier source can restore already discarded values.
- Fresh cells consume supplied IDs (`Model.withFresh_supply`). The window
  replenishes them during long batches. With no ID the creation request
  leaves the model alone. Save, copy, open and paste requests are delivered
  before the next input in the same frame. Copy delivery is part of the
  input that requested it, even at the end of a frame. On refusal the
  whole window stays as it was before that input (`Spec.copy_refused`).
  The proposed deletion never reaches evaluation or the screen.
- Saving writes a private sibling, syncs and closes it, replaces the
  destination with one rename, then syncs the directory. Failure before
  rename keeps the old file. Failure after rename reports that the new
  file is already visible and keeps the document dirty. Existing symlinks
  are followed. Dangling ones and special files are refused. New files
  are private. Replacement carries over ordinary permission bits, creates
  a new inode and does not copy ACLs or extended attributes. See
  `Spike/integrity.sh` for the failure tests.
- **The clipboard holds GID text.** A copy is a document of its own: the
  selected value as the root, with the definitions it reaches. A paste puts
  the root at the selection and adds the definitions the document doesn't
  have. References keep their IDs and resolve against the destination.
  An existing local definition wins. A carried definition can shadow an
  imported one because paste checks the local cell table. SDL offers
  a value as both GID and plain text. Only the GID format imports a
  structure. At a value with no caret, plain text pastes as a number
  or text. GID escapes NUL (`GidText.write_no_null`), and a private
  UTF-8 format preserves NUL in text selections between editor windows.
- The input method gets the caret position. A preedit draws a temporary
  field at that position in a line, query or prompt. A commit replaces
  selected text through the usual typing path. A cancelled preview
  changes no history (`Window.preedit_model`, `Window.composing_key`,
  `Window.commit_text`).
- **A cell opens one level deep.** A cell with a definition draws open as the
  root, a list's element, an evaluation's expression or a field of a record
  with no kind, and not inside another cell's definition; elsewhere, as a
  call's function or argument or a kind, it's its name. Space folds either
  way. The Rust version follows cells until a cycle.
- **A cell with no definition is drawn open on a hole**, `(_)`, as the
  Rust version draws it: one that was just made, or one whose
  definition is somewhere that isn't loaded. The hole is the place of
  its definition, a Tab stop like any other, and what's picked there is
  written as the cell's definition. A definition given there opens the
  cell where it's drawn (`unfolded`), since a cell that's a kind's field
  or inside another's definition would otherwise close on what was just
  made. The cell's id isn't shown, as it isn't there.

## Type-directed completion

In [odd squares](../examples/odd-squares.gid), select the reference to
`square` in `map`, press Backspace, then Return. The picker shows
`Expected Nat → Nat` and puts `square` first. Try the reference to `odd`
in `filter` and the expected type is `Nat → Bool`. Down selects the
first row of a blank argument picker. Return takes a selection. Escape
dismisses the query. To try a replacement without deleting first, type
over the reference and erase the query. Escape restores the reference.

[Completion](../Progred/Completion.lean.gid) asks [Skinny](../Progred/Skinny.lean)
for the enclosing expression with a named Lean hole at the selected path.
Ordinary evaluation still rejects missing arguments. For completion,
other missing arguments can be anonymous holes. Lean provides the
expected type and the local context. A definition can still be a
candidate even if its last reference was just deleted.

Green means that Lean's `isDefEq` found a direct type match for that
reference. The picker uses cell IDs, so two identical display names can
have different types. A call to a function and a reference to it are
different choices. The picker skips built-ins represented by lambdas
and makes no attempt to reproduce coercion or overload resolution.
Even a failed trial against the expected type is inconclusive. For
example, Lean can infer `Nat` for the literals in `List.filter ?focus [1, 2]`
and `Int` after inserting an `Int → Bool` predicate. Type errors remain
ordinary editable and saveable document states.

The graph picker receives a heading and a hint for each annotated
reference, keyed by cell ID. Each hint supplies text and says whether
the reference is preferred. Lean supplies the expected type as the
heading and marks direct matches as preferred. A blank query puts
preferred references first and preserves the order within each group.
Typing restores ordinary name search. The laws cover the exact
order and preservation of every offer and its edit (`Model.rankedOffers_blank`,
`rankedOffers_typed`, `rankedOffers_unknown`, `rankedOffers_perm`).
`Spec.picker_edits` relates the live list to ordinary value search and
`Spec.return_chosen` connects the selected row to its edit.
The answer lasts only for that picker, document and path
(`PickerHints.answers_ok`, for any fixed answer).

### Reusing Lean declarations

The editor skips completion indexing when opening a document or
browsing ordinary graph offers. The first eligible expression picker
starts the worker on demand. It prepares Lean environments and inferred
types for the named definitions, elaborates the term with the hole and
asks Lean to compare types. The first request can take longer in a large
library. The player runs the same requests synchronously. The application
still loads Lean at startup for evaluation and projections.

* A root edit, including deleting the last reference to a definition,
  leaves the definition table and libraries alone. The worker reuses
  the entire index (`Completion.indexed_ok`).
* When those inputs change, Skinny translates each named definition
  with its dependencies, omitting the source positions used only for
  ordinary diagnostics. Cell IDs locate previous answers. The exact
  command syntax and identifier decide reuse (`Evaluation.answers_ok`).
  This also applies to failures. Deleted declarations drop out.
* Shorter dependency chains go first. Where the prefix is identical,
  the next command runs in the persistent Lean environment at its end
  (`Completion.resume_ok`). Different prefixes may repeat shared work.
  The picker also reuses an environment for the enclosing commands.
  A reference type mentioning a constant unavailable in that environment
  can be displayed but gets no promotion.
* A blank picker shows “Loading suggestions…” while waiting. Typing searches
  immediately. Navigating before the answer arrives chooses from the
  ordinary list and a late answer cannot reorder that choice. There is
  no deadline for admitting matches. Leaving the picker, changing the
  document or changing libraries invalidates a pending reply
  (`PickerHints.checking_site`). Only one completion worker runs at once.

The compiler laws assume fixed answers for fixed inputs. The smoke test
counts actual elaborations on edits and compares a reused answer with
a cold one. No proof covers compiler internals or elapsed time. A changed
definition table still costs a translation pass. Long dependency chains
can repeat a large amount of syntax. Ordinary evaluation and projection
jobs still have their own caches.

Run `lake exe completion_probe --scale` to check the matches and measure
cold, repeated and edited requests with `square` removed from `map`.
The independent cases add copies of `square`. The chain makes each
reference depend on the preceding one. The edit changes `square` to a
string, so the chain loses every match while the independent copies keep
theirs. Timings exclude window drawing and loading the Lean runtime.

### Compiler probe

Run `lake exe completion_probe` for [the separate comparison](../Spike/Completion.lean)
of direct matching and elaborating each candidate.

Take [odd squares](../examples/odd-squares.gid), keep both definitions,
and remove the reference to `odd` from the converted syntax tree. Lean
then sees the equivalent of `List.filter ?focus (List.range 10)` inside
the map and fold. The syntax goes directly to the elaborator. After
elaboration, the named hole's type is `Nat → Bool`. Lean accepts `odd`
and rejects `square`. The hole also supplies the local context, so in a
lambda the editor can try the parameter as a candidate.

The probe tries two ways to ask Lean about the same list.

* **Direct** resolves identifiers and asks `isDefEq` about their types.
  This can promote local variables and definitions already in scope.
  It skips expressions, including built-ins translated as lambdas.
* **Full** asks `elabTermEnsuringType` to elaborate each candidate in the
  hole's context. It also recognizes the built-in `not` for `Bool → Bool`
  and accepts a `Nat` variable in an `Int` position by coercion. Each
  trial restores the compiler state, even on failure.

In both cases the surrounding expression is elaborated once. The checks
include reversed candidate order, another missing argument, and a type
error in a sibling expression. Lean still identified the predicate in
those examples. With the whole list missing, the element type remained
unknown and the probe declined to rank anything.

Median milliseconds over five runs of the compiled probe while editor
fuzzing ran on this machine, using Lean 4.34. The context column measures
term elaboration and synthesis. Timings exclude startup, conversion,
elaborating definitions, display and UI work. Direct skips candidates it
can't check, so these columns represent different amounts of work.

Expression | Candidates | Context | Direct | Full
--- | ---: | ---: | ---: | ---:
Odd squares with just its two functions | 2 | 3.66 | 0.09 | 3.05
Odd squares with built-ins too | 75 | 3.31 | 0.37 | 190.26
`List.filter ?focus [1, 2]` | 10 | 1.76 | 0.11 | 28.09
`List.filter ?focus [true, false]` | 75 | 0.81 | 0.34 | 247.86

## What the page costs

The view was first made by growing a part's frames and asking afterwards
what each one saw; then by derivative, as text in lines, each edit with
somewhere to go; and now as boxes, by the same derivative down to a
node's own form, and from there value by value (`docs/boxes.md`, which
has the table of what each event takes and what it's made of). The two
earlier ways are deleted. Before the last was, the editor drawn each way
was played through the same steps and gave the same selections, and the
text-lines numbers are beside the boxes' in that table.

`progred_measure 1000 1000`, a notebook of 1,000 entries, a tenth of
which reach each of ten definitions: the first page 0.52 s, an arrow key
0.6 ms, a keystroke 1.2 ms, a function added 2 ms, undo and redo 2.2 ms,
a definition a tenth of the entries reach, written, 16 ms, and every
definition written at once 0.5 s. After each, the frame that tells the
screen what changed is 0.2 to 0.8 ms.

What's still so of the tree under the boxes, which is the one it was:

- A definition written is followed by each part's notes of which cells
  its nodes read. A part that reads none of what's written says so in
  one test, and a fold changed is told only to the part it's in. A new
  cell shares a bit with a label every entry reads about one time in six
  (an entry here reads ten cells, of 62 bits); then each part is walked
  as far as the nodes with that bit, which look and find nothing. More
  bits a note would make that rarer.
- A part that reads a definition written, or has a fold changed in it,
  has its tree walked for its cells to hang again by the notes, as the
  forms are, and to the folds by their paths.
- A keystroke in one long part doesn't ask every node whether it sees
  the selection: the walk goes by the selection's path.

`progred_measure` gives its model fresh cell ids, as the editor is given
them from outside. Without them every new cell had the one id, and what a
new cell's bits cost was the same on every run.

## Where it stands against the Rust version

Here, and tried (`progred_play` plays keys through the editor with no window,
and with `fuzz`, keys picked at random, checking after each that the
page the window keeps is the model's page and that the frame takes the
scene a screen would hold to the window's, and after each run that the document is
one a file can hold and is read back the same when written, and that
every step taken back gives the document it began from; the window was
driven under Xvfb):

- The data, and the text format: the Rust version's example files read,
  and read back the same after being written, which `load_write` proves
  of any document a file can hold.
- The projection: raw cells, lists, records and blobs; text and numbers; the
  generic `kind name {fields}` with the kind's fields as places; notebook,
  section, evaluation, lambda, call (a function with a symbol goes between its
  two arguments), value wrapper. Inline where it fits, else stacked.
- **Space folds a standard list or record.** This includes Raw records
  and records with no kind. Folded containers offer a disclosure to
  reopen them. Custom projections keep control of their own contents.
  View → Collapse (Ctrl+Up) and Expand (Ctrl+Down) set the fold in
  the active pane. Repeating a direction has no effect
  (`Spec.container_direction`). Space on a selected container never starts a replacement query
  (`Spec.container_space`). Text fields still accept a literal space.
- **Select All expands from text to the active pane's root.** See
  `Spec.select_all_text` and `Spec.select_all_root`. For a notebook this
  selects the entries together. A replacement query temporarily occupies
  one part, and Escape restores the existing entries (`Entries.viewEdits_ok`).
  An embedded notebook has a selectable heading, so pasting a notebook
  into another leaves the selection on the value just pasted.
- **Mouse and keyboard share one picker choice.** Moving onto a row
  changes the choice. An arrow takes over until the pointer moves again,
  even when the card scrolls. Free movement outside pickers, menus and
  drags still needs only the last sample (`Window.moves_ok`).
- **Holding Ctrl or Cmd outlines draggable numbers.** Both the preview
  and the press use `Model.scrubNumber`. A pending value slot takes
  precedence because a modified click then picks a value. The system's
  horizontal drag cursor follows the active scrub through release or focus loss.
- **A section opens and closes at its triangle or with Space.** Folding
  selects the section and leaves its title editable. Its body and the
  body's keyboard stops disappear together. A drawing link resolves its
  target with sections open (`Window.linkSources`), then reveals the path
  to it while the selection stays inside. This preserves the user's folds,
  document and history. See `Spec.section_press`, `Spec.section_space`,
  `Spec.section_stops` and `Spec.section_revealed`.
- With nothing selected, Shift+Tab starts at the last insertion place,
  Left and Up at the last value. The offers card opens above the query
  when it would run off the bottom, with fewer rows where necessary
  (`Spec.offers_visible`). Resize and density changes keep a visible field
  in view.
- Selection as a place; arrows over what's drawn; Tab over holes, list
  insertion points and records' ends; holes answered by offers as you type
  (numbers, text, list, record, cell, a new record of a kind, a cell by name,
  a call to a function, a new named cell; for a label, the kind's fields, the
  document's labels, a new label); Return, Shift+Return and Ctrl+Return;
  Backspace to a hole and then away; text, numbers and names typed in place and
  written through, a run of typing one undo step; undo and redo of the
  document, the selection and folds. Clicks select a value or
  accept an offer. The wheel scrolls and the window resizes. If a projection
  draws the same place twice, Tab uses its first occurrence in both
  directions (`Piece.seek_nearest`, `Spec.tab_progress`). Tab commits a
  typed choice and stays in a picker that opens as a result
  (`Spec.tab_opens_picker`). With no further stop it keeps the value
  just entered selected.
  Return on a call's argument or an evaluation's expression adds a peer of
  the entry they're in, not a field on the call. Up and Down go to the
  first stop of the line above or below, as the Rust version's do.
- Copy, cut and paste (Ctrl+C, Ctrl+X, Ctrl+V), through the system
  clipboard. Pasting into a text literal preserves all the lines
  (`Spec.paste_text`). A single line of plain text edits the completion
  query even when blank (`Spec.paste_query`). A copied value or a multiline
  note can fill a blank value slot directly. An empty clipboard leaves
  even a selected file name alone (`Spec.paste_empty`). Cut and paste
  make separate undo steps when they change the document. After deletion
  the exact missing place is selected if drawn. If it disappears, the
  selection clears so Paste cannot replace a parent
  (`Spec.cut_then_paste_restores`). Pasting
  selected text over itself preserves both stacks (`Spec.paste_same_text`).
  Retyping a displayed decimal keeps the original precision when the
  displayed text is unchanged.
  Moving the caret or saving ends a run of typing. Undo and redo track
  the last saved position in history (`Spec.undo_after_save`). If an
  edit removes the redo path to that position, the document stays
  marked as changed until saved or replaced.
- The editor draws File, Edit, View, Navigate and Examples. The keys
  and menu read the same list of commands (`Progred/Menu.lean`). F10
  opens File, the arrows move, Return or Space takes an entry and
  Escape or Tab leaves. Home and End skip disabled entries. An enabled
  shortcut dismisses the menu and executes its own command
  (`Spec.menu_ends`, `Spec.menu_shortcut`). Shortcuts show
  when they fit. With a menu open, hovering another heading opens it.
- When the headings would overflow, **Menu** opens File. Click the
  arrows beside the title to change menus. In a short window, the
  up and down controls page by whole commands. The keyboard choice
  stays on screen with its original command index
  (`Boxed.menu_choice_kept`). The wheel leaves the underlying page
  still. Completion lists yield to an open menu or prompt.
- Menus and completion cards fit their text to the window. File and
  discard prompts give up clearance below the bar before running
  past the bottom. The library browser drops its footer in a short
  window. The same capacity determines the displayed rows and the
  wheel movement. The smoke test checks targets and clicks in narrow,
  short and scaled windows.
- Examples embeds this port's three documents in the executable. Ctrl+4
  opens the Editor Tour, Ctrl+5 Custom Projections and Ctrl+6 the Inventing
  on Principle Tree. Each opens in this window after the usual discard
  check, as an untitled copy in All Projections. The next Save asks for a
  path. Opening one needs no files in the working directory.
  `lake test` runs `progred_play smoke` against all three menu examples
  plus the print shop and sum of odd squares. It
  checks pointer and keyboard actions, editing and history, menu and pane
  navigation, completion after resize, and an in-memory save and reopen.
  Each event is checked against a fresh layout and a full scene.
- Files: New, Open, Save and Save As, with the file's path held in the
  model. A file is asked for in the platform's dialog, through SDL3,
  as the Rust version asks through its own library: on Linux that's the
  desktop's portal, or zenity. The dialog doesn't stop the app: the
  window waits, taking nothing but Escape, and the answer comes back as
  an edit from outside. Where the platform has no dialog the window
  asks instead, with a card that the path is typed into (a line of text
  with a line's keys, and Ctrl+V pastes into it). A path that can't be read, made sense
  of or written leaves the document as it is and the card says why.
  New, Open and Quit ask first when there are unsaved changes. A native
  close request goes through Quit (`Spec.close_dirty`). The platform's
  message box asks, with a card as fallback. Save with no file asks where
  to. A paste in the same batch precedes the save. The exact document
  sent is the one marked clean on success (`Spec.save_snapshot`). The file's name is in the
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
- Hover previews what a plain click selects (`Spec.hover_selects`).
  A field name and its colon point to the value or hole, leaving the key
  alone. Brackets point to the enclosing value. Ordinary gaps clear the
  selection on click (`Spec.whitespace`, `Spec.press_nothing`). Spaces
  in editable text and the insertion strips between list elements are
  intentional targets. Hovering a stacked list's insertion strip draws a
  thin line. Press anywhere in the strip to open that slot.
  A cell's other occurrences get a fainter wash.
  There is no preview during a menu, prompt or drag, or on the selection.
- A press with the command key (Ctrl or Cmd) picks the value pressed
  into the place that's open for one: a hole being filled takes any
  value, a label's cell too; a new field's label takes a cell, opening
  the field for its value, or selecting it if the record has it. With no
  place open, Ctrl-click on a label inspects the key's definition. A
  plain click still selects its value. Selecting a cell reference gives
  no caret in its name (`Spec.reference_no_caret`).
- The language: literals, lists, lambdas, `let` bindings (`let x = e in body`),
  calls, named values, references, the supplied functions (arithmetic,
  comparisons `=`, `<`, `>`, `≤`, booleans, strings, record/list helpers
  `hasField`, `isKind`, `elements`, `head`, `tail`, `isEmpty`, `nth`), evaluated
  by Lean, with the value and its type shown, or Lean's error, in the document's
  names, and the value it's about on red. Evaluations and failed projection
  functions display the first diagnostic in full (`Spec.diagnostic_complete`).
  Hovering an evaluation error previews the marked value in that occurrence
  of the expression. Clicking selects and reveals it (`Spec.diagnostic_press`).
  Only an explicit node mapping with a visible marked value gives a link.
  Drawing layers keep a short notice inside the fixed canvas. Types on
  parameters and results, and a function that calls itself
  (`fact {n: 10} → 3628800 : Nat`).
- **Diagnostic wrapping.** [Run.diagnostic](../Progred/Run.lean#L70-L73)
  gives Lean's `Format.fill.pretty` an effectively unlimited width.
  Explicit newlines stay. ICU supplies line breaks within each line
  (`Breaks.linePieces_complete`). The pane lays out measured pieces up to
  the available width or the 720-unit ribbon, whichever is smaller.
  Even a piece wider than the ribbon fits if the pane has room for it.
  Horizontal scrolling is needed only if a piece exceeds the allotted
  width (`Spec.wrapped_line`), or another part of the page overflows.
  Resizing reflows the message without rerunning Lean. Editable fields
  still break only at explicit newlines.
- Projections defined in the document: a def's `projection` as a layout
  (`row`, `column`, `indent`, `either`, `words`, `faint`, `center`, `rule`,
  `pad`, `border`, `panes`, `drawing`, `part`), and as a function of the record
  (`examples/projections.gid`), their parts edited in place, with projection
  errors shown inline on affected records. Text supplied by `words` and
  `faint` is a caption, even when computed from the record. It contributes
  no pointer target (`Spec.caption_no_target`). Clicking a caption clears
  the selection just like clicking a gap. The enclosing value keeps its
  keyboard stop.
- Ctrl+Return on a projected record opens a label, then a place to
  fill. Fields outside the projection follow in braces, each edited in
  its original slot. This applies to custom layouts, nested notebooks,
  sections, evaluations (including layouts returned as results), lambdas,
  local bindings, infix calls and value wrappers. In a custom layout,
  each branch of an `either` gets the stored fields named only by its
  siblings, in braces, before choosing what fits. This also works for
  choices nested inside rows, columns and borders. The kind (`isa`) stays
  implicit. A stop the child supplies at every width survives every
  alternative (`Spec.custom_field_visible`).
  Rust's `libraries/def.rs` lets a custom view hide all other stored
  fields. Here they stay available in All Projections
  (`Spec.custom_projection`, `Spec.projected_fields`).
- A root notebook keeps one part per entry. The final part draws
  **+ Add entry** and any other stored fields in braces, at their
  original paths. Changing those fields updates just the final part.
  Changing an entry leaves those fields alone (`Spec.notebook_fields`,
  `Spec.notebook_field_edit`, `Entries.fields_after_entry`). Undo can
  return to a notebook with no selectable root, so it checks the layout
  before resting there.
- Select Parent (Ctrl+U in Edit) goes from a field or argument to the
  nearest enclosing value with a visible stop. Selecting a parent ends
  text selection, so Copy takes the whole value. The root notebook's
  entries are the top level (`Spec.select_parent`).
- Rust's `Shown` filters projections by library. Here Ctrl+P in View
  switches all occurrences of the nearest custom kind between its layout
  and its fields in this pane. This also works for kinds defined inside
  the document. The menu names the affected kind. Ctrl+1 clears the
  exceptions. Plain and Raw GID disable the command
  (`Spec.toggleProjection_perform`, `Spec.projection_except`).
- View presets (`All Projections`, `Plain`, `Raw GID`) in the View menu
  (`Ctrl+1`, `Ctrl+2`, `Ctrl+3`) and side-by-side Split Panes (`Ctrl+\` to
  toggle, `Ctrl+Shift+\` or clicking the other pane to switch focus, each pane
  holding its own view preset and folds, `Spec.pane_folds`). Both panes respond to hover and scroll
  independently on both axes. The inactive pane draws over the active
  page on its own paper inside a `Scene.clip`. Loading a new document
  resets both views (`Spec.reset_panes`).
- Open Selection Beside (`Ctrl+E`) shows the selected value or the
  definition of a selected cell at its original path in the other pane.
  It keeps the selection and undo history shared (`Spec.open_beside`).
  If a path disappears or its cell changes, the pane shows an unavailable
  location until the path resolves to its original storage again
  (`Spec.focused_value`). Closing the split returns to the whole document.
  This is editor state. The `panes` layout in a projection is separate.
- Navigate includes Go to Definition (`Ctrl+G`), Go Back (`Ctrl+[`),
  Find References (`Ctrl+Shift+G`), Field Definition (`Ctrl+Shift+L`) and
  Browse Cells and Libraries (`Ctrl+L`). Field Definition inspects the key
  even when the value is itself a reference. Go to Definition follows the
  value in that case.
  Each jump records the pane's focus and selection path. Back checks those
  paths against the current document, skipping missing destinations in
  one jump. Undo can restore a destination before Back skips it. If none
  remain, a focused pane returns to the whole document. Back leaves edits
  and their history intact (`Spec.definition_back`, `Spec.back_skips_missing`,
  `Spec.back_keeps_edits`). The current layout reveals the selection or
  its nearest visible ancestor. Visits store no pixel offsets.
  Selecting a use first tries the whole document. For hidden uses the
  editor focuses the containing value.
- `Graph.lean` walks from the root through stored fields, elements and
  references. It expands each reachable document definition at most once
  and counts incoming references separately, including uses as a key.
  Find References keeps one result per use in traversal order
  (`Spec.reference_targets`). `Reference.lean` reads the enclosing record's
  projected form as a single line. Slots and occurrence paths identify
  the match even when two cells have the same name. Nested containers
  get summaries, drawings become an ellipsis, and a hidden field is
  spelled out after the preview. A standalone reference shows its name.
  Filtering searches both the path and the preview. Opening the row
  requests that use's path (`Spec.reference_choice`). Wheel movement and
  drawing use the same row capacity, with a second line for the path
  when it fits (`Spec.browser_choice_visible`).
  The catalog also includes disconnected cells, loaded files and built-ins.
  The browser and expression picker accept printed operators and their
  keyboard spellings (`×` or `*`, `≤` or `<=`, `→` or `->`, `=` or `==`).
  Completion resolves each ID before offering kinds, names and operator
  shortcuts. The first matching definition in the merged library wins.
  [File loading](rust-review/cases.md#creating-an-import) puts later files
  first within each group of imports. Distinct IDs with the
  same name remain available.
  Library definitions can be inspected by following links on the browser
  card even in a blank document. A jump into the editor requires a real path
  to the selected cell ID (`Spec.browsed_definition`, `Spec.browse_no_edit`).
  The definition card offers Rename for writable local cells with a text
  name, including keys with no path to their definition from the root.
  Accepting a changed name writes that definition once. All references
  keep their identities (`Spec.rename_preserves_references`). Replacing a
  field's value keeps its key (`Spec.field_value_keeps_key`).
  The browser is a `Prompt` with its own query and history. Its wheel
  movements are handled individually while document wheel runs still
  share a frame (`Window.wheels_ok`).
- Multi-line text literals: `Shift+Return` inserts a newline in writable
  non-name text, `Up`/`Down` navigate lines inside multi-line text before
  leaving. They aim for the original horizontal position across short
  lines and use ICU's grapheme boundaries and HarfBuzz's caret positions.
  Home and End stay on the row. With Ctrl they span the field.
  Carets, selections and click/drag hit-testing work across lines
  (`indexOfLineCol_lineColOf`, `shiftReturn_newline`).
- The picker accepts abbreviations such as `ntbk` for `notebook`
  (`Spec.abbreviation_found`). Within a group, exact names come first,
  then prefixes, substrings and scattered letters (`Model.searchOffers_eq`).
  For an exact name shared by a record constructor and its definition,
  the constructor stays first among those two (`Spec.records_before_definitions`).
  In the observatory tracker, **new Task** makes a record, **Task** refers
  to its definition and **new cell “Task”** gives a fresh cell that name.
  The card underlines the matched letters using the carets of the full label.
  Field names, kinds and custom suggestions use the same ranking.
- [Type-directed completion](#type-directed-completion) promotes direct
  reference matches on a blank query. Program errors never exclude a choice.
  Return takes the chosen row even at index zero. An untouched blank
  query away from the starting picker has no highlighted row.
- In a function or let body, a name search offers the nearest binding of a
  name first among cells (`Spec.local_reference_first`). The expression
  that supplies a let binding's value still sees the surrounding scope.
  A named function or value has its own scope even when opened inside a
  call. In All Projections, click a declared name to rename the existing
  cell. The parameter itself remains a keyboard stop for structural edits.
  Colon on a parameter or let binding opens its type. Colon again on the
  parameter's type cell opens the enclosing function's result type.
  The smoke test builds the calculator in `examples/print-shop.gid` from scratch,
  changes the discount, renames a parameter and reopens the result.
- In a root notebook entry, `=` offers an evaluation. Inside an expression
  it offers equality. Built-in operators accept their displayed symbols
  and the keyboard spellings `*`, `<=`, `->` and `==`. In an existing call,
  choosing the function opens its first missing argument. Switching
  between infix operators carries over the left and right operands
  (`Spec.change_operator`). A field already occupying a destination stays
  there, with the original operand still available as an extra field.
  The function arguments of `map`, `filter` and `fold` offer references
  before calls, as exercised in `examples/odd-squares.gid`. After local
  bindings come document functions in name order, then library functions.
- Custom `offers` on definitions (a field def's `offers` list ranks custom
  offers first when filling that field, `customOffers_included`) and external
  `.gid` document libraries (`--lib <file.gid>` on the command line or a
  document’s `libraries` field on startup and Open). Relative paths resolve beside
  the file. New and examples drop file-specific libraries. Command-line
  libraries persist (`Spec.open_libraries`). The document takes precedence
  over command-line libraries, then document imports, then built-ins. This
  order applies to editing, forms, and definitions opened by a fold
  (`Derived.lookup_eq`, `Derived.target_fold`, `Spec.projected_page`).
  The root label picker offers the built-in `libraries` key. Ctrl+Return
  on a selected notebook opens the first label beside **+ Add entry**.
  Cutting the last field keeps its exact hole available for Paste.
  Imports [load on reopen](rust-review/cases.md#creating-an-import).
  Load failures still appear only on stderr.
- A new library starts with empty definition and function lists.
  Definitions start with an empty field list (`Spec.authoring_lists`).
  A field name suggests a fresh cell, with existing names still available.
  Blank slots prioritize definitions, lambdas or layout calls as appropriate
  (`Spec.authoring_choices`). A projected row, column or either starts
  with a list of children. A part offers the enclosing definition's
  field identities (`Spec.projection_field_offer`). The name of the
  string type used to pass an ID to Lean stays out of the picker.
  [Planning](../examples/tasks.gid) supplies a Task projection and a
  function to [the schedule](../examples/schedule.gid). The smoke test
  builds a similar pair from scratch, edits a projected title, changes
  the layout and reloads the unchanged notebook.
- At an empty root, All Projections and Plain offer Notebook, Library,
  loaded starting points, then List, Record and Cell. Drawing is a
  starting point in the built-in library. A starting point is an ordinary
  cell with a nonempty text `name` and a `value`. Taking it writes that
  value as the root in one step. A prefilled notebook selects its first
  entry. Typing searches the usual values too. Raw GID and holes inside
  the document keep the ordinary picker. See `Spec.start_offers`,
  `Spec.library_start`, `Spec.template_taken`, `Spec.root_search` and
  `Spec.exact_offers_first`. Both `progred` and `progred_play` accept
  `--lib file.gid` before the document. Return and Tab both open the
  picker at an empty root or reopen the first slot in an empty notebook.
  The last notebook insertion point is visible as **+ Add entry**.
- A fresh record label lives in the selection until the first value is
  written. Starting the field leaves the document, dirty flag and both
  histories untouched (`Spec.begin_field`). The first write defines the
  label in the same step, including when the value comes from a paste.
- A value query such as `0x00ff` makes a blob. Blobs are edited in hex,
  including in Raw GID. Incomplete bytes stay in the field as a draft
  (`Spec.blob_spelling`, `Spec.blob_incomplete`).
- Integer input must fit an unsigned 64-bit value (`Spec.integer_range`).
  A signed or fractional edit changes the kind and bytes together
  (`Spec.decimal_edit`). An incomplete draft shows the value still in
  use. Float fields and individual Float results use the same decimal
  spelling, with enough places to read the value back. A float literal's
  `f64` subscript sits outside the editable digits. Clicking or scrubbing
  the subscript acts on the same number.
- The editor reads the layout directly. A drawing's shapes can be
  graphics, a closed expression returning a list of graphics, or a list
  mixing graphics and such expressions. A layer or a whole projection
  function can be wrapped in `{isa: async, expression: …}`. This is a
  projection record. The expression itself is ordinary Skinny.
- One worker runs unmarked projection code first. The window waits up
  to 32 ms for that first reply to keep slow or diverging code from
  blocking input. Explicit async jobs and notebook evaluations run after
  it without holding up paint. They share a final reply. A pending edit
  or a newer queued model supersedes either reply (`Spec.superseded_eval`).
  Current results, layouts and errors land together (`Spec.current_eval`).
- Each drawing layer gets its own Lean request containing only the
  definitions its expression uses. For a fixed evaluator, reusing
  answers by exact Lean syntax agrees with evaluating afresh
  (`Spec.evaluation_reuse`). Diagnostics use the current names.
  A canvas reserves its declared size through loading, success and failure
  (`Spec.drawing_room`). Completed layers draw in document order
  (`Spec.drawing_order`). While refreshing the same expression, the last
  picture remains. If a layer fails, its siblings still draw.
- A projection can compose two layouts with `panes`, including another
  pair or a `part` for an editable field. The pair shares the page's
  scroll. A side that fits stays visible within the pair. Revealing a
  field already in view because of pinning leaves the vertical scroll
  alone while it's still within the page (`Spec.reveal_stays`). Keyboard
  navigation checks where the field is drawn (`Spec.key_shows`,
  `Spec.text_shows`). In text taller than the window it follows the
  caret's row. Both sides stack below 600 logical units between the page
  margins. Plain and Raw GID expose the underlying data. Rust interprets
  rows and columns at the root of a view in `workspace.rs`. Here a pair
  works anywhere a layout does, and the GID reader knows nothing of
  panes. Horizontal wheel movement pans the page under the pointer and
  keyboard navigation reveals the selection in the active view. In text
  wider than the pane, the caret stays in view (`Spec.reveal_across`,
  `Spec.reveal_wide_caret`). Consecutive wheel movements in a frame are
  rounded and clamped individually. Only the final position needs
  scene edits (`Window.wheels_ok`).
- The wheel over a long list of offers scrolls its visible rows without
  changing the keyboard choice. Keyboard input reveals the choice again.
  Focus loss ends text drags and number scrubs, including in a prompt.
  Pointer departure alone keeps capture.
- The window receives ordered lists of consecutive pointer positions
  and wheel movements. Expanding them gives every original event
  (`App.batches_events`). Hover reads the last point. Text selection,
  menus and prompts step through each point. Outside scrubbing the
  resulting window equals handling the positions singly (`Window.moves_ok`).
- Ctrl/Cmd-drag follows the Rust number gesture in `Progred/Scrub.lean.gid`.
  A drag starts at three logical pixels of travel. Four horizontal pixels
  move a step at the starting scale, the second significant digit up to
  one for floats and one for integers. Each sample contributes its own
  horizontal movement at its current height. Moving down 24 logical
  pixels makes float steps ten times finer, 60 makes them a hundred
  times finer. Whole-number steps stop at one. Vertical movement changes
  precision without changing the value (`Spec.scrub_vertical`).
  The editor shows the active decimal places and keeps significant digits
  already displayed when switching to a coarser step.
- Window coordinates retain fractional pixels. Each batch uses the full
  path, carrying unrounded motion into the next batch (`Spec.scrub_batches`).
  Commit at most one write and lay out once per batch (`Window.scrub_moves`).
  A change and return within one batch still counts as an edit. Returning
  at a different sensitivity can end at a different value. Undo restores
  the original document in one step (`Spec.scrub_drag_single_undo`).
- During a scrub with deferred drawing layers, the editor collects
  further motions until the current picture finishes or its pass is
  55 ms old. A release, keystroke or other input ends that wait
  immediately. A current reply can land before the next sample, so
  continuous motion doesn't discard every picture. The next evaluation
  starts while the editor lays out those changes together. Slower passes
  can still be superseded until the drag pauses.
- Live vector drawings can link a graphic to a source value. One mark on the canvas holds
  the links. Hover and Ctrl/Cmd-click use the last linked shape hit
  (`Spec.drawing_link_at`, `Spec.drawing_link_overlap`). Thin strokes
  and small circles get a minimum picking radius of three logical units.
  Labels use their measured text room. The accent follows the graphic
  above the canvas, and the corresponding source is outlined in the text.
  In `examples/iop-tree.gid`, the
  root's projection puts the sky, two ridges and a flowering tree in
  three async layers in one pane and the editable controls and program
  in the other. The smoke test counts Lean calls when changing petals
  and compares reused layers with a fresh evaluation. The program
  uses the Rust random library’s keys and draws, with 16 translucent
  blossoms per twig by default (capped at 32). `opacity` takes an RGB
  color and an alpha from 0 to 255.
  The canvas is a fixed 300 by 375 logical units. Rust sizes its drawing
  to the window and places the whole program alongside it.
- `Spec.accounted` describes what one atomic event can do to the
  documents reachable through the entire undo and redo history.
  `Spec.undo_history` and `Spec.redo_history` establish the transfers
  made by the keyboard shortcuts. `Spec.write_here` and `Spec.write_apart`
  describe which stored values a write can affect, including through
  aliases. `Spec.typed_text` follows a character typed into a text
  literal through the whole event to the changed bytes.
- The page by derivative, down to a value's own boxes
  (`docs/boxes.md`): delimiters as tall as what they're round, a stacked
  list between one bracket down each side, a record's fields hugging
  their labels, and a proved resize fast path (`Box.ignoresGiven`,
  `Box.margin`, `Put.again`) that skips relayout of unchanged parts on
  window resize. What the page costs, above, has what it takes.

Not here yet:

- Document panes share scrolling and have no draggable divider. Their
  breakpoint uses the width of the page, even for a nested pair.
- Names made of parts.
- Of hover: the other places what the pointer is on is are marked for a
  cell only, the Rust version's also for the same place in a cell drawn
  twice, which one view doesn't do.
- The remaining Rust layout nodes (`flow`, `at`, `jump`, handlers).
- Definitions that refer to each other in a circle; `match`, structures:
  Skinny is expressions, `let` bindings, lambdas, calls and types.
- Of text: scripts that run right to
  left, fonts beyond the two built in (the system's, for a character
  neither has) and places finer than a pixel.
- More than one window, so New Window and Close; Open here replaces the
  document in the one window, as the Rust version does on the web.
- The remaining menus are Projections and Help. Libraries are in Navigate. A tap of
  Alt to open the bar; the native menu on macOS.
- CAM, Fidget, the web and macOS targets.
- What the page still does in proportion to more than the change
  (`docs/boxes.md` has the layout's own):
  - A document edit still scans for jobs and generates their Lean syntax.
    Reuse skips elaboration and execution of unchanged layers. Editing a
    child retains the enclosing form's shapes and links when only its
    slots change. A new layer result still rebuilds the canvas shapes
    and links together. A function that
    computes a whole layout still runs on each distinct record of its kind.
  - Its lists are linked lists, so an edit at a position costs the
    position: finding a part among the parts, a kid among a value's
    kids. A value on the way to a change is chosen and placed again with
    its kids as they stand, so it costs its width. A sequence held as a
    tree would make these the logarithm.
  - `Boxed.targets` can restrict notebook edits to the entries reached
    by a changed selection, fold or definition. A change of preset,
    library or evaluation results can still require visiting all parts.
  - Each value keeps its ordinary arrow lines with its chosen boxes
    (`Choice.lines_eq`). A parent chosen again joins its kids' lines at
    their slots. An arrow still searches rows from the top, and for a
    pending selection or a field label it reads the whole part's boxes
    again (`Piece.lines_eq`, `Piece.arrows_eq`).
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
    projection, makes that node's form again with the kids it had, since
    those read their whole value.
  - What's over the document and what's under the page's parts (the
    outlines, the washes, the caret) are made from nothing at each event
    and each drawing. The parts themselves are kept on the screen and
    sent what changes (`docs/boxes.md`, "The screen keeps the parts"); a
    part laid out again is drawn again whole, and nothing goes inside
    one.
- Where a comparison remains. A change of the selection, the folds or what
  Lean gave is asked of each part by whether what the part takes of it
  differs (`sameFor`): small values compared once each, and what Lean
  gave as one object before it's looked into. None is a search for what
  changed. Within a part a node says, from its label and the edit,
  whether it could be stale; the form then made for it is compared with
  the one kept (`Form.same`), and one that's the same is laid out no
  further (`docs/boxes.md`, "What was decided"). A document written isn't
  compared with what it was: a write says where it is. A write in a root
  that isn't a notebook has the root it leaves looked at, for whether it
  has become one (`Entries.edits`), which is a question of the new root
  alone. A whole document, or a root written whole, has its parts cleared
  and filled again, with nothing matched against what was there.
- Entry numbers, which the Rust version shows in a margin.
- The event proofs cover atomic events. Text input can also arrive in a
  batch of multiple characters. The fuzz checks those one character at a
  time. The history laws describe documents at every depth, with folds
  checked on the immediate round trip. They leave the intent of many
  individual commands open.
- Tab's progress within a fixed piece leaves open how to reason about
  the full walk when selecting a place changes the page or creates an
  entry point. Custom alternatives can reorder fields or draw one
  more than once. The preservation law covers the presence of a stop
  across widths, with no promise about order or uniqueness.
- `Window.play_frame` covers the edits sent to the screen. The native
  renderer is checked separately against redrawing the scene. Likewise
  the file, clipboard and evaluation laws cover the pure protocol. File
  system behavior, task scheduling and the Lean runtime are outside the
  proofs. A diverging evaluation can still keep the next task waiting.

- A graph-defined stock timeline is an ordinary drawing request with a
  transient completed-segment cursor. It uses linked view controls, not
  document writes or a launch mode. Numerical row histories and native
  row tiles accelerate the existing sampled stock reference; exact
  extent, geometry, and generation boundaries are described in
  [Sampled stock time](temporal-stock.md). The current logical request
  identity is shared by repeated occurrences of that same request.

- A native analytic field drawing has a view-local orbit camera. Drag
  the actual drawing and double-click to reset. A bounded indexed mesh
  supplies unambiguously labelled provisional motion; release traces
  the ordinary progressive final pixels at exactly that camera.
  The model-space sample lattice and packed mesh are retained under
  the authored expression/size key, independently of angle or material.
  [Native orbit preview](native-orbit-preview.md) explains the
  approximation, sample reuse, generation and geometry boundaries.
