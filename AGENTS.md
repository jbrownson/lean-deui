# Working here

Read `README.md` first for what the repository is.

## How work is read and decided

- **The laws are the reading surface.** A module's theorems, with their
  docstrings, are what gets read; the proofs are checked, not read. Laws
  exist for what a reader needs plus anything tricky.
- **Questions are questions.** A question asked to understand something is
  not a request to change it. When something should change, say so and
  why; for changes to what's read (laws, names, structure), wait for a
  yes. For small, clearly good fixes, decide, do it, and report.
- **Honest assessments.** Don't agree to be agreeable, and don't dress a
  weakness up as a strength. Speed matters in absolute terms, not relative
  ones.
- **Names:** prefer descriptive structure to terse names, and don't
  replace spelled-out terms with new abbreviations without asking.
- **Comments don't document Lean itself.**
- **No caches outside the proofs.** Anything kept to save work is a
  `Cached` result in Lean, with a law that keeps it in sync; the native
  side keeps only what the scene's edits say, applied as `SceneEdit.apply`
  does.

## Changes

- Commit to `main` and push; no pull requests unless asked.
- `lake build` must pass, with `Axioms.lean`'s checks, and the examples
  must run.
- For a new law, run a sabotage check: break the code or the law and
  confirm the checker rejects it.
- `native/screen.c` reads Lean values (`Scene`, `SceneEdit`, `Shape`,
  `Point`) by their layout: a constructor's object fields, then its
  scalars. When a type it reads changes, check the
  layout with `set_option trace.compiler.ir.result true`.
- `progred` sets the screen's scene once and then sends edits
  (`Boxed.Window.frame`). The laws stop at the edits: that the screen
  does what they say is checked by comparing the window's pixels, under
  Xvfb, with a build that sets `w.scene` every frame.
- Text is measured and drawn by `native/text.c` alone, with the fonts in
  `assets/`. `Font.width` must stay a function of its arguments: the
  layout's laws treat it as one. A width that's kept is kept with a proof
  that it's the text's; no memo of widths in C.
  Don't measure text by counting characters.
- A line of text is edited through `Deui.Field`, moved by the places
  `Deui.Breaks` gives (ICU's) and placed by `Font.carets` (HarfBuzz's).
  Its keys are `fieldKey`'s and its pointer `fieldPressed`'s and
  `fieldDragged`'s, for the document and a prompt alike: a text box's
  behaviour goes there, once, and follows the Rust version's
  (`ui/puri/src/edit.rs` in progred).
  Don't step a caret by one character, or find a word by looking for
  spaces: ask the library.
- What the pointer is on is worked out when the window is drawn
  (`Window.hovered`) from where the pointer is and what's laid out; the
  window keeps only the pointer. Don't keep the hovered occurrence: it
  would be out of step after a scroll or an edit.
- The caret, and what's selected of a text, are shapes drawn under the
  page over the room of the text's mark (`caretShapes`, `Page.textIn`),
  and aren't in the form: don't put in a form, or anything else the
  layout reads, what the layout doesn't depend on. A line's text is kept once, in the
  document: the caret in it (`Editing.line`) is two places and no text,
  and readers get the text from `Model.typedIn`. Only a query and a
  draft (a line the document can't have as typed) hold text of their
  own. Change typed text through `retype`, and a caret through
  `Editing.moved`; don't add a copy of the document's text to the
  selection.

## Progred

- `docs/progred-port.md` is the reading map for `Progred/`: what the Rust
  version does, what this port decides, and what isn't here yet. Keep its
  last section true as things land.
- `docs/laws.md` is a draft of behavior laws to pick from: candidates
  stated in `Spike/Candidates.lean` with no proofs, and what
  `progred_play … fuzz … candidates` found of each. A candidate that's
  proved moves to `Progred/` as a theorem, and the doc says so.
- `Progred` depends on `Deui`, never the reverse. Something Progred needs
  goes into `Deui` only when it's general.
- A new cell id in source is minted with `openssl rand -hex 16`, and at run
  time with `CellId.new`. Never make one up or derive one from a name.
- `progred_play` plays keys through the editor with no window and prints
  what it would show; try an editing change there first. With arguments it
  plays them as keys (`'<tab> note <enter>'`), from the `.gid` file that's
  the first if there is one; with none, its own walk, whose output is what
  to compare before and after a change. It says so if the page the
  window keeps isn't what laying the model out again gives, if a change
  is left noted that no edit said, or if the selection is nowhere drawn
  (the laws say none happens; this looks).
  `unwind` before the keys plays them, takes every step back, and says
  whether that's the document it began from. `progred_play examples/tour.gid fuzz 300`
  plays keys, the pointer and the window resized (`%w,h`) or at another
  density (`%n`, in 480ths), picked at random, and says only what went
  wrong, and after which steps: run it after a change to a handler, to the
  forms or to the window.
- The selection is always somewhere that's drawn: `Window.settled_grounded`,
  whatever window is settled, after an event's edits, edits from outside
  or a new size. What makes it true is `Window.settled`, which lands a
  selection the page doesn't draw on the nearest thing above it that
  is. That's the net, not the behaviour to aim for: a
  handler that opens a place or rests the selection where the forms
  decide whether anything is drawn asks the layout itself (`placed`,
  `restDrawn`, `restStepped`), and the fuzz says when one didn't and the
  selection had to be landed.
- A document saved and loaded is the document: `GidText.load_write`,
  `load others (write d lib) = .ok d`, for every document there is. It's three laws end
  to end, and a change to how something is written or read is a change
  to the step it's in and that step's law: characters and tokens
  (`GidText/Token.lean`, `lex_spell`), tokens and the tree
  (`GidText/Syntax.lean`, `File.read_pieces`), the tree and the document
  (`GidText/Values.lean`, `File.document_of`). The readers aren't
  `partial` and take no fuel: one that calls itself does so on less than
  it was given, and says so in its type (`Left`).
- An event the editor doesn't answer makes no model (`Window.respond`
  gives none), and the window isn't edited or settled.
- The page is incremental steps composed (`paged`, in
  `Progred/Laid.lean`), and `paged_ok` is their laws composed. A part is
  laid out by `Progred/Derived/` and `Progred/Boxed.lean`: its value as
  a tree that mirrors it, each node's own form, and its boxes chosen and
  placed value by value. The window holds the page as a `Kept` of its
  own model and setting: move it with `Window.edited` or `Window.sized`,
  never lay one out beside it.
- A form (`Boxed.shape`, cut by `Derived/Own.lean`) draws a node from
  its label and what it's given, and nothing else. It reads definitions only through `look`; a
  cell it reads is one of the node's keys (`stored`, `through`), or its
  name won't be drawn. A part's notes are of those keys (`note`), and a
  definition written reaches a node only by them; the one key no note
  has is the label the selection is adding (`pending`, `selKey`). It
  reads the selection, results and errors only
  through the node's `View`; something new a form depends on goes into
  `View`, `view` and `differs`. A node sees the selection only at itself
  or a step in: the walk for a selection moved goes by its path
  (`enters`, `differs_off`), so a form that showed a selection further off would
  break that law. A value the node hasn't got is a hole the node draws
  itself: the selection never changes the tree.
- What hangs under a cell is the tree's to say (`Derived/Links.lean`),
  and a form reads only whether something does. A part is given only the
  folds, the selection and the errors in it (`narrow`); something new
  that's by path is narrowed there, with a law that the part is drawn
  the same (`tree_inside`). Whether a cell hangs open depends on its
  definition and the fold at its path, and the walk that hangs cells
  again passes a subtree by those two (`missed_node`, `folded_off`):
  something new it depends on needs one that answers for it. A node's label is its
  value without what's inside (`shallow`); a node drawn from more has its
  whole value (`reads`), and is given its label again by every write
  beneath it.
- A function whose result is used twice binds it once (`let made := …`).
  The compiler doesn't share a call repeated in two branches, and a
  recursive one repeated is exponential.
- The model's edits say what changed, and the view compares nothing to
  find out. What the view reads of the model (the document, the selection,
  the folds, what Lean gave) is changed only
  by `Model.change`, which notes the change: write the document through
  `Model.write`, saying the writes (`.set path value`, `.delete path`,
  `.define cell value`; it gives none, and writes nothing, if one of them
  leads nowhere), and the rest through `change`,
  `selecting`, `folding`. Setting one of those fields directly doesn't
  compile: the model holds a proof (`Model.noted`) that they're what
  the noted changes make, and the error is a type mismatch at
  `m.noted`. Don't get round it by restating the proof; make the change
  through `change` or a step. And don't call `taken`, `Change.apply` or
  `Edit.apply` in a handler: they start a model anew, and what was noted
  before is lost (`emitted_all` is about a model that kept its base). A stage that needs to know what
  changed gets an edit that says so; it doesn't compare a value with what
  it was. Comparing isn't ruled out: a stage that's tempted to compare
  is a sign that what changed was known somewhere and lost on the way,
  so say so, and find where, before settling for it. It can be cheaper
  to compare something small than to keep what changed and route it,
  as a form taken again is compared with the one kept (`Form.same`).
- `progred_measure` says what laying out and each kind of event cost;
  run it before and after a change to the forms or the layout, at a
  width, on a file or a notebook of so many entries
  (`progred_measure 1000 examples/tour.gid 1000`), and with `one` on the
  same as one part. `gid_show 400 file.gid` prints a file's page as
  text at a width.
- A command, something a key with Ctrl asks for, is a `Command` in
  `Progred/Menu.lean`, with its name, its key and the menu it's in; what
  it does is `Model.perform`, and whether it can be done now `Model.can`.
  A key isn't matched anywhere else, so the menu always shows the key
  that works.
- What's drawn over the document, the card of offers, the menu bar, a
  prompt, is a box of its own (`Progred/Cards.lean`), made from the
  whole model at each event and each drawing and placed by the window
  from the room of what it's for (`Window.laid`). Its state needs no
  `Change`.
- The editor reads and writes files only in `Outside.edits`, through the
  `Files` it's given: a handler asks (`saveAsked`, `openAsked`), and the
  answer comes back as edits. `progred_play` gives it files in memory, so
  no replay or fuzz touches the disk. A document replaced is
  `Model.opened`, which is not a step and leaves none to take back.
- What the platform asks, a file in its dialog, whether to lose changes
  in its message box, is asked in `Outside.asked` through the `Dialogs`
  it's given, of a prompt the handler left (`Prompt.file`,
  `Prompt.discard`); where the platform can't ask, the prompt becomes a
  card in the window. `progred_play` has no dialogs, so it plays the
  cards. A dialog can be tried without a desktop by a stand-in for
  `zenity` on the PATH that prints a path.
- A handler changes the document only by `write`, which makes a step
  that undo takes back (`write_undone`) and whose document is the writes
  asked for, one after another (`write_doc`). Don't build a document and
  hand it over: nothing takes one but opening a file. `change` is for the
  rest, the selection and the folds, and won't take a change to
  the document: no step would know of it. The fuzz takes
  every step back after each run and says if that isn't the document it
  began from.
- A record's fields and a list's elements are both an `Ordered`
  (`Progred/Gid.lean`): values by key, the key a label or a position,
  which can only be in key order with no key twice
  (`Ordered.ascending`). Putting an entry first takes a proof that the
  next key is after it, so there's nothing to remember and nothing to
  check. `Fields` and `Items` are the two, and `Record` and `Elements`
  a whole record's and a whole list's. One is made with `set`,
  `Ordered.ofList`, `Value.ofKind`, `Value.listOf` or `Value.listOne`,
  which need no proof from the caller, or with `.cons` and the proof.
  The functions and their laws are written once, for any key. What
  reads the entries without going into their values takes `toList`;
  `get?_eq`, `toList_set`, `toList_erase` and `toList_mapValues` say
  what the functions are of that list, and `toList_inj` that the list
  is the entries, so a law about the list is a law about the record or
  the list. `Sorted.set` and `Sorted.landing` are the plain-list
  versions those laws are said in. A function that calls itself on the
  values goes over the entries themselves, a case for `.nil` and one
  for `.cons`, and needs one such function for fields and one for
  elements, as `tree` has `fieldTrees` and `itemTrees`. Where a list
  is long and read on every key, as the root notebook's entries are,
  use `size`, `nth?`, `indexOf?`, `landing` and `foldl`, which don't
  make a list first; each has a law saying it's the list's
  (`size_eq`, `nth?_eq`, …).
- Skinny is the language: the subset of Lean that `Progred/Skinny.lean`
  makes from a document. A function Lean supplies is a cell in
  `Progred/Builtin.lean` and a case in `Skinny.supplied`; what code is run
  against, besides Lean's library, is `Progred/Prelude.lean`.
- Model what you mean: when something new needs saying, give it its own
  name, step or type, rather than encoding it in a mechanism that means
  something else.
