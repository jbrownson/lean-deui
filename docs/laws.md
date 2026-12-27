# Laws the editor is held to

There are two kinds of law in this repo.

- A **behavior law** says what the editor does, as someone using it would
  say it: undo gives back what was there, Tab ends, a paste puts the value
  there, saving then opening gives back the same document. It's stated of
  the model, its events (`Window.step`), or the pure outside protocol
  (`Progred/Protocol.lean`), and it doesn't care how the screen is kept up
  to date.
- A **refinement law** says a fast way of doing something gives what the
  plain way gives: the page kept between events is the page laid out from
  nothing, the edits sent to the screen make the scene that's drawn. Those
  are what deui is for, and they're all proved (section 6).

Read the proved product laws in [Progred/Spec.lean](../Progred/Spec.lean).
The default `lake build` checks both libraries, including the axiom guards
in [Progred/Axioms.lean](../Progred/Axioms.lean) and `Deui/Axioms.lean`.
[Spike/Candidates.lean](../Spike/Candidates.lean) has proposed laws,
including some whose proved versions need more precise hypotheses.
Where one can be, a law is stated of `Window.step`, which is the whole of
what one event does:

```lean
def step (w : Window) (e : App.Event) : Window
```

## How each was looked at

`progred_play` plays events picked at random (keys, the pointer, the
window's size) through the editor with no window. With `candidates`, it
looks at each candidate it can at every step:

```
.lake/build/bin/progred_play examples/tour.gid fuzz 300 7 candidates
```

The numbers below are from 800 runs of forty steps: 300 on
`examples/tour.gid` (seed 7), 300 on `examples/projections.gid` (seed 11)
and 200 on an empty document (seed 3). **Looking proves nothing.** It
finds candidates that are false, and it found several.

Each candidate has one of these:

- **proved**: a theorem, named.
- **looked at**: tried so many times, never failed. Not proved.
- **false**: there's an example. Either the statement is wrong, or the
  editor is.
- **not looked at**: stated only.

## What it found (and fixed)

The first three findings are fixed.

1. **Tab gets stuck at the end of a plain record** (3.3) — **fixed**. In a
   new document, `<tab> note <enter>`, `{`, then Tab forever used to stay
   on the record's end because `stopTyping` reset `Stage.label` back to
   `Stage.edge` before `.fieldEnd`. `Model.key` now advances directly past
   an empty label, and `Model.openAt` only attaches an entry anchor when
   `stage == .pending`.

   ```
   .lake/build/bin/progred_play '<tab> note <enter>' '{' '<tab>' '<tab>' '<tab>'
   ```

2. **A copied text, pasted onto another text, types `{`** (4.4) — **fixed**.
   `Model.pasted` now extracts `lineOf` from a copied literal document when
   pasting into a line being typed (proved by `Spec.pasted_line`).

   ```
   .lake/build/bin/progred_play '<tab> note <enter> "hello <enter>' '<enter> <enter> "x <enter>' '<up>' '<c-c>' '<down>' '<c-v>'
   ```

3. **A selection open for a value, where there is one** (3.1, 3.2) —
   **fixed**. `Boxed.shape` for `.name` now falls back to `value look w l`
   when a name slot holds a non-text value, keeping it selectable as
   `.value` instead of drawing it as `.hole`. (Fuzz runs on 3.1a–d, 3.2,
   and 3.2b now pass with 0 failures.)

   Separately, fuzzing also uncovered an unbounded recursion in
   `Skinny.term` on cyclic non-lambda cell definitions (`c = c`), now
   guarded via `s.defining`.

Two candidates need a precondition.

4. **A character typed, then Backspace** (2.1) is false for a combining
   mark: it joins the letter before it, and Backspace erases both, since
   it erases what ICU says is one character to a reader.
5. **A new cell's id is new** (1.6) is false with no assumption: a model
   that has run out of ids gives the default one.

6. **Text cut from a query, pasted back** (4.3c) used to become a value
   when the cut emptied the query. **Fixed** for single-line plain text.
   `Spec.paste_query` says where the text goes and that the document and
   both history stacks stay put. A clipboard that parses as GID still
   carries a value.

## 1. The document, and undo

Proved already, of the parts:

| law | says |
| --- | --- |
| `Position.spread_length`, `Position.spread_ordered` | every length gets exactly that many distinct addresses in increasing order |
| `Value.listOf_values` | reading the constructed list yields every original value, in order, including repeats |
| `Position.between_strict`, `Spec.insert_preserves` | insertion at any gap adds one entry there, preserving every previous key and value |
| `Model.withFresh_supply` | creation uses a supplied cell ID or leaves the model alone when the supply is empty |
| `Value.word8_bytes8`, `Value.literal_sizes` | every machine word comes back intact and numeric decoding requires exactly eight bytes |
| `Model.write_doc` | writes give the document the plain definition of each write gives |
| `Model.write_undone` | a write, undone, gives the document, the folds and the selection (at rest) there were, and the undo steps there were |
| `Model.enact_joined` | a keystroke in a run of typing joins the run's step: one undo takes the whole run back |
| `Model.undone_redone`, `Model.redone_undone` | undo then redo, and redo then undo, give the document and folds back |
| `Model.opened_doc` | a document opened is that document, with nothing selected and nothing to undo |
| `Model.back_ok` | a change taken back gives the root, the selection and the folds as they were |

The following laws connect these operations to the events the window
actually handles.

### 1.1 Every event is accounted for

`Spec.accounted` is proved for every atomic `Window.step`. An atomic
text event carries at most one character. The fuzz checks a string
one character at a time.

`Model.past` and `Model.future` read the two stacks as sequences of
documents, nearest first. The editor keeps only the changes. The
specification replays them to describe every reachable document.
[The six cases of `Laws.Accounted`](../Progred/Laws.lean) are as follows.

| Event effect | What has to hold |
| --- | --- |
| No document change | The document and both stacks are unchanged |
| A step | The previous document heads the new past, the whole old past follows it, and redo is empty |
| Joining a typing run | The run has a step, the entire past is unchanged, and redo is empty |
| Undo | The current document moves to the front of the future and the first past document becomes current |
| Redo | The current document moves to the front of the past and the first future document becomes current |
| New | The document and both stacks are empty. The previous document was clean or a discard prompt for New was open |

The step and transfer cases also check that reversing the step restores
the document and folds (`sameDoc`). Files and examples open in the outside
protocol. The original fuzz check compared stack lengths and the nearest
document. The current check compares the documents at every depth.
In 300 runs starting at seed 7 it checked 15,464 atomic events with no failures.

### 1.1b A run of typing has a step to join

```lean
def run_joins : Prop := ∀ (w : Window) (e : App.Event),
  (w.m.typingRun = true → w.m.undo ≠ []) → (w.step e).m.typingRun = true → (w.step e).m.undo ≠ []
```

**Proved**: `Progred.Spec.run_joins` (for every atomic event `single e`; proving this also caught and fixed a real corner case in `Model.typed` on empty `Kinds.name` slots when `m.write` fails). Also looked at 34,961 times, 0 failures. `enact_joined` assumes it.

### 1.2 Moving leaves the document

The arrows, Home, End, Escape, the pointer moved (when not 2D-scrubbing a number) or let go, the wheel and
the window's size write nothing.

```lean
def moving_doc : Prop := ∀ (w : Window) (e : App.Event),
  moves e = true → w.m.scrub = none → (w.step e).m.doc = w.m.doc
```

**Proved**: `Progred.Spec.moving_doc` (and for 2D number scrubbing, `Progred.Spec.scrub_drag_single_undo` proves an entire scrub drag collapses into a single undo step restoring the original document). Also looked at 12,883 times, 0 failures.

### 1.3 Undo, then redo, as keys

`undone_redone` is of the model's two functions. This is of the keys, with
no menu open and no prompt asking (`quiet`).

```lean
def undo_redo : Prop := ∀ w : Window, quiet w → w.m.undo ≠ [] →
  ((w.step (ctrl 'z')).step (ctrl 'z' true)).m.sameDoc w.m
```

`Spec.undo_redo` proves the round trip. The two keys could both do
nothing and still satisfy that law. `Spec.undo_history` and
`Spec.redo_history` each prove the transfer of one document when the
corresponding stack has a step and no prompt or menu is open.

### 1.4 Settling leaves the document

After each event the window moves the selection to somewhere that's drawn
and scrolls to it (`Window.settled`). That writes nothing.

```lean
def settled_doc : Prop := ∀ w : Window, w.settled.m.doc = w.m.doc
```

**Proved**: `Progred.Spec.settled_doc`.

### 1.5 The library's cells aren't written

```lean
def library_kept : Prop := ∀ (w : Window) (e : App.Event) (c : CellId),
  w.m.library.any (·.1 == c) = true → (w.step e).m.doc.cells[c]? = w.m.doc.cells[c]?
```

**Proved (core write-protection laws)**: `Progred.Spec.writable_set_library` and `Progred.Spec.writable_delete_library` (any `Document.set` or `Document.delete` at a `writable` path leaves every library cell's entry in `d.cells` untouched). Whole-event `library_kept` also looked at 35,115 times, never failed.

### Where a write lands

`Spec.write_here` proves that a single accepted write reads back at its
resolved location, including absence after deletion. `Spec.write_apart`
proves that a batch preserves every separate stored location. For each
write the path is resolved after applying all preceding writes. Two
paths through different references can reach the same cell. In one
stored tree the changed place, its ancestors and its descendants can
change. Sibling subtrees cannot.

### Labels and their definitions

`Spec.reference_no_caret` proves a newly selected reference has no caret
in the name it displays. `Spec.field_value_keeps_key` proves that putting
a value in a field keeps the key and preserves its definition when the
field lies outside that definition. This qualification matters for a
cell used as a key inside its own definition. `Spec.rename_preserves_references`
proves that an explicit rename changes only the name bytes in that one
definition and every reference path still leads to the same cell.

### 1.6 A new cell's id is new

```lean
def fresh_new : Prop := ∀ m : Model, m.doc.cells[m.fresh.1]? = none
```

**False** as stated: `Model.fresh` gives the default id when the model's
ids have run out. The world outside adds 64 when there are fewer than
32, after each batch of events, so the law that could hold is that a
batch never uses more than the model has. And the ids are random,
so "no document has this one already" is an assumption, not a theorem.

### 1.7 No quitting with changes, unasked

```lean
def asked_first : Prop := ∀ (w : Window) (e : App.Event),
  w.m.dirty = true → w.m.prompt = none → w.m.quitAsked = false → (w.step e).m.quitAsked = false
```

`Spec.asked_first` is proved for each atomic event. A close request from
the window manager now goes through Quit. `Spec.close_dirty` proves that
with unsaved changes, no prompt and no prior quit request, closing asks
to discard and keeps the document dirty. The headless script accepts
`<close>`. The platform's handling of the dialog remains outside Lean.

## 2. Text

Proved already:

| law | says |
| --- | --- |
| `Model.retype_typed` | a line retyped is, to its readers, the text and caret that were typed |
| `Model.typedIn_line`, `Model.typedIn_line_ok` | the text a caret is in is the document's, and the caret is within it |

### 2.1 A character typed, then Backspace, leaves the document

```lean
def typed_back : Prop := ∀ (w : Window) (sel : Selection) (caret : Nat) (rested : Bool) (c : Char),
  quiet w → w.m.selection = some sel → sel.editing = some (.line caret caret rested) →
    ((w.step (.text c.toString)).step (.key Model.keyBackspace true 0)).m.doc = w.m.doc
```

**False** for a combining mark (found by hand, not by the fuzz, which
tried `x` 2,332 times and never failed). It needs "a character that's one
to a reader on its own" in place of `c : Char`.

### 2.2 A text is written as typed

`retype_typed` says what a line's readers see. This says what's in the
document.

```lean
def text_written : Prop := ∀ (m : Model) (sel : Selection) (f : Deui.Field),
  ((m.at? sel.path).bind (·.text?)).isSome → m.doc.writable m.library sel.path = true →
    ((Model.retype m sel f).at? sel.path).bind (·.text?) = some f.text
```

**Proved**: `Progred.Spec.text_written` (for any text literal reachable in `m.doc`, proving UTF-8 round-trip directly in Lean without extra axioms).

`Spec.typed_text` goes through a whole window event. With a text literal
open for editing and no menu or prompt, typing one character gives the
text that `Field.put` specifies. Every stored location separate from that
literal's bytes stays unchanged, including other fields in the same cell.

## 3. The selection

Proved already:

| law | says |
| --- | --- |
| `Window.play_grounded` | after any events, the selection is somewhere that's drawn, or nothing's selected |

### 3.1 The selection fits the document

```lean
structure Selection where
  path : Path
  stage : Stage                -- edge: resting on a value; pending: open for a value; label: open for a label
  editing : Option Editing     -- a query a picker answers, a caret in a line, or a draft
  anchor : Option Path

/-- A selection that fits its document. -/
structure Fits (m : Model) (sel : Selection) : Prop where
  edge : sel.stage = .edge → (m.at? sel.path).isSome
  pending : sel.stage = .pending → m.at? sel.path = none
  label : sel.stage = .label → ∃ fields, m.at? sel.path = some (.record fields)
  caret : (sel.editing.any fun e => !e.picker) = true → ((m.at? sel.path).bind Model.lineOf).isSome

def fits : Prop := ∀ (w : Window) (e : App.Event),
  (∀ sel, w.m.selection = some sel → Fits w.m sel) →
    ∀ sel, (w.step e).m.selection = some sel → Fits (w.step e).m sel
```

(`Selection` is shortened here to what matters.)

**Looked at** (after fixing finding 3): 0 failures across 800 runs (`edge` 7,446 times, `pending` 6,802, `label` 390, `caret` 4,425).

### 3.1e A menu and a prompt aren't both open

```lean
def one_open : Prop := ∀ (w : Window) (e : App.Event),
  (w.m.menu = none ∨ w.m.prompt = none) → ((w.step e).m.menu = none ∨ (w.step e).m.prompt = none)
```

**Proved**: `Progred.Spec.one_open` (for every atomic event `single e`). Also looked at 34,961 times, 0 failures.

### 3.2 Right, then Left, is where it was

When Right moved the selection, Left moves it back. And the other way.

```lean
/-- Where a selection is: its path and its stage. -/
def place (w : Window) : Option (Path × Stage) := w.m.selection.map fun s => (s.path, s.stage)

def there_back (out back : UInt32) : Prop := ∀ w : Window, quiet w → (place w).isSome →
  (place (w.step (arrow out))).isSome → place (w.step (arrow out)) ≠ place w →
    place ((w.step (arrow out)).step (arrow back)) = place w

def right_left : Prop := there_back Model.keyRight Model.keyLeft
def left_right : Prop := there_back Model.keyLeft Model.keyRight
```

**Looked at** (after fixing finding 3): Right then Left 2,739 times, 0 failures; Left then Right 488 times, 0 failures.

### 3.3 Tab ends

From nothing selected, Tab enough times comes to nothing selected again.

```lean
def tabs (w : Window) : Nat → Window
  | 0 => w
  | n + 1 => (tabs w n).step (.key Model.keyTab true 0)

def tab_ends : Prop := ∀ w : Window, quiet w → w.m.selection = none → ∃ n, 0 < n ∧ (tabs w n).m.selection = none
```

**Looked at** (after fixing bug 1): 800 of 800 runs ended cleanly, 0 failures.

A projection drawing the holes A, B, A exposed a cycle in both
directions. The selection always lands on the first drawing of a field.
`Piece.seek` now counts only that drawing. `Spec.tab_progress` proves
strict movement through a fixed piece for destinations with a selection.
`Piece.seek_nearest` proves agreement with the nearest stop in the flat
list when that stop is the first drawing of its selection. Entry points
that create paths and layouts that change during navigation still need
a whole-window termination argument.

### 3.4 Tab goes through every place it stops at

```lean
/-- The places Tab stops at that a window draws. -/
def stops (w : Window) : List Occ :=
  w.page.pieces.flatMap fun p => p.fitted.occs.filter fun o => Model.isTabStop o.kind

def tab_every : Prop := ∀ (w : Window) (o : Occ), quiet w → w.m.selection = none → o ∈ stops w → o.kind ≠ .entryPoint →
  ∃ n sel, (tabs w n).m.selection = some sel ∧ sel.path = o.path
```

**Looked at** 800 of 800 runs, 0 failures.

### 3.5 Tab, then Shift+Tab, is where it was

Of a place that's still drawn once the selection has left it. The hole a
delete leaves is only there while it's selected, so Tab from it can't come
back (43 of 43 times, as expected).

```lean
def tab_back : Prop := ∀ (w : Window) (sel : Selection), quiet w → w.m.selection = some sel →
  (∃ o ∈ stops (w.step (.key Model.keyTab true 0)), o.path = sel.path) →
    place ((w.step (.key Model.keyTab true 0)).step (.key Model.keyTab true 1)) = place w
```

**Looked at** 1,484 times, 0 failures.

### 3.6 A press selects what's under it

```lean
def press_selects : Prop := ∀ (w : Window) (x y : Float) (at_ : Point) (piece : Piece) (o : Occ) (sel : Selection),
  quiet w → (w.laid.targetAt (App.pointAt x y)) = none →
  w.presented.pieceAt (App.pointAt x y - w.origin) = some (at_, piece) →
  occAt piece (App.pointAt x y - w.origin - at_) = some o → o.kind ≠ .entryPoint → Model.selectionOf o = some sel →
    (w.step (.press x y 0 true 1 0)).m.selection.map (·.path) = some sel.path

def press_nothing : Prop := ∀ (w : Window) (x y : Float),
  quiet w → (w.laid.targetAt (App.pointAt x y)) = none →
  ((w.presented.pieceAt (App.pointAt x y - w.origin)).bind fun (at_, piece) =>
    occAt piece (App.pointAt x y - w.origin - at_)) = none →
    (w.step (.press x y 0 true 1 0)).m.selection = none
```

**Proved (3.6 and 3.6b)**: `Progred.Spec.press_selects` (for presses on a non-entryPoint occurrence in the active pane whose resulting selection is drawn) and `Progred.Spec.press_nothing` (for presses on nothing in the active pane). Also looked at: a press on something 72 times, on nothing 610 times, 0 failures.

`Progred.Spec.whitespace` starts with the geometry. If a point misses
all pointer targets, enclosing occurrences cannot claim it. The outline of
a whole record can surround many gaps. Its braces select the record.
`Progred.Spec.hover_selects` connects the preview to the path selected by
an ordinary click when the resulting selection is drawn. For example,
hovering either the name or colon of a field previews its value or hole.
`Progred.Spec.caption_no_target` checks that a projection's `words` and
`faint` give the pointer no target even inside a selectable value.
Linked graphics use their own hover and command-click rules.

### 3.7 Escape, four times, leaves everything

```lean
def escape_leaves : Prop := ∀ w : Window,
  let left := (List.replicate 4 (arrow Model.keyEscape)).foldl Window.step w
  left.m.selection = none ∧ left.m.menu = none ∧ left.m.prompt = none
```

**Proved**: `Progred.Spec.escape_leaves` (unconditionally, for every `w : Window`). Also looked at 800 times, 0 failures.

### 3.8 The scroll is within the page

```lean
def scroll_within : Prop := ∀ (w : Window) (e : App.Event),
  w.scroll = w.within w.page w.scroll → (w.step e).scroll = (w.step e).within (w.step e).page (w.step e).scroll
```

**Proved**: `Progred.Spec.scroll_within`. Also looked at 34,961 times, 0 failures.

### 3.9 After a key, the selection shows

`play_grounded` says the selection is drawn in the page. This says it's in
the part of the page the window shows, when it's small enough to be.
Use its position after the panes move. Its original place on the page
may be far above the window while the field is still in view.

```lean
def shows (w : Window) : Prop := ∀ at_ room, w.presented.selectedRoom = some (at_, room) →
  let top : Offset := (w.margin : Offset) + at_.y - room.ascent
  let bottom : Offset := (w.margin : Offset) + at_.y + room.descent
  let view : Offset := ((w.height - w.bar : Pixels) : Offset)
  (bottom - top).count + 2 * ((w.d.px 8 : Pixels) : Offset).count ≤ view.count →
    w.scroll.count ≤ top.count ∧ bottom.count ≤ w.scroll.count + view.count

def key_shows : Prop := ∀ (w : Window) (code mods : UInt32),
  quiet w → quiet (w.step (.key code true mods)) → shows (w.step (.key code true mods))
```

**Proved** by `Progred.Spec.key_shows` and, for text input,
`Progred.Spec.text_shows`. The original check, before pinning, ran
7,993 times with no failures. `Page.presented_room` proves that pinning
leaves the selection alone or moves it down without passing the bottom
edge. `Progred.Spec.reveal_stays` proves that revealing a fully visible
pinned selection keeps a scroll position that's still within the page.

## 4. The clipboard

An event that copies or pastes goes through the world outside
(`Outside.edits`, in `IO`), so no law of `Window.step` can say what the
clipboard gets or gives. These are of the model's two halves: what's put
on the clipboard (`Model.clipping`) and what a text from it does
(`Model.pasted`).

`Protocol.paste_plain`, `Protocol.paste_structure` and `Protocol.paste_invalid`
specify which reader the clipboard tag selects and what happens if a
structural copy is damaged. `GidText.write_no_null` ensures a serialized
document survives a NUL-terminated text channel.

### 4.1 What's copied reads back

```lean
def copied_reads : Prop := ∀ (m : Model) (sel : Selection) (v : Value) (others : List (String × CellId)),
  m.selection = some sel → m.at? sel.path = some v →
    ∃ text, Model.clipping m = some text ∧ (GidText.load others text).map (·.root) = .ok (some v)
```

**Proved**: `Progred.Spec.copied_reads` (and `Progred.Spec.clipping_roundTrip`).

### 4.2 A value pasted in an empty place is there

```lean
def pasted_value : Prop := ∀ (m : Model) (sel : Selection) (text : String) (clip : Document) (v : Value),
  m.selection = some sel → sel.editing = none → sel.stage = .pending → clip.root = some v →
  (m.doc.set sel.path v).isSome →
    (Model.pasted m text (some clip)).at? sel.path = some v
```

**Proved**: `Progred.Spec.pasted_value` (with `m.doc.writable m.library sel.path = true` and `Laws.AcyclicAt m.doc sel.path`). Also looked at 654 times as events through a clipboard, 0 failures.

### 4.3 Cut, then paste, gives the document back

[Progred.Spec.cut_then_paste_restores](../Progred/Spec.lean#L721)
starts with a writable, non-cyclic inner value selected outside text editing.
It proves that Cut copies valid GID text and deletes exactly that value.
When the layout draws the pending place, Cut selects it and immediate Paste
restores the exact document. Otherwise Cut clears the selection and Paste
leaves the document as it was after Cut. Neither path can replace a parent.

The earlier run passed 620 of 630 value cases. Besides the Raw fields in
that run, [targeted replays](rust-review/history.md#how-far-it-reaches)
exposed ordinary fields in all three presets. The [regression test](../Spike/Play.lean#L420)
checks the path and full document in all 36 cases, including text and
number carets. The restoration law assumes delivery of the copied data.

[Spec.history_hole](../Progred/Spec.lean#L745) covers the pending place
that Undo or Redo can bring back. If it is visible, the selection stays
there. Otherwise the selection clears. The same 36 cases exercise Paste
after undoing a paste and after redoing a cut. For list values the test
also types a replacement, undoes it and pastes the original.

[Spec.copy_refused](../Progred/Spec.lean#L714) covers the other case.
When the host refuses a copy, the input leaves the entire prior window
intact. This includes the document, selection, undo and redo stacks,
prompts and queries. [Batch tests](../Spike/Play.lean#L399) force refusal
for each kind of Cut. The host reports whether the clipboard accepted
the write. The editor cannot guarantee later clipboard ownership.

In the earlier text runs, all 64 line selections passed. Of 28 query
selections, 20 failed before the fix in finding 6.

`Spec.paste_empty` covers an empty system clipboard, including in a path
prompt. `Spec.paste_same_text` covers pasting a text selection over itself.
The saved state and both undo and redo stacks survive.

### 4.4 A copied line, pasted in a line, puts its text there

```lean
def pasted_line : Prop := ∀ (m : Model) (sel : Selection) (caret : Nat) (rested : Bool) (text : String)
    (clip : Document) (v : Value) (s : String),
  m.selection = some sel → sel.editing = some (.line caret caret rested) →
  clip.root = some v → Model.lineOf v = some s → (∀ c ∈ s.toList, c ≠ '\n' ∧ c ≠ '\r') →
    let made := Model.pasted m text (some clip)
    (made.selection.bind fun now => now.editing.map (made.typedIn now)) =
      some ((m.typedIn sel (.line caret caret rested)).put s)
```

**Proved** (after fixing bug 2): `Progred.Spec.pasted_line`.

## 5. Files and bundled examples

`Progred/Outside.lean` is now split into a pure request/answer protocol
(`Progred/Protocol.lean`) and a thin `IO` runner (`Outside.syncPass`, shared
by `Outside.edits` and `Outside.editsAsync`). All core file laws are proved
in `Progred/Protocol.lean` and re-exported in `Progred/Spec.lean`:

| law | says |
| --- | --- |
| `Spec.position_import` | every element of an unnumbered list receives an increasing key and survives in order |
| `Spec.duplicate_binder`, `GidText.one_root`, `GidText.no_trailing` | duplicate binder names, a second root and tokens after the document are rejected |
| `GidText.load_write` | a document written as text, and read, is that document |
| `Spec.save_snapshot` | the bytes sent to the file load as exactly the document marked clean on success, after any paste in the same batch |
| `Spec.save_then_open_doc` | saving via `Protocol.savePayload` and opening via `Protocol.openText` gives the exact same document, clears `dirty`, `prompt`, and `openAsked`, and records the file path |
| `Spec.save_ok_clears_dirty` | a successful save preserves `doc`, clears `dirty`, `prompt`, and `saveAsked`, and updates `file` |
| `Spec.save_err_keeps_dirty` | a failed save leaves `doc`, `dirty`, and `file` unchanged, clears `saveAsked`, and shows the error prompt |
| `Spec.open_err_keeps_doc` | a failed open leaves `doc`, `dirty`, `file`, `undo`, and `redo` untouched, clears `openAsked`, and shows the error prompt |

The Examples menu uses the same discard prompt as New and Open.
`Spec.example_clean` and `Spec.example_dirty` cover the request, including
cancelling and confirming with unsaved work. `Spec.example_copy` says the
parsed document starts clean with no file or history, in its normal presentation,
and Save asks for a path. `Spec.example_error` says a parse failure only
clears the request. The default build also parses each example in the menu.

The save laws describe the request and the answer. Whether the file
system writes those bytes is an assumption. `Spike/integrity.sh` tests
that boundary with a file-size limit and injected sync and rename
failures. The in-memory runner also checks a simultaneous paste and save,
and a save followed by another edit within one batch.

## 6. The view (refinement laws)

These equalities compare the incremental computation with its reference.

| law | says |
| --- | --- |
| `Editor.emitted_all` | the edits a model says it made, run on the model before, give it |
| `Boxed.paged_ok`, `Boxed.paged_pieces` | the page kept between events is the page laid out from nothing |
| `Derived.lookup_eq`, `Derived.target_fold` | indexed lookup and explicitly opened values follow document, extra library, built-in precedence |
| `Boxed.own_shape`, `Spec.projected_page` | giving every form unrestricted lookup yields the same forms and page as restricting each node to its keys |
| `Boxed.parts_ok`, `Rows.edits_ok` | the parts the screen keeps, moved by the edits, are the parts of the new page |
| `Window.play_frame` | after any events, the edits sent to the screen make the scene of the window |

The width laws for `hug`, `evaluation`, `lambda`, `let_` and `braced` now
refer to the actual constructors. They compare the stops and slots at
the outer choice. `Spec.choose_stopMarks_eq` assumes matching alternatives
recursively. The field preservation laws below allow different orders
and different sets of explicit parts.

### Menus and prompts in small windows

`Boxed.menu_choice_visible` bounds the keyboard choice within its page.
`Boxed.menu_choice_kept` follows that choice into the displayed list
with the same command and index the pointer uses. `Window.kept_visible`
bounds horizontal placement even for anchors outside the window.
`Window.prompt_visible` bounds the top and bottom of a prompt.
The placement laws assume the card can fit. The replay checks the actual
rooms and clicks at multiple sizes and densities.

### Starting a document

`Spec.start_offers` gives the order in an empty projected document
before typing. `Spec.start_return` checks that Return takes Notebook.
When only the entry hole is drawn, leaving it clears the selection
(`Spec.leave_empty_notebook`). `Spec.library_start` connects the library lookup
to the offer. `Spec.template_taken` says which document taking the
offer makes, that it adds exactly one step to the history, and that
undo restores the previous document.

`Spec.root_search` keeps matching constructors, kinds, named cells and
templates available when typing an unquoted name. `Spec.exact_offers_first`
puts every exact match ahead of partial matches in the name search.
Literal readings and the fallback to creating a new cell are separate.

```sh
.lake/build/bin/progred_play '<tab>' 'not' '<esc>' '<tab> draw <enter>' '<tab>'
```

### Panes in a projection

`Spec.pane_stops` gives the same order of stops in the two arrangements.
`Spec.pane_position` bounds the movement by the free space in the row.
`Spec.pane_pinned` checks where the body mark lands while pinned.
`Spec.pane_marks` connects the moved boxes to the chosen layout's marks
and checks the measures used to find them. `Spec.press_selects` and
`Spec.press_nothing` now ask about the page with those marks in place.
`Spec.reveal_across` covers a selection that fits horizontally within
the full window and lies within the page width.

Try scrolling the program, then jumping from a blossom to its radius.
Resize to see the stacked arrangement and return to the wide one.

```sh
.lake/build/bin/progred_play '<c-6> %960 %1280,900' '<wheel-down> <wheel-down> <wheel-down> <wheel-down> <wheel-down> <wheel-down> @c:210,555' '%800,900' '%1280,900'
```

### Adding a field to a projected record

`Spec.controlReturn_field` says that Ctrl+Return on a writable record
opens an empty label without changing the document, provided the view
draws that prompt. `Spec.custom_projection` connects a document's layout
to the form that adds its other fields. `Spec.projected_fields` describes
the stops of that form. The projection comes first. Every stored label
except `isa` and those the projection covers follows once with its
original child slot. `Derived.ordered_perm` keeps even same-named fields
distinct. A new label or a pending field comes last. A pending field
already covered by the projection gets no second hole.

When one branch of an `either` leaves out a field named by another,
the first gets the field in braces before fitting. `Spec.custom_field_visible`
follows a stored field through nested choices and `Box.choose`. Any
stop present in the child at all widths survives in the result. This
allows the author to reorder or repeat parts.

`Spec.notebook_fields` locates the root notebook's other stored fields
in the last part, beside the entry control. `ProjectionFields.notebook`
preserves their stops through fitting. `Spec.notebook_field_edit` limits
writes under such a field to the last part. `Entries.fields_after_entry`
keeps those fields unchanged on writes inside the entries.

```sh
.lake/build/bin/progred_play examples/projections.gid '<right> <c-enter>' 'note <enter>' '"hello <enter>' '<c-2>' '<c-1>' '<c-z>' '<c-s-z>'
```

The first fraction keeps its numerator and denominator. Its new note
is editable in both views, disappears on undo and returns on redo.

## 7. Evaluation

`Spec.evaluation_reuse` proves the `Cached` derivative for any fixed
function of the full Lean commands and term. Reuse compares syntax,
including source positions, and keeps the raw answer. Paths and names
in diagnostics are resolved against the current document. The proof
assumes a fixed environment and deterministic runtime.

`Spec.diagnostic_complete` proves that joining the diagnostic form's
hard lines recovers the exact message supplied to it.
`Breaks.linePieces_complete` preserves the characters across ICU breaks.
`Spec.wrapped_line` proves that the rows retain the measured pieces in
order and fit the allotted width whenever each piece does. The replay
checks the drawn text across resizing, split panes and density changes.
It checks the horizontal scroll limit at the width of a long token and
one pixel below it, and that fixing the argument clears the message.
`Spec.diagnostic_press` proves that clicking a linked diagnostic selects
and reveals its target and preserves the document, Undo and Redo.
The replay checks two identical calls and a message with no source.

For the single worker, a queued model or an edit awaiting dispatch makes
a completion obsolete. `Spec.superseded_eval` rejects the whole reply.
`Spec.current_eval` proves that a current reply supplies all results,
layouts and errors together. These laws govern delivery. They leave task
scheduling and the behavior of code run by Lean outside the proof.

## Checks against the candidate laws

In `progred_play examples/tour.gid fuzz 300 7 candidates`, all 300
walks passed the page, scene and undo checks. Three stronger proposed
laws still have counterexamples. Returning to a stop that disappeared
failed 14 of 14 times, restoring an arbitrary cut value failed 19 of
386 times, and restoring query text failed 10 of 13 times. The cut-and-paste
law has since been strengthened as described in §4.3.

After the Cut fixes, a repeat of the command above passed all 300
standard walks. The stronger candidate that immediate Paste always
restores a cut value failed 4 of 309 times. Replaying the clipboard
cases after the history fix found the same four exceptions, twice each
on seeds 75 and 145. Each Cut removed a focused value and cleared the
selection. Paste did nothing and one Undo restored the exact document.
All 19 line and 4 query text trials passed in the candidate run.

The same candidate run found three Tab walks that reached the test's
400-step limit (the first had 572 stops), twelve attempts to return to
a stop that had disappeared, and one click where the selected path
differed from the hover path (seed 196). That click opened an entry
picker. Check the insertion anchor as well as the new entry's path
before drawing conclusions about its hit target.

## Status of the top picks

1. **1.1 Every event is accounted for** (plus 1.1b, 1.2, 1.3, 1.4, 1.5 core write protection, 1.7) — **Proved** in `Progred/Spec.lean`.
2. **3.1 The selection fits the document** — finding 3 fixed (0 failures across 800 runs); `one_open` (3.1e), `press_selects` (3.6), `press_nothing` (3.6b), `escape_leaves` (3.7), `scroll_within` (3.8), `key_shows` (3.9), and `text_shows` **Proved** in `Progred/Spec.lean`.
3. **3.3 and 3.4, Tab ends and goes everywhere** — A fixed piece has a progress law. Termination and coverage across changing pages remain open.
4. **4.1, 4.2, 4.3, 4.4 (clipboard)** — bug 2 fixed; `copied_reads`, `pasted_value`, `cut_then_paste_restores`, and `pasted_line` all **Proved** in `Progred/Spec.lean`.
5. **The split of the world outside** (section 5) — **Done** (`Progred/Protocol.lean` + thin `Outside.syncPass` runner); `save_then_open_doc`, `save_ok_clears_dirty`, `save_err_keeps_dirty`, `open_err_keeps_doc`, and `cut_then_paste_restores` all **Proved** in `Progred/Spec.lean`.
6. **Direct manipulation & live 2D drawings** — `scrub_drag_single_undo` (an entire 2D number scrub drag collapses to 1 undo step), `link_press_selects` (`Ctrl/Cmd`-click on a linked drawing shape selects and reveals its source without mutating `doc`), `drawing_link_at` (the last linked shape hit by the pointer wins), `drawing_link_overlap` (a thin diagonal branch leaves the blossom in the corner of its bounding box reachable), and `drawing_box_stops` (drawings and their links introduce zero Tab/arrow stops) all **Proved** in `Progred/Spec.lean`.
