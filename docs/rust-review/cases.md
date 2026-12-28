# Behaviors to exercise

[Priorities and file index](README.md)

I ran the list, focus and trajectory probes against Lean at `3d9cf43`. The other cases are proposed acceptance tests. Rust references point to the implementation and, where useful, a test that captures the intended behavior.

## Current checks

* The [follow-up review](decisions.md) links the [editor tests](../../Spike/Play.lean) for operator search, shadowed definitions, list insertion previews, numeric subscripts and duplicate identities in files. The follow-up covers [clipboard conflicts](decisions.md#clipboard-conflicts), [scrub motion](decisions.md#scrub-motion) and [fold history](decisions.md#fold-history).
* [Position](../../Progred/Position.lean), [Gid](../../Progred/Gid.lean) and [Spec](../../Progred/Spec.lean) prove strict allocation, preservation of values during construction and import, and insertion without displacing an existing key. [Storage tests](../../Spike/Play.lean) cover the old boundary through 70,000 elements and a save followed by typing in the same frame.
* [File tests](../../Spike/integrity.sh) exercise a short write, failed file sync, failed rename and failed directory sync. [Window tests](../../Spike/window.sh) check the system clipboard and compare pixels across edits.
* [Navigation](../../Spike/Walk.lean) checks both Tab directions and arrow exits on all five examples in All, Plain and Raw at 360, 640 and 1100 pixels. [Editor tests](../../Spike/Play.lean) also cover a lost release during a scrub, wheel input over offers, composition in a document and prompts, a projected record's extra label at four widths, library shadowing, superseded errors and a successful retry. A real input method still needs a desktop check.
* A nested custom choice now exercises a field omitted by the narrow layout. The test clicks its fallback label, edits, resizes and undoes. Root notebooks keep extra fields with the entry control and exercise edits to both. The original review cases below describe the earlier versions and include follow-up work.

## Checks from the second pass

These checks used Lean at `4f52616`. See the [review decisions](decisions.md#review-counts) for what changed and what can wait.

### Reading a type error

```sh
.lake/build/bin/progred_play '<tab> <enter> = <tab> not <tab> "no <enter>' '%360,420'
```

**Fixed in the Lean editor.** The original display stopped at `Application type mismatch: The argument "no"`. The [evaluation result](../../Progred/Outside.lean#L54-L63) contained both the actual and expected types. The editor now shows the whole message. Try `sqrt` in place of `not` to see the expected type change from `Bool` to `Float`.

[checkDiagnostics](../../Spike/Play.lean#L962) checks the message across resize, split panes and density changes, then checks that correcting the argument clears it. [Spec.diagnostic_complete](../../Progred/Spec.lean#L1567) covers the text of the diagnostic form. The [source link](decisions.md#error-navigation) uses the node Lean reported. Hover over the second of two identical errors, then click. Only the second argument should be selected. The replay also checks that the same text without a mapped source has no link.

### Creating an import

**Lean-only follow-up.** Rust [defers external imports](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/docs/deferred.md#L154-L164). Lean already loads files. Offer the real field at the root, verify the imported cell's origin after reopening, and show a missing or malformed file's path and error in the browser while leaving other imports usable.

```sh
dir=$(mktemp -d)
play=.lake/build/bin/progred_play
"$play" '<tab> { libraries' '<enter> [ "missing.gid <enter>' ">$dir/book.gid"
"$play" "$dir/book.gid" '<c-l> <tab> missing.gid'
"$play" --lib "$dir/missing.gid" "$dir/book.gid" '<c-l> <tab> missing.gid'
```

**Follow-up.** The first choice is now the built-in `libraries` key.
A root notebook can add it even before it has any other extra fields.
[The editor test](../../Spike/Play.lean) writes a library and a second
file with a relative import, reopens them and checks the projected fields
and evaluation. An unreadable import still reports to stderr.

At review time the first command offered `new libraries (label)`. Inspect the saved binder and compare it to [Kinds.libraries](../../Progred/Kinds.lean#L64). The two IDs differed. [Label completion](../../Progred/Editing.lean#L566-L583) offered no built-in match here, so [libraryPaths](../../Progred/Kinds.lean#L161-L164) saw no import on reopen. The explicit flag does try the file. Its error goes to stderr and the browser shows zero results.

For precedence, create a file with a named cell, copy it and change just the name in the copy, preserving the ID. Supply both files with repeated `--lib` flags, then try the same order in a root list keyed by `Kinds.libraries`. In both trials the browser showed the later file's name and origin. [loadLibraries](../../Progred/Outside.lean#L254-L267) prepends each file. [lookup_eq](../../Progred/Derived/Links.lean#L51) describes the merged order. The command-line group precedes the document's imports, as [open_libraries](../../Progred/Spec.lean#L1288-L1295) requires.

### Checking composed text

The [composition test](../../Spike/Play.lean#L551-L562) checks preview, cancellation, commit and undo. Shaping `日本` with HarfBuzz returned glyph IDs `0 0` for each of `assets/NotoSans-Regular.ttf` and `assets/NotoSansMono-Regular.ttf`. [Native text](../../native/text.c#L203-L214) tries those two fonts. This is a glyph check, independent of whether a desktop input method delivers the events.

Extend the [Rust glyph check](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/tests/fonts.rs#L1-L59) to the text in this test. Check glyph IDs as well as advances. A missing glyph can occupy space.

### Editing a list

```sh
dir=$(mktemp -d)
.lake/build/bin/progred_play '<tab> [ 1 <enter> <enter> 3 <enter>' ">$dir/before.gid" \
  '<s-enter> 2 <enter>' ">$dir/during.gid" '<c-x> <back>' ">$dir/after.gid" \
  '<c-z>' '<c-s-z>'
cmp "$dir/before.gid" "$dir/after.gid"
```

The middle entry got position `0xa0`. The neighbors kept `0x80` and `0xc0`. After cutting the inserted entry and removing its hole, the files matched byte for byte. Undo restored the middle entry and Redo removed it again. This exercises one stored-list edit. [Computed slices](decisions.md#list-operations) are a separate feature.

## List positions

**Reproduced.** [Position.spread](../../Progred/Gid.lean#L127-L135) scales into 65,536 slots regardless of length. [Value.listOf](../../Progred/Gid.lean#L705-L708) gives the resulting pairs to an ordered map. This is a silent loss **during construction**. A later save and reload can faithfully preserve that already-shortened document.

Input length | First position | Adjacent equal positions | Resulting length
---:|---|---:|---:
65,535 | `[0, 1]` | 0 | 65,535
65,536 | `[0]` | 0 | 65,536
65,537 | `[0]` | 1 | 65,536
70,000 | `[0]` | 4,464 | 65,536

The first zero-ending key appears one step before the first duplicate. A hand-written list without positions also uses this allocator in [GidText](../../Progred/GidText/Syntax.lean#L133-L140). Its [reader](../../Progred/GidText/Values.lean#L32-L45) rejects repeated positions. The failure mode for that reader is distinct from silent loss during bulk construction.

```lean
import Progred.Gid
open Progred

def count (n : Nat) : Nat :=
  match Value.listOf (List.replicate n (.blob [])) with
  | .list xs => xs.size
  | _ => 0

#eval [65535, 65536, 65537, 70000].map count
```

Rust [chooses the number of digits from the length](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/gid/src/position.rs#L49-L73) and [tests gap insertion and growth](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/gid/src/tests/position.rs#L26-L130). Preserve valid existing keys, including leading zeros. Require strictly increasing canonical positions for each requested count. Check that constructing a list and reading back its values gives exactly the input, including duplicates. Check appending, prepending, inserting in a narrow gap and writing and reopening the result. Keep this change separate from Rust’s [last duplicate wins](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/gid/src/entries.rs#L110-L121) policy and [position-insensitive equality](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/gid/src/list.rs#L22-L41).

## Focus loss

**Reproduced with model events.** In the 1000 × 720, density-one IoP fixture, press Ctrl + primary at `(849,485)` on the sky divisor. Send `.focus false`, then `.focus true`, then `.move 889 485`. No second press or intervening release. The scrub was still active, the divisor changed from 98 to 117.6 and the document became dirty.

[SDL](../../native/screen.c#L710-L716) reports focus changes. [Window.respond](../../Progred/Window.lean#L594-L619) distinguishes departure, and [unasked](../../Progred/Window.lean#L538-L549) ends drags on release. Loss of focus can steal that release. Rust [flushes pending input and cancels the press](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/input.rs#L196-L225) and [checks that the next motion is unpressed](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/tests/shell_tests/focus.rs#L76-L99).

* Deliver the preceding samples, end the captured gesture and any joined scrub undo run, then prevent a later move from writing until a fresh press. If an edit already landed, a single undo should restore the starting value.
* Exercise text selection, a path prompt, the library query and an active numeric drag. Include focus loss in the same event batch as the last move. A late button-up must be harmless.
* Check [leaving the client area](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/tests/input.rs#L911-L977) separately. Keep a captured drag working outside the visible bounds if the host still delivers it. Do not grant new hover hits outside.
* Rust also [clears selection and invalid drafts](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/tests/shell_tests/focus.rs#L100-L156). Losing the press does not require losing that work. Decide on draft behavior independently.

## Scrub trajectory

**Fixed.** At review time, moving the IoP sky divisor right 40 pixels gave 117.6 and moving straight down changed it to 107.8. A return to the press could leave different undo histories depending on frame boundaries.

The current replay moves right 40, down 24, then left 40 at density one. The divisor goes from 98 to 108, displays 108.0 after moving down and ends at 107.0. Releasing removes the extra decimal place. Verify these movements as three separate events and as one batch. Both have one undo step. A round trip at the original scale also counts as one step once the value changes.

Layer | Rust | Lean today
--- | --- | ---
Collect | [Retain observed samples](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/input.rs#L33-L52) with matching pointer, buttons, modifiers and coordinates. | [App.batches](../../Deui/App.lean#L39-L87) keeps every sample the current SDL event type reports. A different event kind breaks the run.
Dispatch | [Send ordered positions](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/input.rs#L439-L496) to the active gesture. [Filtering](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/ui/puri/src/batch.rs#L1-L29) keeps ordered remainders. | [Outside](../../Progred/Outside.lean#L343-L359) routes typed batches. The [worker path](../../Progred/Outside.lean#L398-L431) also passes the full list.
Interpret | [Track both total and step movement](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/ui/puri/src/drag.rs#L20-L41), [consume every sample](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/libraries/number/scrub.rs#L86-L103), [integrate horizontal movement at the current gain](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/libraries/number.rs#L155-L175). | [Window.scrubMoves](../../Progred/Window.lean#L756) passes every sample to [Scrub.travel](../../Progred/Scrub.lean.gid). The window commits once per batch.
Verify | [Active precision, monotonic movement and unsigned bounds](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/libraries/tests/number/mod.rs#L49-L179) plus [threshold excursions](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/display/widget/tests/gesture.rs#L1-L307). | `scrub_vertical`, `scrub_batches`, `scrub_moves`, `scrub_drag_single_undo` and the [smoke replay](../../Spike/Play.lean#L979) cover motion, batching, undo and bounds.

## File replacement

**Code difference.** [Files.onDisk](../../Progred/Outside.lean#L190-L192) writes to the destination directly. [Save laws](../../Progred/Spec.lean#L590-L627) constrain the editor after the answer. They cannot restore bytes truncated before a failed write. Rust [writes a unique sibling, syncs and renames](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/text_store.rs#L34-L63) and [checks cleanup and reopening](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/tests/text_store.rs#L1-L40).

* In a temporary directory, keep an unrelated sibling with a plausible temporary name. Save over an existing valid document. Reopen and compare both identity and positions.
* Inject write and rename failure separately. On a failure before replacement, the old file must still open, the unrelated sibling must be untouched, the editor must remain dirty and only the temporary file created for this save may be removed.
* Decide what to report on a directory sync error **after** replacement. The new contents can already be visible. Check permissions and symlink behavior before adopting the Rust mechanism unchanged.

## Navigation sweep

The strongest reusable Rust technique is the [walk of actual stops](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/tests/navigate/dead_ends.rs#L52-L115) paired with [comparison of neighboring selections](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/tests/navigate/own_marks.rs#L53-L96). [tabsVisit](../../Spike/Play.lean#L319-L343) already checks a forward walk against drawn places. [tab_progress](../../Progred/Spec.lean#L129-L144) and grounding do not alone guarantee reversibility, escape or visually distinct stops.

1. Start from the kept page at both sides of the pane breakpoint. Cover a notebook, a custom layout with extra fields, a shared definition drawn twice, a cycle and a folded section. Add a blank-to-reopen walk with the same structures.
2. Select each occurrence using the editor. Read the newly drawn selection, its nearest selected ancestor in a separate run, and direct children. Flag indistinguishable highlights for review. Flag equal rectangles for inspection because some can be intentional.
3. From each non-picker stop with a neighbor, check that some arrow can leave. Let text walk to the appropriate boundary first. Detect repetitions of the same selection, stage and caret instead of relying on Rust’s 24-key limit.
4. Starting with no selection, record Tab stops through termination. Reverse an independent Shift+Tab traversal and compare. Distinguish a disappearing pending slot from a stable hole. Repeat after a resize and after a definition edit.
5. Reuse [geometry-based pointer targeting](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/tests/driver/inspect.rs#L508-L625) for labels, fold handles, list separators and pictures. Probe **inside**, **outside**, **covered** and **clipped** points. On an unchanged frame, click should act on the hovered target. A stationary pointer after scroll or deletion must pick the newly visible target.

## Cards and wheel input

[offersCard](../../Progred/Cards.lean#L87-L112) displays a slice derived from choice and capacity. [wheelAnswer](../../Progred/Window.lean#L561-L583) handles a browser prompt but ordinary offers have no independent wheel offset. Rust [separates choice from scroll](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/display/widget/completion.rs#L52-L130) and [tests manual scroll followed by keyboard reveal](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/display/widget/tests/completion.rs#L291-L506).

* Open more than eight offers over an editable field. Scroll with the pointer inside the card. Keep the choice, move the viewport and leave the document still while the card can scroll. A click selects the displayed entry even after scrolling. Padding cannot activate the covered line.
* Type a different query with fewer matches. Clamp both indices. Check Up, Down and Enter after a window resize forces the card above its anchor. Avoid ghost clicks when the anchor disappears.
* Test alternating signed wheel deltas at the first and last row. [Clamp the stored offset first](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/display/widget/scroll.rs#L40-L70). For a nested scroll region, pass only the unconsumed part to its parent, retaining sample order and units. A modal prompt should continue shielding the document. [Clip crossings](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/ui/puri/src/tests/scroll.rs#L1-L82) can split a run. Summing deltas loses information.

## Clipboard and composition

Rust [distinguishes private structural data, plain text and a picture](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/clipboard.rs#L91-L183) and [gives selected text first refusal](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/ui/puri/src/edit.rs#L343-L379). Lean [serializes a reachable subgraph](../../Progred/Editing.lean#L1048-L1055) and [infers structure by parsing text](../../Progred/Outside.lean#L267-L289). These are separate decisions.

* Paste identical bytes as ordinary text and as a tagged structure. Use a text line, empty picker, structural selection and filename prompt. Check selected-text cut, a whole value cut, malformed tagged data, and a list with noncanonical spacing between valid positions.
* Preserve [cut and paste restoration](../../Progred/Spec.lean#L565-L588) while deciding what an external plain-text GID import means. Test a link whose definition is absent and one whose identity already has a different local definition.
* Rust [separates preedit from commit](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/ui/puri/src/edit.rs#L476-L501) and [tests composition over selection](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/ui/puri/src/tests/edit.rs#L945-L996). SDL currently forwards [committed text](../../native/screen.c#L691-L702). Test successive preedits, cancellation, a single commit replacing a selection, and focus loss. Reuse Field in prompts and document controls. Keep the IME candidate rectangle with the scrolled, clipped caret. Do not dispatch shortcuts for composing keys.

## Projection and worker boundaries

* [Omitted fields](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/display/structure.rs#L435-L488) and [a changing or self-referential view](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/tests/projection/frame/defs.rs#L12-L63) belong in the same fixture. Each width must leave the stored value reachable, show each claimed field only where intended and keep a way to add another. Include a root notebook with extra fields and a failing layout. Check Raw as a recovery path.
* [Negative lookups and shadowing](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/computations/tests/memo.rs#L57-L159) matter even if an expression itself is unchanged. Supply the missing definition, reverse library order, override it in the document, remove the override and change an unrelated definition. Compare the visible result with a fresh pass and count which requests ran. Keep [Evaluation](../../Progred/Evaluation.lean) and the proof-backed page cache as the boundaries.
* [Control the worker order](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/incremental/src/tests/background.rs#L685-L784). Start A, edit to B then C before A completes, and release A after the edit. Neither its first nor its final answer can install as current. Check a failure followed by a pending repair, closing or replacing the document, and the case where there are no further input events. A previous valid picture can stay visible. Mark a previous failure as stale or hide it until the next result.
* The [CAM release test](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/libraries/toolpath/tests/refined.rs#L186-L219) distinguishes preparation from final rendering. Adapt the scheduling test with a drawing layer. On IoP, editing sky should leave tree and mountain evaluation reusable. Measure the separate cost of rebuilding all canvas shapes and hit regions when a new layer arrives. [The port notes](../progred-port.md) record this remaining cost.
* For future controls, [declining after a staged write](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/tests/site.rs#L230-L287) should leave no partial operation. Bind the handler to the writable occurrence, including the correct occurrence when a definition is drawn twice. A computed picture alone does not grant write access.

## Pane ownership

Use [duplicated views, reconciliation and minimum sizes](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/tests/workspace.rs#L145-L292) and [opening, closing and deleted targets](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/tests/workspace.rs#L293-L530) as design tests. Rust [interprets the root split](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/workspace.rs#L147-L181) and [adds inspection views](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/workspace.rs#L665-L704) separately. Lean already has [open beside and independent folds](../../Progred/Spec.lean#L839-L863).

* A saved layout should reopen from the ordinary graph root. Opening or closing an inspection view must not write to that graph. Keep Raw access to the stored pane value.
* Show the same place twice with different folds, scroll and Back history. Rename its definition, move a sibling, delete the target, undo and close one view. Preserve the surviving view’s owner. Decide what to show instead of an invalid location.
* If dividers are added, distinguish requested proportions from the fit at today’s window size. Shrinking below minimums then expanding must not destroy the requested split. Decide how to persist proportions before introducing a write on every motion.
