# What the Rust history adds

**Update.** [Deletion](../../Progred/Editing.lean#L968) now keeps the exact
pending place when drawn and clears the selection otherwise.
[All 36 cases](../../Spike/Play.lean#L420) now restore the exact document.
[The laws](../laws.md#43-cut-then-paste-gives-the-document-back) cover both
outcomes and the separate case of a clipboard refusing a write.
[Input handling](../../Progred/Outside.lean#L308) now waits for delivery
before committing a Cut.

**Editing follow-up.** [The player](../../Spike/Play.lean) now checks
Return after mouse and keyboard choice, escaping insertions on either
side, directional deletion, Ctrl+A in fields and panes, folding standard
lists and records with Space, and the Ctrl/Cmd preview for number dragging.
[The port notes](../progred-port.md#where-it-stands-against-the-rust-version)
describe the current behavior. Ctrl+Up and Ctrl+Down now set folds,
menus accept Home, End and command shortcuts, and number drags use
the system horizontal cursor. The observations
below describe the reviewed revisions.

At review time, cutting a field and immediately pasting can replace its entire record. A refused clipboard write can also leave the value deleted. These are independent failures. The first occurs with a working clipboard, the second even in a list where the paste target is correct.

I compared [Rust 2e97eef](https://github.com/jbrownson/progred/tree/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7) with [Lean 2b8eea9](https://github.com/jbrownson/lean-deui/tree/2b8eea9bef0f4855a888aca901b170dd58fb39f2). I searched Rust's 2,367 reachable commits for editing decisions and reversals, checked the relevant implementations and tests at that revision, and replayed the Lean cases in memory. I didn't run the Rust application. This is a targeted second pass. Proposed checks below describe behavior to establish, not existing guarantees.

The [original counts](decisions.md#review-counts) answer which **Discuss** and **Present** rows got decisions. [The checker](check.py#L55-L68) checks source coverage and links. It doesn't exercise **Take** recommendations such as [Select All](scenarios.md#L61) or [fold keys](scenarios.md#L86). The follow-up above records the checks added since that review.

## Cut and paste can replace the parent

From the Lean checkout, run `lake build progred_play` once. Each argument below prints the state after that group of keys. These replays use an in-memory clipboard.

```sh
P=.lake/build/bin/progred_play
field='<tab> { other <enter> 42 <enter> <enter> width <enter> [ 1 <enter> <c-u>'
"$P" "$field" '<c-x>' '<c-v>' '<c-z>' '<c-z>'
"$P" "$field" '<back>' '7 <enter>'
```

Action | Document | Selected place
--- | --- | ---
Select the list | `{other: 42, width: [1]}` | `width` value
Cut | `{other: 42}` | The entire record
Paste | `[1]` | Document root
Undo | `{other: 42}` | Record
Undo again | `{other: 42, width: [1]}` | `width` value

Backspace followed by typing `7` and Return also replaces the record. The collateral change happens at the **next edit**. Saving at that point would faithfully persist the wrong document.

[Rust changed deletion to keep the place](https://github.com/jbrownson/progred/commit/4036894ee6e10ed48fe3fcb567c4d5e93454cd5a) because replacing a value used to require finding the empty slot again. [Structural Cut](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/projection.rs#L856-L875) shares [that deletion](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/edit_keys.rs#L33-L78). The [record display](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/display/structure.rs#L456-L472) can draw a missing key while it's pending.

Lean's [record form](../../Progred/Boxed.lean#L239-L254) can also draw that key. But [holeDrawn](../../Progred/Editing.lean#L845-L858) generally recognizes declared places and the name key. An ordinary extra field fails this test. [Deletion](../../Progred/Editing.lean#L970-L979) selects the parent and [paste](../../Progred/Editing.lean#L1109-L1144) writes there. A visible, valid selection can still be the wrong target.

### How far it reaches

I used a temporary driver with [the replay checks](../../Spike/Play.lean#L86-L121) and `Outside.edits`. I compared the document root and all cell bindings before Cut and after Paste, then again after two Undos. Each row covers a number, text and a list in each of All, Plain and Raw.

Selected value | Exact restorations after Paste | After two Undos
--- | ---: | ---:
Ordinary field at the document root | 0/9 | 9/9
Ordinary field in a notebook entry | 0/9 | 9/9
List element | 9/9 | 9/9
Document root | 9/9 | 9/9

All 36 passed the ordinary layout, selection and scene checks. These are controlled cases, not an estimate of frequency. To inspect the same sequences in the stock player, run the following after setting `P` above. The player prints the pages and selection paths. The document equality check was in the temporary driver.

```sh
for start in '<tab> { other <enter> 42 <enter> <enter> width <enter>' \
             '<tab> <enter> { other <enter> 42 <enter> <enter> width <enter>' \
             '<tab> [ 42 <tab>' '<tab>'; do
  for value in '5 <enter>' '"wide <enter>' '[ 1 <enter> <c-u>'; do
    for preset in '' '<c-2>' '<c-3>'; do
      "$P" "$start $value $preset" '<c-x>' '<c-v>' '<c-z> <c-z>'
    done
  done
done
```

[Spec.cut_then_paste_restores](../../Progred/Spec.lean#L715-L728) requires `hhole`, which assumes a hole survives deletion. It also assumes a structural selection outside text editing. The earlier [candidate runs](../laws.md#checks-against-the-candidate-laws) already found counterexamples to a broader claim. The mistake was treating the failures as confined to unusual Raw fields.

**Proposed check.** Start from a writable, acyclic ordinary field drawn in a record. With no text range selected, cutting its value should leave a pending selection at that same key. Derive that from the starting conditions. After successful clipboard delivery, immediate Paste should restore the exact document, including IDs and list positions. Also test Delete followed by replacement, preserving siblings. Exercise text and number carets as well as structural selections. Check focused views and projections that hide the field separately.

## Cut can delete after a failed copy

[Rust's structural handler](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/projection.rs#L856-L875) proceeds to deletion only when [copy](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/edit_keys.rs#L93-L117) reports success, down to the [system clipboard](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/clipboard.rs#L146-L173).

Lean performs the edit when [handling Cut](../../Progred/Editing.lean#L1734-L1745). The [host](../../Progred/Clipboard.lean#L10-L28) reports a clipboard error to the user, then returns normally. [Clipboard.set](../../Progred/Outside.lean#L171-L174) returns `IO Unit`, so [delivery](../../Progred/Outside.lean#L278-L281) has no way to distinguish that outcome from success.

I selected the nested list with `<tab> [ 42 <tab> [ 1 <enter> <c-u>` and supplied this clipboard to `Outside.edits` in the same driver. It models the host returning after reporting a failure.

```lean
let failed : Outside.Clipboard :=
  ⟨fun _ => IO.println "write refused", pure (.plain "old")⟩
```

Cut still deleted the list. Paste read the old clipboard and did not restore the document. This simulated refusal, without touching the desktop clipboard.

**Proposed check.** Require successful delivery before committing the deletion. A refused Cut must preserve the document, selection and both history stacks. Test refusal independently of the paste target. Include text ranges in the Lean checks even though the Rust comparison above covers structural Cut.

## Other basics to take

### Match Return to the highlighted completion

[Rust unified mouse and keyboard choice](https://github.com/jbrownson/progred/commit/461de352644e88d34cf6b50b388a4e887cd689cf). Its [tests](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/display/widget/tests/completion.rs#L608-L653) cover an actual mouse move choosing a row, an arrow taking over under a stationary pointer and Return activating the current row. Drag and touch don't change the choice that way.

```sh
"$P" '<tab> <enter>' '<down> <down> <up>' '<enter>'
"$P" '<tab> <enter> @54,88'
"$P" '<tab> ~55,121' '<enter>'
"$P" '<tab> @55,121'
```

* Done. Down twice then Up highlights **new list** on the first notebook entry. Return and a click on that row both insert `[]`, checked against the actual row in `progred_play smoke`.
* At the empty root, moving to Drawing then pressing Return creates a Notebook. Clicking there creates a Drawing. [Movement](../../Progred/Window.lean#L597-L622) leaves [the chosen row](../../Progred/Cards.lean#L105-L134) alone. Keep one choice and change it on actual input. A redraw under a stationary pointer shouldn't steal keyboard navigation.

Coordinates use the player's default window at the reviewed revision. A regression test should find the rows by their laid-out boxes.

### Fold lists and records consistently

Rust extended folds from Raw to [projected lists](https://github.com/jbrownson/progred/commit/703dbe6a74167fc6e0e61fcb86b48bdc01c34f51), [records using the shared field layout](https://github.com/jbrownson/progred/commit/f89ca763bc0e72f1b9ea965dd6a058c9da00352a) and [named records and sections](https://github.com/jbrownson/progred/commit/eabcdefe26a2d95f7cacd8bcb8cdb1857d796aad). The repeated complaint was that the same kind of container stopped folding when a different projection drew it. [Space toggles and the directional keys set a state](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/display/fold.rs#L147-L176).

```sh
"$P" '<tab> [ 1 <tab> 2 <enter> <c-u>' '<space>' '<enter>' '<c-z>'
"$P" '<tab> { width <enter> 3 <enter> <c-u>' '<space>' '<esc>'
```

Lean [handles Space on cells and projected sections](../../Progred/Editing.lean#L748-L773). On these containers it starts a replacement query containing a space. Return replaces `[1, 2]` with `( = _)`. Escape cancels the query in the second case. Check that Space on a selected container toggles its body, that repeated Ctrl+Up closes and Ctrl+Down opens idempotently, and that all three preserve document and edit history. Keep literal Space in text.

### Return to the right neighbor

```sh
middle='<tab> [ 11 <tab> 22 <tab> 33 <enter> <home> <left>'
"$P" "$middle" '<enter>' '<esc>'
"$P" "$middle" '<c-x>' '<back>'
"$P" "$middle" '<c-x>' '<del>'
```

All three end on `33` in Lean. [Leaving a hole](../../Progred/Editing.lean#L951-L969) prefers the next element. [Rust's tests](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/tests/edit_keys.rs#L25-L83) distinguish the reasons for leaving. Escape cancels insertion back to `22`. After cutting `22`, Backspace goes to `11` and Delete to `33`. [A later fix](https://github.com/jbrownson/progred/commit/dced6ffed6e48c8c0c54968b5a2def9044b16ac6) keeps Backspace inside the container if there's no earlier sibling. These are local navigation rules and need no general selection history.

### Pass commands on when the current control cannot use them

* **Select All.** `"$P" '<tab> <enter> "hello <enter>' '<c-a>' '<c-a>'` leaves the text selected twice. [Rust changed this](https://github.com/jbrownson/progred/commit/991365e5beedd333a4523f1ca4005bb0f75d8a5b) because empty and fully selected text boxes consumed the key without doing anything. [The tests](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/tests/navigate/mod.rs#L64-L147) scope the next selection to the active view root. Use the enclosing selectable view in Lean. Decide the fallback for a notebook with no selectable root before enabling a wider selection in split views.
* **Open menu.** `"$P" '<tab> { xy <enter> 1 <enter>' '<esc> <f10> <end>' '<c-3>' '<esc> <c-3>'` stays on File → New after End. Raw only takes effect after Escape. Compare [Lean's menu keys](../../Progred/Editing.lean#L1773-L1792) with Rust's [Home and End](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/tests/menu.rs#L197-L232) and [shortcut while open](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/tests/menu/interaction_tests.rs#L169-L189). Use Lean's existing command bindings.

### Show which numbers can be dragged

[A newcomer missed dragging altogether](https://github.com/jbrownson/progred/commit/1e8b7f3e8adef4e71057a955858df586e608640e). Rust first dotted the digits, then [used outlines](https://github.com/jbrownson/progred/commit/4597ee668dce87b712951528c82c15bf9c97ece4) because underlines looked like diagnostics, and [included the type tag](https://github.com/jbrownson/progred/commit/6ed279b94458486b24c3e4a7bdf147a39fe8f054). Its [gesture](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/libraries/number/scrub.rs#L50-L106) keeps the horizontal cursor through release. Lean adopted the scrub motion but lacks this modifier-only preview and cursor. Show only numbers where a drag can start. This is a source comparison, without a desktop pointer test.

## Differences worth considering separately

These are choices that depend on Lean's design or host. None needs to block the editing fixes.

Topic | Rust history and present behavior | Lean observation and recommendation
--- | --- | ---
Raw offers | [Restricting Raw's offers](https://github.com/jbrownson/progred/commit/99993386bd360c3659414a0d3ffdb86c624c8971) reduced noise. [Disabling a library's completions alongside its renderer](https://github.com/jbrownson/progred/commit/d85623c3843d8cc16ecf64f20ab9620dc7f0d93c) fixed offers for things the user had turned off. See the [stack tests](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/tests/stack.rs#L59-L74). | `"$P" '<c-3> <tab> not' '<enter>'` can construct a call in Raw. Keep the general picker if Raw only changes presentation. Reconsider if disabling a library becomes an explicit action.
Lambda entry | [Start at the first parameter](https://github.com/jbrownson/progred/commit/b1f7a8ecdb5657ca6ca2784bb0ab3ccdeed99d70) saved a trip back from the body. [The test](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/libraries/tests/grap/mod.rs#L1413-L1445) also checks the offer. | `"$P" '<tab> <enter> = <enter> lambda <enter>'` starts on the name. Tab reaches parameters, where `[` followed by `7 <enter>` can build `(λ [[7]] → _)`. Consider a parameter offer in the projected editor. Keep Lean's language and diagnostics.
Custom layouts | [Flow](https://github.com/jbrownson/progred/commit/15e6129cfd549ba5ce3e156530cdc38ea6c02368) is available to authors as a [layout node](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/libraries/tests/layout/mod.rs#L327) with gaps between items and lines. | [Wrapping diagnostics](../../Progred/Boxed.lean#L40) doesn't expose flow in the document's layout vocabulary. Consider it when editing templates.
Field offers | [A field can compute offers from the record](https://github.com/jbrownson/progred/commit/71e3f972c9671ec4ec65982ae3d0742f06f7c3f8), allowing one field's choices to depend on another. See [definition tests](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/libraries/tests/def.rs#L393). | Lean [reads stored lists](../../Progred/Editing.lean#L261-L272). Keep the simple case until there's a concrete use for dependent choices.
Linux scrolling | [Rust compared travel with Zed](https://github.com/jbrownson/progred/commit/6b55a8234a94fa51fcdb83c1fb05048751c95a08) and adjusted wheel notches and [touchpad distance](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/input.rs#L95-L103) separately. | Lean uses [SDL wheel input](../../native/screen.c#L775) and [a scaled step](../../Progred/Window.lean#L649). Compare real travel on both devices before copying any factor. This is separate from frame time.

## Changes Rust backed out

* [Wrapping the selected value as a left operand](https://github.com/jbrownson/progred/commit/b81bd8fd1f780603302e8b0855bf5ee7fa1ea271) was [reverted](https://github.com/jbrownson/progred/commit/5fba4dbcbfc38a24226ee07f7e8c17632472befc). It hard-coded one library's operand fields. Rust also [removed typing an operator after a number](https://github.com/jbrownson/progred/commit/c379d9dbfe969cb577e27fc3633409ea19d592a4) because which operation the key should mean depends on type. Keep the useful goal of wrapping an expression without retyping it. Avoid guessing an overload.
* [Initial selection of an empty root was reverted](https://github.com/jbrownson/progred/commit/0b956a8853ee78fad4f5dcddc5ee1b7313b5fb86) because switching windows cleared it. Lean has different focus behavior. A special completion list at an empty root is independent of initial selection.
* [New Kind from Selection was removed](https://github.com/jbrownson/progred/commit/cb972d998c77f11f4c5af7febebef2b8879e27e6) because guessing a definition from one example also changed its presentation and opened a pane. Prefer explicit definition editing.
