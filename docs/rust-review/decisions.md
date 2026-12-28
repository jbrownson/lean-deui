# What to bring over from Rust

**Open basics from the [second pass](history.md)** include conflicting
completion inputs and navigation that loses the user's place. The counts below track the
original decision list only. They do not measure behavior coverage.

## Review counts

The [source tables](README.md#source-map) retain the original classification. Several Rust ranges can describe one topic. Of the original 22 deferred topics, one has been adopted and 21 can wait.

Count | Basics | Adopted | Keep | Decide | Defer
--- | ---: | ---: | ---: | ---: | ---:
Topics | 0 | 7 | 28 | 0 | 21
Discuss rows | 0 | 13 | 46 | 0 | 82
Present rows | 0 | 3 | 76 | 0 | 0

**Basics** are unfinished parts of existing editor workflows. **Adopted** means the review led to an implementation change or a regression test. **Keep** means retain the existing behavior, including deliberate differences. **Decide** needs a product choice now. **[Defer](#defer)** covers optional additions and work that needs evidence of a problem. The [laws](../../Progred/Spec.lean) and [replays](../../Spike/Play.lean) cover narrower claims than the topic headings.

## Adopted

### Error navigation

The [Rust tests](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/libraries/tests/presentation/rendered.rs#L61-L172) show a missing argument filled directly from an error. The hole in the error and the one in the program share a location.

Lean adopts the source link. Hover over a mapped evaluation error to preview the value and click to select it in the document. The message itself stays read-only. [The replay](cases.md#reading-a-type-error) checks that identical calls lead to their own arguments. The [diagnostic wrapping](../progred-port.md#where-it-stands-against-the-rust-version) is a separate Lean editor choice.

### Scrub motion

[Scrub.advance](../../Progred/Scrub.lean.gid) follows Rust's threshold, precision and directional rounding. The starting value fixes the scale. Each horizontal movement uses the sensitivity at that sample. Pure vertical motion can change the displayed precision without a write. Preserve fractional movement across frames and process the full path before one commit.

In the [sky divisor replay](cases.md#scrub-trajectory), drag right 40, down 24, then left 40. The value goes from 98 to 108, stays at 108, then ends at 107. Undo restores 98. The old return-to-column law has been replaced by `scrub_vertical` and `scrub_batches`. The [editor tests](../../Spike/Play.lean#L979) cover those numbers, reversal, density, unsigned bounds, redraw and undo.

### Operator search

Try Ctrl+L then `*`, `×`, `<=`, `==` or `->`. The browser and expression picker now use the same [operator lookup](../../Progred/Editing.lean#L468). A literal name still wins. The browser ranks the alias before fuzzy matches. A leading `=` in a notebook can still start an evaluation. [checkSearch](../../Spike/Play.lean#L693) follows the browser result and checks the inserted function's identity.

### Library precedence

Resolve by ID before asking whether a cell is a kind, a function or an ordinary value. [lookup_eq](../../Progred/Derived/Links.lean) takes the document definition, then the first match in the merged library. [File loading order](cases.md#creating-an-import) determines which import that is. A local replacement for multiply no longer leaves a phantom built-in call or `*` shortcut. A plain cell replacing `Nat` no longer appears as a type. Two IDs named alike remain separate choices. [checkSearch](../../Spike/Play.lean#L693) covers these cases.

### Insertion gaps

Hovering a blank strip in a stacked list draws a thin line centered where the item will go. The whole strip accepts the click. Inline separators retain their token outline. [checkListGaps](../../Spike/Play.lean#L726) checks the line and the pending slot before, between and after two entries. Opening a slot leaves the document unchanged.

### Duplicate keys

Rust's bulk constructor keeps the last duplicate. Lean's `Ordered.ofList` keeps the first. Files must reject ambiguous keys, including two different binders resolving to one ID. [checkStorage](../../Spike/Play.lean#L488) pins the constructor choice, exercises both field and definition collisions and distinguishes equal contents stored at different list positions.

### Numeric tags

Rust uses smaller, lowered numeric type tags. Lean now draws `f64` as a subscript outside the editable digits. [checkSubscripts](../../Spike/Play.lean#L938) covers three densities. Keep ordinary integer literals untagged. Their Lean meaning and the storage width are separate concerns.

## Keep

### Clipboard conflicts

A reference stores a cell ID. The destination supplies its meaning. Keep local definitions when pasting without asking about different values. In a replay, a copied reference to 5 resolved to 10 where the destination defined that ID as 10.

Copying definitions is a separate choice. Rust copies a bare link. Lean's [structural clipboard](../../Progred/Editing.lean#L1076) also carries reachable local definitions. A fresh destination therefore got 5. The current paste checks the document's cell table only. An imported definition can be shadowed by the incoming local definition. Revisit that boundary separately from the meaning of a reference.

### Stored identity

Keep arbitrary bytes, opaque IDs and exact list positions through [file round trips](../../Progred/GidText.lean). History and paths address stored entries. Introduce a comparison that ignores positions only if a specific consumer needs it.

### Files

Keep [replacement through a sibling file](../../Spike/integrity.sh), explicit discard and recovery on failure. A successful save acknowledges the snapshot written. A later edit must stay dirty.

### Session boundaries

Opening a document starts fresh history. Keep file requests and evaluation responses scoped to their document. A cancelled discard must leave the active editor usable.

### Current answers

Reserve drawing room during layout. Accept results only for the current request and clear obsolete output and errors. See `superseded_eval`, `current_eval` and `drawing_room`. The same rule applies to worker results that arrive after a replacement.

### Completion order

Keep the short empty-root choices, local names and explicit names ahead of fuzzy alternatives. Keep Raw useful for constructing the underlying data. See `start_offers`, `exact_offers_first` and `local_reference_first`.

### Stored and computed values

Allow edits at writable stored occurrences. Following a reference, viewing a supplied definition and inspecting computed output convey different rights. Preserve `writable_set_library` and `writable_delete_library`.

### Explicit links

A drawing can name a source for hover and a jump. Use shape hits with tolerance for fine marks. A background with no link carries no inferred editing action. See `drawing_link_at` and `link_press_selects`.

### Labels

Click a field label to work on its value. Rename the cell at its definition, including through the browser for disconnected definitions. See `field_value_keeps_key` and `rename_preserves_references`.

### Hover

Use the placed selectable target for both preview and press. Recompute it on scroll and edits. Keep whitespace inert except for actual text and insertion targets. See `hover_selects` and `whitespace`.

### Input order

Pass [ordered samples](../../Deui/App.lean) to the active handler. Preserve event boundaries and let each handler choose which samples it needs. Wheel input over a card belongs to that card. Scrubbing has its own decision above.

### Focus

End the active gesture on focus loss. Keep selection and drafts across ordinary app switches. The [lost release case](cases.md#focus-loss) distinguishes leaving the window from losing focus.

### Commands

Keep availability, shortcuts and menus together in [Menu](../../Progred/Menu.lean). Rust's New Window and theme actions can wait for those features. See `all_covers_commands`, `keyed_shortcut` and `menuTaken_disabled`.

### Pane ownership

The root is the graph entry. Authored panes are ordinary document values. A split for inspecting another place owns its view and scroll locally. Closing an inspection must never remove stored content. See [pane ownership](cases.md#pane-ownership), `pane_folds` and `pane_pinned`.

### Local projections

View presets change presentation without rewriting definitions. Keep local projection choices distinct from library lookup order. See `preset_perform`, `projected_page` and `projection_except`.

### Leftover fields

Keep stored fields and the way to add another field accessible when a custom layout omits them. Test the chosen alternative at narrow and wide sizes, including the root notebook. See `custom_field_visible` and `notebook_field_edit`.

### Grouping

Keep explicit parentheses where they clarify the stored expression tree. Drop them only with evidence that precedence and associativity preserve that tree for the Lean operation.

### Form layout

Choose among measured alternatives at the available width. Preserve the same editing stops for forms that present the same fields. See `choose_stopMarks_eq` and the alternative-specific laws in Spec.

### Fold defaults

Rust considers recursion and references inside a definition. Lean's [isOpen](../../Progred/Derived/Links.lean#L94) opens substantial local definitions at the root, list entries, expression fields and plain record fields, stopping under a followed reference. Keep path-specific overrides, Space and clickable section disclosures. See `section_press` and `section_space`.

### Delimiters

Size brackets to their contents and let a press select the enclosing value. Keep the surrounding blank space outside the target. Include tall and nested cases when changing the layout.

### Drawing

Keep ordered shapes, clipping and source hits tied to the drawing actually placed. Overlapping marks must respect paint order. See `drawing_order` and `drawing_link_overlap`.

### Navigation

Follow visible stops in the chosen layout and reveal the destination in its own pane. Back records explicit jumps and skips deleted places when returning (`Spec.back_skips_missing`). [Walk](../../Spike/Walk.lean) checks exits and Tab in both directions across widths and presets.

### Undo

Restore document edits, including the associated selection and folds. Keep typing runs and a continuous number drag grouped. See `undo_redo` and `scrub_drag_single_undo`. See [Fold history](#fold-history).

### Fold history

Rust can undo a fold while keeping the file clean. Keep Undo for edits in Lean. After typing and folding, Undo goes straight to the typing and restores the folds from before the edit. Folding, selecting and scrolling add no steps to either Undo or Back.

### Scrub bounds

Keep integer displacement separate from the starting integer so large values retain precision. Clamp at the unsigned bounds and reject nonfinite float results. Preserve those checks if motion changes.

### Notebooks

Rust can number entries with a measured gutter. Lean separates root entries and ends with **+ Add entry**. Nested notebooks can show numbering. Keep the root uncluttered and retain access to extra fields.

### Text editing

Keep a shared [Field](../../Deui/Field.lean) for prompts and document lines. Use ICU boundaries and shaped caret positions for movement, selection and word dragging. Preserve the distinction between text and structural paste. See `typed_text`, `paste_query` and `paste_same_text`.

### Frames

Keep synchronous layout and incremental scene edits. Check the native result against a full repaint with [window tests](../../Spike/window.sh). The Lean laws stop at the scene edits.

## Defer

**Work that needs a measured problem or a concrete consumer**

### Font coverage

[Rust on desktop](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/fonts.rs#L1-L10) uses Parley's default system font collection. Coverage depends on the machine. Its web build bundles the same two font families as Lean.

Lean's [composition test](cases.md#checking-composed-text) commits and undoes `日本`, but the bundled fonts lack both glyphs. Revisit fallback when a document needs that coverage. Measurement, caret placement and drawing should use the same fonts.

### Scheduling

The [main loop](../../Progred/Main.lean) checks for answers every 16 ms while busy and waits for events when idle. Revisit explicit wakeups, timers and cancellation when measured idle work or delayed responses warrant them. Specify which results may remain visible during a refresh before adding progress previews.

### More dependencies

Start from the [known costs](../progred-port.md#what-the-page-costs) and measure a representative slow edit first. Finer tracking needs a law for absent keys becoming present, including lookups that start succeeding in a higher-priority library. Existing correctness laws say little about cost.

### Handler routing

The editor already routes wheel input to the browser, offers or the pane under the pointer. Wait for an actual nested control that must return unconsumed samples to its parent. Then specify ordering, clipping and capture across the boundary.

### Projection chains

Wait for a use case requiring two providers for the same value. Define priority, decline and fallback before composing them. Every stored field still needs an editing path.

### List operations

The [Rust test](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/libraries/tests/list.rs#L35-L66) concerns positions in the results of evaluated prepend and tail operations. In the editor, [inserting and cutting a middle element](cases.md#editing-a-list) preserved both neighbors' positions. Revisit slicing when a command needs to move a range or a computed list needs stable source addresses.

### Tree ranges

Rust's tree sliders track endpoints across leaves. Wait for a control that actually needs a hierarchical range before specifying how it behaves when leaves move or disappear.

### Float32

Add a distinct literal type only for a Lean use case needing that precision. It needs storage, spelling, completion and scrub coverage together.

**Optional editing and layout features**

### Related occurrences

Keep highlighting identical cell IDs. Extending this to corresponding descendants under several references needs an unambiguous rule for hidden and repeated paths.

### Rich names

Operator aliases cover a concrete search gap. Before adding multipart names or aliases authored in a document, specify how a user searches, edits and disambiguates each part.

### Library authoring

[Rust](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/progred/src/libraries/def.rs#L210-L344) offers a new library with typed lists of definitions inside the document. It [defers external imports](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/docs/deferred.md#L154-L164).

**Implemented since the review.** A new library starts with lists for definitions and functions. Authoring uses ordinary fields and the picker, including a definition's field IDs under `part`. [The two-file example](../../examples/schedule.gid) also exercises the Lean editor's separate import support. A dedicated template editor remains deferred. The generic [Create Kind from Record](../kind-authoring.md) command now lets an existing record introduce its own reusable kind, with the original field identities and one history transaction.

### Dividers

Before enabling drag handles, decide which sizes are saved with the document and which belong to a local view. Check that cancellation restores the original request.

### More pane layouts

[Authored panes](../../Progred/Display.lean) can already nest pairs. Add explicit rows, columns or size requests when a document needs more control over the arrangement. Preserve a visible selection and independent scrolling under resize.

### Controls

Start with a concrete writable target and an explicit handler. Require atomic writes, undo, read-only behavior and cancellation. Do not derive inverse edits from arbitrary Lean output.

### Colors

Drawings already accept numeric colors, `rgb` and `opacity`. A swatch can be useful on its own. A picker also needs keyboard access, clipping and a single reversible edit. Revisit with a real color authoring workflow.

**Additional graphics and platform support**

### Pictures

Plan raster data, decoded image lifetime and clipped copy together. Establish what to export when a selection extends beyond the viewport. Existing vector drawings can continue independently.

### More graphics

Add individual paths, gradients, transforms or layout primitives when a drawing calls for them. Include hit testing and native repaint checks for each addition.

### Responsive drawings

A size-aware view needs dimensions the containing layout can determine before invoking the worker. Avoid making measurement depend on the asynchronous answer.

### Appearance

Revisit themes, zoom and persistent preferences with contrast and readability checks across densities. A system palette change needs defined behavior for an open document.

### Touch

The host would need contact identity, gesture phase and units for pinch, rotation or simultaneous pointers. A mouse replay alone cannot validate them.

### Multiple windows

Define who owns edits, history and discard when two windows share a file before adding New Window or a second owner.
