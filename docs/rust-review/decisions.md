# What to bring over from Rust

The [source tables](README.md#source-map) retain the original review notes. Each **Discuss** and **Present** row links here. Several rows can describe one choice. The counts below are rows, including rows that cover several files.

Original | Adopted | Keep | Decide | Defer
--- | ---: | ---: | ---: | ---:
Discuss | 6 | 43 | 9 | 83
Present | 3 | 76 | 0 | 0

**Adopted** includes regression tests and the earlier numeric display fix. **Keep** records the intended behavior, including deliberate differences. **Decide** needs a product choice before implementation. **Defer** records what would make the work worth revisiting. The comparisons combine source inspection with selected reproductions. The [editor laws](../../Progred/Spec.lean) and [replays](../../Spike/Play.lean) cover narrower claims than the topic headings.

## Decide

### Clipboard conflicts

Copy a calculation referring to a rate of 5% into a document where the same cell ID already means 10%. Rust copies a link. Lean carries reachable definitions, but [pasted](../../Progred/Editing.lean#L1109) skips any already in the document. The existing definition stays intact and the calculation can silently change meaning.

A replay through `clipping`, `GidText.parse` and `pasted` confirmed this with one reference. Its definition was 5 in the clipboard and in a fresh destination. In a destination that already defined the same ID as 10, pasting made one undo step and the reference resolved to 10.

**Recommendation** Keep portable copies. If a carried definition differs from the destination's definition of that ID, show the conflicts once before writing. Offer **Use destination definitions** and **Cancel**. Leave identical definitions quiet. Cancel should leave the entire document and history alone. Confirming should make one undoable paste. Creating independent copies would require remapping references throughout the graph.

### Scrub motion

In the [drag replay](cases.md#scrub-trajectory), moving right raises 98 to 117.6. Moving straight down then changes it to 107.8. [Window.scrubMoves](../../Progred/Window.lean#L760) receives every sample but uses the last position to scale the entire distance from the press. This makes returning to the starting column restore the original bits (`scrub_origin`).

**Recommendation** Apply each horizontal delta at the sensitivity of that sample. A vertical move should affect only future changes. Carry unrounded movement across batches, write at most once per batch and keep one undo per drag. Test that splitting the same samples into frames preserves the value. Returning to the starting column at a different sensitivity would lose its reset guarantee. Provide explicit cancellation before changing that law.

### Fold history

Rust can undo a fold while keeping the file clean. Lean restores selection and folds with an edit, but a fold alone adds no undo step. After typing and folding, Undo goes straight to the typing.

**Recommendation** Keep Undo for edits. If restoring a previous view matters, give that to navigation history separately. This avoids making the number of undo presses depend on how much of the document the reader inspected.

## Adopted

### Operator search

Try Ctrl+L then `*`, `×`, `<=`, `==` or `->`. The browser and expression picker now use the same [operator lookup](../../Progred/Editing.lean#L468). A literal name still wins. The browser ranks the alias before fuzzy matches. A leading `=` in a notebook can still start an evaluation. [checkSearch](../../Spike/Play.lean#L693) follows the browser result and checks the inserted function's identity.

### Library precedence

Resolve by ID before asking whether a cell is a kind, a function or an ordinary value. Document definitions win, then the first imported definition, then built-ins, as in [lookup_eq](../../Progred/Derived/Links.lean). A local replacement for multiply no longer leaves a phantom built-in call or `*` shortcut. A plain cell replacing `Nat` no longer appears as a type. Two IDs named alike remain separate choices. [checkSearch](../../Spike/Play.lean#L693) covers these cases.

### Insertion gaps

Hovering a blank strip in a stacked list draws a thin line centered where the item will go. The whole strip accepts the click. Inline separators retain their token outline. [checkListGaps](../../Spike/Play.lean#L726) checks the line and the pending slot before, between and after two entries. Opening a slot leaves the document unchanged.

### Duplicate keys

Rust's bulk constructor keeps the last duplicate. Lean's `Ordered.ofList` keeps the first. Files must reject ambiguous keys, including two different binders resolving to one ID. [checkStorage](../../Spike/Play.lean#L488) pins the constructor choice, exercises both field and definition collisions and distinguishes equal contents stored at different list positions.

### Numeric tags

Rust uses smaller, lowered numeric type tags. Lean now draws `f64` as a subscript outside the editable digits. [checkSubscripts](../../Spike/Play.lean#L938) covers three densities. Keep ordinary integer literals untagged. Their Lean meaning and the storage width are separate concerns.

## Keep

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

Follow visible stops in the chosen layout and reveal the destination in its own pane. [Walk](../../Spike/Walk.lean) checks exits and Tab in both directions across widths and presets.

### Undo

Restore document edits, including the associated selection and folds. Keep typing runs and a continuous number drag grouped. See `undo_redo` and `scrub_drag_single_undo`. Independent folds are the open question above.

### Scrub bounds

Keep integer displacement separate from the starting integer so large values retain precision. Clamp at the unsigned bounds and reject nonfinite float results. Preserve those checks if motion changes.

### Notebooks

Rust can number entries with a measured gutter. Lean separates root entries and ends with **+ Add entry**. Nested notebooks can show numbering. Keep the root uncluttered and retain access to extra fields.

### Text editing

Keep a shared [Field](../../Deui/Field.lean) for prompts and document lines. Use ICU boundaries and shaped caret positions for movement, selection and word dragging. Preserve the distinction between text and structural paste. See `typed_text`, `paste_query` and `paste_same_text`.

### Frames

Keep synchronous layout and incremental scene edits. Check the native result against a full repaint with [window tests](../../Spike/window.sh). The Lean laws stop at the scene edits.

## Defer

### Scheduling

Revisit explicit wakeups, timers and cancellation when measured idle work or delayed responses warrant them. Specify which results may remain visible during a refresh before adding progress previews.

### More dependencies

Measure actual invalidation on a representative edit first. Finer tracking needs a law for absent keys becoming present, including lookups that start succeeding in a higher-priority library. Existing correctness laws say little about cost.

### Multiple windows

Define who owns edits, history and discard when two windows share a file before adding New Window or a second owner.

### Pictures

Plan raster data, decoded image lifetime and clipped copy together. Establish what to export when a selection extends beyond the viewport. Existing vector drawings can continue independently.

### Appearance

Revisit themes, zoom and persistent preferences with contrast and readability checks across densities. A system palette change needs defined behavior for an open document.

### Rich names

Operator aliases cover a concrete search gap. Before adding multipart names or aliases authored in a document, specify how a user searches, edits and disambiguates each part.

### Related occurrences

Keep highlighting identical cell IDs. Extending this to corresponding descendants under several references needs an unambiguous rule for hidden and repeated paths.

### Handler routing

Wait for an actual nested control that must return unconsumed samples to its parent. Then specify ordering, clipping and capture across the boundary.

### Touch

The host would need contact identity, gesture phase and units for pinch, rotation or simultaneous pointers. A mouse replay alone cannot validate them.

### Dividers

Before enabling drag handles, decide which sizes are saved with the document and which belong to a local view. Check that cancellation restores the original request.

### More pane layouts

Try nested rows, columns and sized parts when a document needs more than the existing arrangement. Preserve a visible selection and independent scrolling under resize.

### Projection chains

Wait for a use case requiring two providers for the same value. Define priority, decline and fallback before composing them. Every stored field still needs an editing path.

### Font coverage

Collect examples of missing glyphs and script-specific caret failures. Any fallback must agree between measurement, drawing and caret placement in [native text](../../native/text.c).

### Controls

Start with a concrete writable target and an explicit handler. Require atomic writes, undo, read-only behavior and cancellation. Do not derive inverse edits from arbitrary Lean output.

### Tree ranges

Define stable endpoints under insertion, deletion, collapse and temporary disappearance before adding selection across several leaves.

### Colors

A swatch can be useful on its own. A picker also needs keyboard access, clipping and a single reversible edit. Revisit with a real color authoring workflow.

### Library authoring

Opening, browsing and importing are separate from designing a library. Add authoring tools when a concrete definition or projection proves awkward to build with ordinary fields.

### Float32

Add a distinct literal type only for a Lean use case needing that precision. It needs storage, spelling, completion and scrub coverage together.

### More graphics

Add individual paths, gradients, transforms or layout primitives when a drawing calls for them. Include hit testing and native repaint checks for each addition.

### Responsive drawings

A size-aware view needs dimensions the containing layout can determine before invoking the worker. Avoid making measurement depend on the asynchronous answer.

### List operations

Position-preserving slices become useful for structural range commands. Decide how to handle collisions at the destination before adding those commands.

### Error navigation

Jump to a stored cause when Lean supplies a reliable mapping to an occurrence. Repeated references and computed results make guessing the target risky.
