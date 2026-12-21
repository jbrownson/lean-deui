# Rust editor review

**Open issues from the [history and replay pass](history.md)**

Both Cut problems have [regression checks and laws](../laws.md#43-cut-then-paste-gives-the-document-back).
[Completion and navigation](history.md#other-basics-to-take) still differ.
The review's folding suggestions depend on what each projection supports.

The [original counts](decisions.md#review-counts) track decisions for
141 **Discuss** rows and 79 **Present** rows. They omit 192 **Take**
rows, which include recommendations for tests. The [deferred
topics](decisions.md#defer) include the reasons to wait.

The first pass after the review fixed list allocation, drag cancellation,
file replacement, completion scrolling and clipboard formats. It added
composition previews, a navigation sweep and projection tests. See the
[current checks and remaining gaps](cases.md#current-checks).

The comparison uses [Rust 2e97eef](https://github.com/jbrownson/progred/tree/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7) and [Lean 3d9cf43](https://github.com/jbrownson/lean-deui/tree/3d9cf43d467cccaebfd7c24b321d73070aa66ce0), including the explicit input batches. The [port notes](../progred-port.md) describe what shipped. This review records recommendations and differences at those revisions.

## Priorities at review time

The [acceptance cases](cases.md) give reproductions, source references and proposed checks. “Take” can mean taking a regression test for behavior Lean already intends to provide.

Order | Evidence | Change and completion condition
--- | --- | ---
1 | **Reproduced** · [list positions](cases.md#list-positions) | `Value.listOf` turned 70,000 inputs into 65,536 entries. Allocate enough digits and prove strict order, valid spelling and preservation of all values. Keep existing explicit keys.
2 | **Reproduced** · [focus loss](cases.md#focus-loss) | Returning to a window and moving the pointer without a new press changed the IoP divisor. End pointer capture on focus loss and leave ordinary mouse departure alone. Cover the prompt, menu and document paths.
3 | **Code difference** · [file replacement](cases.md#file-replacement) | A failed direct write can damage the previous file even though the editor stays dirty. Replace through a unique sibling and exercise failures on real temporary files.
4 | **Test gap** · [navigation sweep](cases.md#navigation-sweep) | Derive the targets from the painted fixture. Check that every stop is distinguishable, every nontrivial selection has a way out, and forward and reverse Tab agree. Exercise the layout that actually won.
5 | **Code difference** · [cards and wheel input](cases.md#cards-and-wheel-input) | Long completion cards need a scroll position independent of the chosen offer. Test clipped rows, mixed deltas, keyboard reveal and activation over a live field.
6 | **Code difference** · [clipboard and composition](cases.md#clipboard-and-composition) | Preserve a structural clipboard type when available. Exercise paste into a query and a line. Add input-method composition once for all text fields.
7 | **Test gap** · [projection and worker boundaries](cases.md#projection-and-worker-boundaries) | Exercise omitted fields at every width, changing library precedence, stale errors, rapid replacement and failure recovery. Check the final hit targets as well as the picture.

## Questions at review time

This table preserves the initial recommendations. See the [follow-up](decisions.md) for what changed and what is still open.

Topic | Why the choice matters | Recommendation
--- | --- | ---
[Scrub trajectory](cases.md#scrub-trajectory) | Lean computes from the press and final point. Rust integrates the whole path. Moving down **after** moving right can change the number in Lean. | Keep lists of samples. Try integrating the path with a single final write, then decide whether returning to the starting column must always restore the original value. This changes a law.
[Pane ownership](cases.md#pane-ownership) | Rust distinguishes document parts from a transient view of a place. Closing one can delete data, closing the other cannot. | Keep the document root as the graph entry and panes as ordinary projection data. Treat inspection as local state. Prefer an explicit removal command for stored parts.
[Clipboard reach](cases.md#clipboard-and-composition) | Rust links keep only identity. Lean includes reachable definitions. | Keep Lean’s portable copies while deciding how to present a conflict between two definitions of one identity. This is independent of clipboard format.
[History and focus](cases.md#focus-loss) | Rust can undo a fold without dirtying the file and clears selections and drafts on blur. | Cancel the gesture promptly. Preserve selection and uncommitted text on ordinary focus switches. Keep Undo for document edits.
[Responsive drawings](cases.md#projection-and-worker-boundaries) | Rust can pass logical dimensions to a view. Lean drawings reserve a declared room and refresh the contents. | Consider a size input only where the containing layout can determine that size without asking the worker.
[Controls and source links](cases.md#projection-and-worker-boundaries) | A stored occurrence, a computed result and the site that produced it have different editing rights. | Keep explicit source links. Any future output control needs a named writable target and an atomic handler. Do not infer an inverse.
Rich data and host support | Multipart names, aliases, numeric subscripts, color, PNG, picture copy, zoom, themes and multiple windows have different costs. | Start with alias matching and richer display only if search or readability warrants it. Plan images together with clipping and resource ownership. Defer multi-window behavior until shared history and discard are defined.
[Data equality](cases.md#list-positions) | Rust ignores list positions in value equality and keeps the last repeated key in bulk construction. Lean uses addresses in history and keeps the first duplicate in `Ordered.ofList`. | Keep address-sensitive equality for stored documents. Define a separate semantic comparison only for a caller that needs it.

## What to leave out

* Grap’s evaluator, language, effect protocol, syntax costs, Verus reference interpreter and foreign registrations. Skinny remains a subset of Lean. The useful parts of the Grap tests are often about editing incomplete structures, visibility or fallback.
* CAM, Fidget, volume meshes, shaders, playback geometry and vendored execution engines. Some of their tests expose portable behavior about cancellation, source hits and partial output. Those cases have their own rows.
* Winit, AppKit, browser transport, Vello resource management and Rust build infrastructure. Keep the behavior that crosses the boundary, including cancellation, input order and clipped hits. The current host uses SDL and ThorVG.
* A second unproved cache for hover, layout, text or evaluation. Rust’s dependency tests are valuable even where Deui already has a different proof-backed mechanism.

## Source map

Each link in the first column of a source table opens that exact range at the Rust revision. Rows group related ranges where the same decision applies. The original classification comes first. **Present** identifies an existing counterpart, without asserting identical behavior. **Take** recommends a behavior or test. **Discuss** records a choice that was open at review time. **Skip** excludes an implementation or feature from the current port. Follow the link after the arrow for the current decision and its rationale.

Area | What to look for
--- | ---
[Data and incremental work](data.md) | Keys, positions, equality, missing dependencies, requests and worker lifetime
[Editor](editor.md) | Native shell, display, input, editing, selection, projection, storage and panes
[Libraries](libraries.md) | Kinds, leftover fields, authoring, controls, numbers, notebook and layout vocabulary
[Editor scenarios](scenarios.md) | Driver, menu, clipboard, navigation, hover, errors, projection and workspace regression cases
[UI](ui.md) | Geometry, measurement, batch handling, text, clips, drawing and widgets
[Domain-specific files](excluded.md) | Language and rendering code, including the tests worth extracting from otherwise skipped modules

### Coverage and repeatability

All 568 tracked `.rs` files at the pin were parsed locally with `syn` for declarations, methods, calls and match arms. The tables partition their 161,288 lines into 723 contiguous ranges. Classification combines that structural pass, source and test inspection, and targeted Lean reproductions. Many files have a single decision covering the entire file. Macro bodies, including Verus, can be opaque to the syntax pass. This is a port inventory with selected behavior checks. It does **not** establish manual inspection of every statement or functional equivalence.

The other 282 tracked files are outside that line count. Useful inputs include the [navigation example](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/examples/README.md#L15-L50), the [lesson documents](https://github.com/jbrownson/progred/tree/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/website/public/lessons) and the [performance comparison tool](https://github.com/jbrownson/progred/blob/2e97eef1010a72ec3d2ce7da807cfd6497fc40e7/tools/perf.py). Use their editing sequences and measurement discipline. Cargo metadata, packaging, site code, fonts, binaries, artwork and historical notes do not define parity requirements.

Run `python3 docs/rust-review/check.py ~/git/progred` from the Lean checkout. It checks that every pinned source line belongs to exactly one range and reports tracked Rust changes since that snapshot. It also checks that every Discuss and Present row links to a topic under the right heading and that every topic is referenced. When a decision changes, update the topic and its links together and include the Lean regression or law.
