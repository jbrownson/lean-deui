# Ordinary saved GID Open

File → Open still chooses a saved graph, not a mode or a trusted Lean
compiler operation. The native host reads, decodes, and validates its
declared libraries in one background file worker. While this happens, the
window shows an ordinary cancellable loading card over the existing
document. Neither the previous graph, file, dirty state, selection/history
nor external read-only library snapshot is committed away on Cancel.
File → Import and the explicit trusted Lean source workflow are separate.

The same saved-file reader and installation function serve synchronous
hosts. Static marked attachments always cross the existing strict data-only
validation before a result is available. Native async reads check cancellation
before/after decode and on further file reads, and verify the selected file
bytes have not changed during decode. A finished obsolete decode cannot
install anything: the actor requires its exact loading-card generation, the
original document revision, graph, file, library attribution, saved state and
Undo/Redo content. There is one running worker and at most one latest queued
request. Native quit cancels it; a pure decode that cannot be interrupted
immediately may finish, but its answer is ignored.

## Native verification

`lake build native_saved_open_check` then
`.lake/build/bin/native_saved_open_check` replays the actual native effect
stack, File menus, path prompt and platform dialog-answer protocol. It checks
dirty discard/cancel, unchanged current content and history, latest-after-
obsolete open, static library identity and executable rejection, ordinary
Open refusing Lean text, exact file-byte revalidation, late quit, and final
large authoritative graph and scene against the synchronous host. Independent
fresh page recomposition and incremental frame equality are checked.

On the Linux cloud, loading the actual 3,348-cell
`Progred/Completion.lean.gid` acknowledged the loading card in 114 µs
instead of blocking input for 1.656 s. The async document's accepted frame
arrived at 1.512 s and settled at 1.663 s (sync settle 1.757 s);
the accepted frame still spent 1.166 s laying out the page. This is an
acknowledgement/cancellation improvement, not a claim that initial layout
or full-open cost has been solved. Controlled delayed read and native
dialog-answer acknowledgements were 147 µs and 162 µs. Timing is
headless host work; no physical display or GPU present measurement.

## Complete page preparation

For a large saved graph (at least 512 cells or 24 visible entries) in a
single pane, the same native read worker now prepares the complete exact
raw page and reports finished parts on the loading card. Cancellation
is checked between part evaluations; no partial page is installed. The
selected file bytes are checked again after preparation. The ordinary
projection worker still starts only after the graph is accepted. An
already received projection answer can retarget the prepared cache
through the existing derivative; there is no second projection choice
or approximation. The full fitted answer/cache is proven equal to the
ordinary initial layout computation. Installation checks the exact
document, loading generation, saved snapshot, current pane setting and
all relevant read state. If the viewport changed, a split is open, or
the guard otherwise fails, normal layout is used.

The native check now compares three ordinary Open paths and a real
large-document switch. It checks old-document preservation while page
preparation is pending, cancellation during actual part preparation,
a resized-viewport fallback, post-preparation changed-file rejection,
and the prepared frame against independent ordinary incremental and
fresh layout, including hit targets. All compared final graph, source
attribution and scene values are exact.

One paired Linux cloud replay (microsecond timer with effectful result
barrier; headless, not physical GPU/presentation):

| Scenario | Parse-only accepted frame | Prepared accepted frame | Parse-only settled | Prepared settled |
|---|---:|---:|---:|---:|
| Small prior → Completion (3,348 cells) | 1,352 ms | 0.83 ms | 1,812 ms | 2,126 ms |
| Completion → Scrub (1,342 cells) | 1,894 ms | 34.16 ms | 2,459 ms | 919 ms |

Acknowledgement stayed below 0.3 ms. Accepted response processing
(excluding frame preparation) was 49.5 → 288.9 ms and 31.1 → 99.8 ms,
respectively. This moves expensive initial fitting out of the UI
acceptance frame, and avoids rebuilding an unrelated prior page during
large switches. It does not promise every file opens faster or that
all remaining native response work is nonblocking.
