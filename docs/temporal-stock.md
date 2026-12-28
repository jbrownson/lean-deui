# Sampled stock time in an authored projection

The ordinary fidget-cube document now uses the `stock timeline request`
builtin in its graph-defined **machined cube preview** function. It takes
the same implicit solid, size, ball radius, material, explicit disconnected
path rows, and raster resolution as the existing six-face stock request.
It has no filename-, document-kind-, or launcher-specific behavior. The
older `knurled stock preview request` remains available without controls.

Open the document normally. The timeline starts at the final completed
segment. Click or drag the track, then use Left/Right for exact one-segment
steps, Home/End for the uncut/final sampled stock, or Enter to play/pause.
Click Play from the final segment to play from the beginning. Escape,
ordinary editor interaction, focus loss, and a hidden active control release
its transient focus. Playback is a visual traversal of segment indices,
not a timing or feed-rate simulation. The last complete raster and its
**Completed segments** label remain truthful while a hollow marker and
**Requested** count immediately reflect the pending query. An unrendered
initial picture may display completed raster rows before the first active
control becomes available.

The selected time is deliberately not a Lean term, graph edit, document
field, undo record, save step, or toolpath modification. The layer answer
is bound to the exact logical closed request (kind, expression, scheduling)
rather than its geometry hash or render order. Distinct authored requests
have independent transient cursors; equal numerical stock inputs may still
share immutable index data. As in the existing projection system, repeated
occurrences of the **same logical closed request** share one answer and
cursor; independent per-occurrence view state would require extending that
core projection identity mechanism. Opening another document clears the
view state. A pending generation cannot install obsolete stock data or
publish an incomplete final frame.

## Numerical representation

`StockRender.stampPreparedSegments` is the original continuous spherical
sweep stamped onto the same sampled top-height lattice, restricted to an
explicit prefix of the ordered, disconnected segments. An isolated point
row contributes a stationary segment. Time zero is the uncut sampled
base, **not** the direct analytic solid or a previously machined part.

At each lattice column, a history records only strictly lower heights
and the original completed-segment index at which they occurred. A
binary search recovers any prefix without re-stamping the preceding
segments. Independent row summaries are compiled against the same
uncut stock, and can be merged against a stock already no higher than
that base. Reordering, inserting or changing rows retains matching
summaries under the exact base/size/lattice/radius and ordered point-bit
keys. Signed-zero ties retain the earlier Float bits. Missing samples
remain missing. The ordered-height laws in `StockTimeline.lean` prove
prefix minima and independently reusable row records, and a separate
numerical test compares the actual IEEE binary64 row events and stock grids against direct Lean
stamping. Row summarization and merge remain in Lean; no second C sweep
implementation is needed. The native raster itself is not formally verified.

The native tile kernel draws the existing fixed-camera sampled symmetric
stock field with exactly the existing interpolation, fixed-step ray
bracket, refinement, finite-difference normals, lighting and color.
Tiles are final-resolution rows; work is assembled, not rerendered at a
higher resolution. The C boundary checks its finite domain and fixed
bounds. Unsupported native targets use the existing Lean lighting
calculation of the selected prefix, not a different geometric model.
Native buffers are immutable outputs owned by Lean; C has no persistent
cache. A timeline retains at most 512 rows, 16,000 points, 100,000 row
events and a 2,000,000 tested-cell construction budget. The session
retains at most two complete compatible indexes and the existing bounded
base/lighting memos. Out-of-budget inputs use direct prefix stamping with
the existing review bounds, rather than exhausting memory with a film.
The cursor map retains at most 16 logical views. Resolution is bounded
by the existing 160-square raster limit.

No fixed-size per-time full images, GPU requirement, unverified runtime
JIT, extra build dependency, launch parameter, or browser deployment is
introduced. The current public/private browser donor is untouched. Native
C's Emscripten conditional tile function signals unavailable, causing the
exact Lean fallback; a real WebAssembly release has not been rebuilt
as part of the native work.

## Verification

Build and run the normal native editor with the existing `make run`.
The separate repeatable regression uses the actual authored document,
not a surrogate animation:

```sh
lake build stock_timeline_check
.lake/build/bin/stock_timeline_check timeline-evidence
PROGRED_DISABLE_STOCK_TILE=1 \
  .lake/build/bin/stock_timeline_check timeline-fallback
```

The environment switch is a diagnostic control for testing the reference
fallback, never prerequisites to launch or edit. The normal native CI
checks run the timeline regression alongside the existing CAD, editor,
and proof gates. The regression independently compares the final sampled
lattice with the original CAD stock, arbitrary prefixes with direct
prepared stamping, and native RGBA with pure Lean lighting on the
same grid and material. It also uses a constant non-cube sample slab with
two disconnected rows and a deliberately incorrect bridge as a negative
control, checks retained reordered rows, signed zeros and missing cells,
bounds, exact actual editor scene feedback, seek and playback, undo
after actual material/density edits, focus/resize/menu handling, and
generation cancellation. The scene JSON evidence is emitted by the same
native Boxed.Window event/scene implementation used by the desktop;
headless scene replay is not an operating-system compositor or GPU capture.

## Measured engineering decisions

A separate forced-base experiment evaluated a C duplicate of the row
summary kernel. The default index alone took 6.48 ms in Lean and 3.86 ms
with C plus decoding; at density 40 the corresponding values were 48.9
and 31.4 ms. The complete uncut 64-square reference base took about
160 ms. The cold-only row-port savings did not justify doubling the
continuous sweep numerical implementation, so the production index
remains in Lean. A generic view-only reevaluation experiment preserved
exact complete scenes but improved settled editor seeking by less than
1 ms, so it was not retained either. The native raster's substantial
speedup, immutable sparse prefix index and retained row work are the
actual production changes.

The final Lean-index/native-tile configuration, on the isolated Linux
native headless editor, measured a 162 ms uncut base, 6.75 ms pure
index construction (5.70 ms worker construction), 137 µs median arbitrary
prefix lookup vs 1.53 ms direct prefix stamping, and 5.85 ms median
96-square native raster vs 140.9 ms Lean raster. The actual ten-seek
editor benchmark (including event dispatch, async poll and scene
settling, excluding independent proof/serialization assertions) had
28.6 ms median and 29.8 ms p95; complete cold editor setup was 792 ms.
The same regression with native tiles disabled measured 162.7 ms median
seek. Whole-process peak RSS was 680 MB, including the Lean runtime,
compiler, tests and editor, not an isolated index storage measurement.
These are reproducible host observations, not a GPU, macOS, browser,
or physical-machine timing claim.

## Scope

This is exact with respect to the existing **sampled symmetric stock**
display, not a general solid machining simulation. The height lattice is
mirrored across six faces, and cannot represent all undercuts, overhangs,
independently oriented fixtures, or exact volumetric tool removal. It
does not produce machine commands or certify collision freedom, physical
machining, controller timing, or feeds. A separate research direction
uses a first-removal scalar field and time-indexed ray/color events for
general ideal subtraction sweeps; those experiments are not silently
substituted for this verified reference display. A later general
volumetric timeline should expose explicitly oriented setup/tool
semantics with its own independently verified, bounded representation.
