# Exact shared initial page preparation

The generic context-passed incremental mapper once called its element
function twice during initial layout: a whole pass for answers and a
whole pass for caches. These were not merely projections of an already
shared pair. The generated native C for the mapper has two list loops,
both calling the same expensive element closure; the actual
`Boxed.paged` constructor supplies the real `pieceU` layout function.

Now each element contributes its answer/cache pair once. The old
mathematical specification is `Lists.mapUnderAtU_f`; the unchanged
derivative and page laws prove the exact same answers, entire cache,
order tracking and bloom block masks. The new native benchmark reconstructs
the old two-map boundary so both full initial caches are proved equal to
the production layout, and compares actual scene, hit targets, selection,
history and emitted frames before and after real input. There is no
approximate geometry, projection bypass or changed editing model.

## Measured native host work

Linux headless native, two Lean threads, actual saved documents. Repeated
alternating cold page preparations (ms):

| Actual page | Old | Shared pair |
|---|---:|---:|
| Completion, initial | 2365 / 2512 | 1169 / 1129 |
| Completion, projected | 2909 / 2607 | 1288 / 1473 |
| Scrub, initial | 891 / 1009 | 478 / 483 |
| Scrub, projected | 1116 / 1098 | 448 / 474 |
| Evidence, projected | 54.7 / 46.7 | 23.1 / 24.0 |
| Cube, projected | 45.4 / 40.9 | 20.9 / 20.5 |

Separate processes each prepared the raw Completion page three times:
wall 9.253 → 5.246 s, user CPU 8.829 → 4.736 s, peak process RSS
1,052,116 → 933,504 KiB. These include common process startup/read
overhead. All 77 paired warm input steps had exactly equal emitted
wire-frame edits, scenes and hit targets; no warm timing regression
observed, but the order is old-first so this is not a causal warm speedup
claim.

The native ordinary File/Open uses a whole-document derivative, which
already computes newly inserted parts once. From a blank document the
Completion derivative was about 1.12 s, approximately the fused fresh
preparation cost. In a distinct large-to-large exact reset experiment,
Completion → Scrub's actual derivative was 1.575 s versus 0.444 s for
a fresh prepared reset, with exact page/hits/history/scene and warm input
parity. These are important for future worker-prepared loading; the
fresh reset experiment is not itself installed on the ordinary Open path
by this change.

The timing harness forces each actual result through an effectful
reference before its second timestamp. Generated C confirms the work
closure runs between the two clock calls. Pure lets by themselves are
not a timing barrier in optimized Lean code.

Run `lake build native_layout_prepare_check` followed by
`.lake/build/bin/native_layout_prepare_check` for the full paired
local test. Native CI runs the Completion and custom-projection cases.
All are headless host layout measurements, not physical GPU frame or
display timings.
