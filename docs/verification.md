# Verification of the integrated native/Canvas implementation

This is the checked development release, not a claim of industrial
machining or printing certification. The actual source, examples and tests
are included. The native build was run on Linux with Lean 4.34.0 and the
native dependency versions named in README. Mac desktop rendering has not
been verified; the loopback browser bridge avoids the desktop GPU stack.

## Integrated checks

- Default library build: 89 jobs, including Deui and Progred axiom guards.
- Executable build: 220 jobs, including the real desktop and Canvas editor,
  graph import/export, CAD/CAM and additive checks, raster boundary and
  file-integrity probe.
- Editor smoke tests; the Slim walk and 80 × 40 randomized editing actions
  before the compact-raster refactor, all without reported failure.
- The explicit choice control tests discover 49 actual board hit regions
  and two independent text controls. Each exercised edit must write exactly
  one expected field, undo to the complete prior document, redo correctly,
  and navigate without writing on modified click.
- Native file integrity: failure injection for file synchronization, rename,
  directory synchronization, file limits and symlink-safe handling.
- Real source import/export: exact module and Unicode/local-syntax
  roundtrips; 25 source blocks and 41 resolved same-module occurrences for
  Toolpaths. A genuine edit of the stored proof token from 4 to 5 changes
  the exported source; the real Lean frontend rejects the resulting proof.
- Authored CAD: six-face symmetry, dimension edits, material independence,
  independent path-strategy parity, sample-count edits, density 18→30
  passes, 800 continuous swept-height sample comparisons, review program
  with 33,062 lines, 13 rejected invalid requests, six indexed frames and
  disconnected/tilted ideal spherical sweeps. Both optional Fidget and pure
  Lean fallbacks were exercised.
- Authored woven orb: frequency and size change the reified expression,
  material does not, invalid frequency gates the preview.
- Additive geometry: analytic rectangle/circle/annulus, three ambiguous
  cell policies, four-way branches, disconnected paths, clipped regions,
  finite budgets, layer sequence and 900 ideal-deposit height comparisons.
  Actual GID edits change layer pitch, hatch spacing and preview scope.
- Compact raster: exact graph-literal/byte-buffer/scene equality, changed
  byte invalidation, proof guards, invalid native byte count fallback.
  Browser weak cache retains identical raster pixels without redecoding
  on translation and invalidates changed content.
- Canvas scene transport: exact fresh/incremental equality across 17
  generated SceneEdits; all seven curated documents open and evaluate in
  actual Lean, export GID and maintain scene parity. Actual density and
  dimension edits update images and paths; undo restores exact raster
  bytes. The nonogram direct graphical edit updates the checker and undo
  restores the exact GID. Browser UI manually verified typing 14 over the
  range 10, evaluating 455, and undo restoring 165.

## Separate investigations

The Fidget bulk VM patch is not applied to baseline vendor: the portable
workload and logs show 267/267 Fidget core tests and matched numerical
samples. The quieter 128³ repeat gave about 19% lower bulk latency, not a
universal speedup claim.

The browser-resident Lean port is a distinct experiment with a matching
32-bit Lean toolchain. The public fork's actual WebAssembly runtime
elaborated and evaluated an imported Progred CAD module in Chromium. Full
editor startup and dynamic interaction have not yet been established in
that runtime. The verified browser bridge is a local native Lean process,
not WASM. Do not present the private explainer's recorded screenshots as
a hosted live editor.

See [the run guide](complete-progred.md), [the Fidget backend](fidget-backend.md),
[compact raster](compact-raster.md) and [choice controls](choice-controls.md).
