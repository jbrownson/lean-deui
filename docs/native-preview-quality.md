# Native implicit preview quality

The projection drawing rectangle is 360 × 360 **logical** display units;
it is not the field's sample resolution. Actual source pixels are labeled
at the top left of each model, inside that same rectangle.

| Authored example request | Settled native raster |
| --- | ---: |
| Analytic field | 512 × 512 |
| Sampled six-face stock (including sampled timeline) | 384 × 384 |
| Static ideal swept surface | 256 × 256 |
| General oriented-world ideal timeline | 256 × 256 |

The last two are intentionally lower defaults because an exact cold
swept-volume frame is much more expensive than sampled stock. The authored
resolution remains an ordinary editable value in the document. Native
reference and exact sampled/ideal rendering support positive resolutions
through 512; optional Fidget supports its existing full-frame request range.
If absent, the native analytic fallback uses the authored resolution through
512 instead of silently clamping to 96. A larger authored request with no
native Fidget explicitly reports the effective limit. The Emscripten pure
fallback is independently bounded; the pinned browser demo is unchanged.
No launch flag, filename, view mode, machine sampling or CAM grid changes
are required.

## Draft, refine and settle

For high resolutions, the renderer first samples the 16-stride lattice of
the **final** pixel centers (phase 2). Further stages use strides 8, 4, 2, 1.
For example the 512-square analytic field goes through 32², 64², 128²,
256², 512² exact samples. The visited mask ensures that already-computed
rays, including misses, are never cast a second time during refinement.
Provisional pixels nearest to a sampled representative are for display only;
the final frame is the original numerical renderer at the authored lattice,
not a resized lower-resolution picture. Stock's C lattice tile skips every
prior-phase coordinate, and can switch to the same pure Lean sample kernel
midway without throwing away completed samples.

The stock height lattice is still 64²; sampling the image at 384² does not
turn it into exact swept-volume geometry. Ideal snapshots use exact
selected world-volume ray tests. At high resolution only a coarse
stride-four lattice retains temporal intervals. Fine rays evaluate the
selected time without building future lighting histories. The general ideal
timeline also owns one bounded, color-independent selected raster (light
samples and visited bits), not a movie of high-resolution frames.

Dragging or playing the general ideal timeline can return a labeled exact
coarse **draft**. Releasing or pausing requests a full refinement of the
same selected time, resuming those already-visited samples. The ready label
explicitly distinguishes Draft from Final. A superseded worker cannot install
its raster or memo. The previous selected controls remain usable while a
new frame is requested; stale partial raster data is removed.

## Numerical checks and runtime

The tests drive the actual native editor, not only standalone kernels.
They preserve the independent original Lean reference and the historical
96²/160² ideal cross-backend checks, compare authored high-resolution raster
bytes to reference, and test pointer seeks, material edits, undo, cancellation,
display labels and exact held-draft reuse. Selected-prefix scalar and normal
bits also compare to independent flat swept geometry, including signed zeros
and tangent cuts. This is a display renderer, not machining validation.

The initial cloud Linux acceptance (without Fidget) measured approximately
74 ms to the first analytic size-edit draft and 3.05 s to the complete
editor result; material edits were ~0.41 s with retained exact lighting.
Ten real sampled-stock seeks settled in 148–170 ms at 384², with input
acknowledgements under 1 ms. The authored 256² general ideal renderer took
2.12 s cold numerically and 14 ms to its first coarse lattice; actual
settled seeks were 0.86–3.05 s. The held-draft release test retained
1,024 rays and refined to 65,536 with independent pure-reference byte
parity in ~1.2 seconds. These are cloud measurements, not claims about
a particular Mac or physical cutting.
