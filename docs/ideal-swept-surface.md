# Ideal knurled surface (native editor)

Open the separate structured document in the native Progred editor:

```sh
lake exe progred examples/fidget-cube-ideal.gid
```

The document retains the same editable size, chamfer, control depth, knurl
density, engagement, ball radius, material and path strategy as the original
fidget-cube. It adds a separately labeled ideal swept-surface projection alongside
the original analytic base, sampled six-face stock, authored diagonal passes,
indexed raster and review-only CAM program. The original examples/fidget-cube.gid
is unchanged.

The ideal image is a volumetric CSG difference of the authored analytic base
and continuous spherical cutter sweeps along the actual disconnected path rows
in the six explicit indexed orientations. A bounded pure Lean specialized BVH
accelerates this field without expanding thousands of cutters into an expression
tape. This is ideal finishing geometry, not rough-stock, holder, shank, fixture,
controller or collision simulation; never treat the preview as machine validation.
The sampled machining stock and checked export remain separate.

The default authored ideal image is 96×96, with 160×160 also supported and tested.
The existing exact camera/sampling and resolution guard remain unchanged. Native
generation-safe progressive rendering uses final pixel centres. The native
typed projection plus RGBA export measured about 1.7–2.5 seconds at 96 and
4.4–4.7 seconds at 160 in the verified study; timings are total operations,
not isolated pure-let timing. Exact native pixels, prior generated-F64/JS and
Chromium Worker results agree. The public browser demo continues to expose
the original fixture; the dedicated packed swept-volume Worker is a separate
follow-up, so this new fixture is native-only for now.

Regression:

```sh
lake exe ideal_sweep_check examples/fidget-cube-ideal.gid ideal-evidence
```

## General ideal swept-volume timeline

Launch normally with `make run`, then choose **Examples → Ideal swept-volume
timeline**. The existing static ideal example and original sampled-stock
timeline are unchanged.

The new typed layer, `ideal timeline request`, takes a reified base field,
view size, material, ordered list of sweep groups and a pixel resolution.
A **world sweep group** takes a checked list of disconnected world-space
tool-tip rows, a fixed cutter direction (normalized and checked) and a ball
radius. An **indexed sweep group** transforms local rows through one explicit
indexed orientation. The cube timeline authors six such groups in the GID
document; the general layer imposes no six-face symmetry or shared radius.
A separate regression fixture uses a translated asymmetric stock, two
non-axis world cutter directions, distinct radii and disconnected rows.

The timeline counts completed spherical swept segments, not elapsed machine
time. Drag the track, use Left/Right, Home/End or Enter to play/pause after
focusing it. Seeking, playing and pausing are view state only, and do not
change the authored graph or its undo/redo history. The displayed prefix and
pending requested time remain distinct during a warm asynchronous seek.

The native temporal renderer preserves the established binary64 spatial
volume, final-lattice trace, finite-difference normal and shading arithmetic.
An ordered tree finds each point's first removal and certifies a time interval
around the requested ray. Normal lighting events are compiled only within
that interval. Initial partial frames refine the same exact final ray lattice;
a completed raster is never a resized lower-resolution image. Warm seeks
reuse exact cached intervals; only useful time intervals are retained rather
than compiling a dense all-time movie before first paint. Generation changes
cancel obsolete work and prevent stale cache installation. Material changes can
share exact lighting; base, ordered world sweep or resolution changes cannot
reuse old ray certificates. Independent matching row trees may still be reused.

The outside evaluator retains a single bounded numeric geometry entry, with
at most three intervals per ray, 65,000 retained intervals and 262,144 retained
lighting events. This is not an allocation-size claim. Individual unsupported
or over-envelope-budget rays use the original selected spatial volume.
The exact reference fallback also supports non-multiple-of-eight resolutions.
This is still ideal ball-sweep geometry sampled for display, not a controller
or machine safety model.

Native regression:

```sh
lake build ideal_timeline_core_check ideal_timeline_editor_check
.lake/build/bin/ideal_timeline_core_check
.lake/build/bin/ideal_timeline_editor_check ideal-timeline-evidence
```

These exercise general world preparation, classification and exact reference
prefixes, physical pointer and keyboard events, graph/history preservation,
material and geometry edits/undo, generation cancellation, bounded retention,
fallback and resizing. The existing static and sampled regressions remain
separate. The pinned browser donor and live browser demo were not changed.
