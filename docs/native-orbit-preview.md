# Native implicit orbit preview

A native analytic field drawing is an ordinary graph-defined drawing,
with a camera belonging to its view. Drag anywhere on the image to rotate;
double-click to reset. The camera is not a cell, navigation mode, launch
flag or edit to the document. It is transient by the closed drawing
request's identity, as with the machining timeline. Multiple occurrences
of that same identity share its camera. Distinct requests do not.
Document replacement clears the cameras and gestures. Fold, resize,
focus loss and the pointer release leave the document and undo history
unchanged; the current requested camera receives the corresponding final
render. There is no motion needed from a global input handler.

- During drag, `Mesh preview · release for detail` describes a bounded
  approximate surface drawn by a native stateless software rasterizer.
  The endpoint of the latest available absolute pointer sample determines
  the angle; the next accepted result belongs to that query. A pending
  label distinguishes requested from displayed angles.
- On release, `Refining` and `Final` describe the **exact existing
  sampled ray algorithm** at the requested camera, not an interpolated
  mesh. It retains the exact nested final-pixel samples of that camera
  as refinement progresses. An unchanged angle does not force a new
  exact raster. If geometry changes, the mesh and ray memo use new keys.
- Double-click restores the original camera constants, preserving the
  previous default image. If the optional Fidget module is available,
  its existing fixed-camera default path remains untouched; its ABI
  cannot specify a general camera, so rotated finals use the native
  exact-F64/Lean reference path. The scalar evaluator now also handles
  binary64 cosine using the pinned Lean runtime's same local libm
  `cos` call. Native tests compare raw bits, nonfinite fallback and
  complete released woven-orb rasters against the independent Lean
  reference. The browser donor is unchanged.

## Retained model-space data

The field expression and the exact size bits own a bounded model-space
lattice. A 33³ sample grid is first read from the actual field. Marching
tetrahedra with a consistent cube diagonal construct a mesh. Every edge
has one shared vertex, indexed by its two lattice endpoints, so a vertex
is stored and projected only once per frame. This uses neither a
signed-distance assumption nor a shape-specific formula.

Thin or porous fields may need a finer proxy: if more grid cubes have
mixed corner signs than lattice points are occupied, refine to 65³.
All coarse lattice points that match the fine coordinates bit-for-bit
are kept rather than reevaluated. This comparison is performed for the
actual world-space Float coordinates, not an assumed identity of rounded
coordinates. The previous lattice also carries its complete source key;
a different field or size cannot reuse its samples. The finer mesh re-triangulates the finer samples; it does
not claim the coarse triangles remain identical. A finer allocation or
mesh that exceeds the cap leaves the valid coarse proxy. If no valid
proxy exists, a labelled small exact-ray draft handles movement instead.

Each key, including the policy's fixed base lattice width, is compared
in full, not by hash, rounded parameters or filenames. At most two
lattices and mesh buffers are retained in the Lean worker. Each
lattice is at most 65³ binary64 values, each indexed mesh at most
180,000 vertices and 120,000 triangles; the native function receives
the immutable packed buffer, checks its length, finite vertices and
all triangle indices, projects vertices and z-tests triangles.
Nothing is cached in C. The generation mutex guards installation and
publication of the proxy/light samples; canceled work does not become
a new answer. Unchanged unrelated view requests may reuse their
exact-keyed previous answers rather than re-rendering other CAM layers
while this model rotates.

The mixed-cell test is a quality heuristic, **not** a proof of feature
or topology preservation: a small component may fit between lattice
points; the mesh may differ from the sampled ray renderer even on a
fine grid. Pure reference rays themselves can miss components thinner
than their fixed steps. No proxy is used as an exact-ray visibility
certificate, a cutter target, an offset or a machining/export input.
Retaining truly conservative spatial certificates across rotated views
is separate future work; the current lattice and indexed mesh already
avoid reevaluating the field during camera movement.

Native analytic field previews, sampled symmetric stock and general
oriented ideal swept-volume timelines now share the native orbit gesture.
The latter two keep the temporal cursor independent of camera; the exact
release traces the selected geometry at the chosen camera. Time playback
and seeking do not eagerly mesh all prefixes. A selected sampled stock
proxy begins at 65³; a subsequent orbit after a seek conservatively updates
only corners whose three bilinear four-point supports read changed packed
height words. A model-space ideal proxy uses the authored base expression
and actual oriented sweep rows at the selected prefix, indexed by exact
world rows; it retains the current 33³ mesh while orbiting, then updates
only model-space corners whose changed chronological sweep interval may
affect their old scalar. A 4³ block bound is conservative; uncertain
points use the identical selected world field. Long jumps beyond 256
sweeps lazily build a fresh selected lattice. A prepared set of checked
world sweeps belongs to the exact typed evaluation request, independent
of selected time/camera, and so is reused during motion. Two bounded proxy entries per
model family and the independent temporal indexes remain view-local.

## Native verification

`lake build orbit_interaction_check` and run
`.lake/build/bin/orbit_interaction_check orbit-evidence`.
It drives the actual native headless editor event/async pipeline, and
writes native Scene captures and raster bytes for the authored fidget
cube and woven orb. It checks the exact reference at the same rotated
camera, model/undo invariants, parameter invalidation and recovery, the
folded source section, focus loss, rapid supersession and reset, and a
bounded no-mesh fallback. Kernel timings are separate from real editor
pointer acknowledgement and accepted draft/final timings. This is not a
physical SDL/Metal test on the user's Mac.

The additional `lake build stock_orbit_editor_check` and
`.lake/build/bin/stock_orbit_editor_check stock-orbit-evidence` exercise
real selected-time native stock and ideal projection gestures, independent
exact rotated release/seek/pause references and packed corner/indexed mesh
parity under stock time changes. Same-camera interaction and exact final
render are deliberately different fidelity stages.

`lake build ideal_locality_check` and `.lake/build/bin/ideal_locality_check`
compare exact corner bits and mesh bytes with an independently built
world BVH on forward/reverse, long jumps and general asymmetric mixed
radius/direction paths, including wrong owner and cancellation. The
complete owner equality is kept outside the pure/noinline numeric worker
to avoid Lean compiler specialization accidentally repeating it per point.

The sampled-stock actual native orbit test also passes with
`PROGRED_DISABLE_STOCK_TILE=1`, proving the pure rotated reference path;
this deliberately slower portability path does not change geometry.
