# Programmable planar slicing study

This is an additive geometry prototype, not a printer controller or replacement for a production slicer. It demonstrates how the same functional implicit-field and disconnected-path structures used for CAD/CAM can express an author-directed slicing strategy.

Open `examples/programmable-slice.gid` in Progred. The model is an ordinary graph: a tapered annular implicit field, geometric layer slabs, selected sample plane, contour extraction, a rotated/phase-shifted scanline strategy, explicit path combination, and a map over a user-limited layer sequence. The strategy and every displayed input are editable. The preview consumes those very path values. There is no mirrored implementation of the demonstration geometry.

## Path algebra

- `samplePlane` evaluates the field on a bounded planar lattice and rejects observed nonfinite values.
- `cellEdges` extracts straight interpolated contour segments. It uses sign membership, not a signed-distance assumption. For an ambiguous four-edge cell it samples the cell center to select a pairing; zero counts as inside. This is an explicit approximation policy, not proof of the topology of an unsampled region.
- Canonical lattice edge and exact-zero vertex identities stitch shared crossings. Degree-two vertices continue a path; branch vertices and boundary endpoints terminate one. There is no nearest-neighbor tolerance join, which could silently connect nearby but independent geometry. Open or sampled-clipped contours remain distinguishable.
- `hatch` intersects the contour segments with a family of parallel lines. The half-open crossing condition prevents ordinary vertex duplication, and sorted even-odd interval pairing preserves holes and islands without requiring contour winding. The line spacing, direction, and phase are independent inputs. Infill refuses a sampled-clipped or branching contour instead of guessing its interior.
- `appendPaths` and `collectPaths` concatenate lists of disconnected rows; they do not join the last point of one row to the first of the next. This is the same row separation law used by CAD/CAM.
- `layerSlabs` creates bounded, explicit slabs and samples each midpoint, including a shorter final slab. The example chooses alternating hatch angles using ordinary authored arithmetic and maps its strategy over layer indices.
- `depositField` is a union of ideal world-space spherical segment sweeps. `depositHeightGrid` gives a sampled upper-height projection using the existing analytic ball lower envelope reflected in Z. It accelerates conservatively by segment footprint; its reference all-sweep maximum is independently checked.

## Boundaries

This version does not model perimeter offsets, bead shape, nozzle motion, extrusion, overlap, layer bonding, supports, speed, pressure, thermal effects, overhang or machine constraints. The interpolated contours lie on an Approximate model boundary: a geometric capsule around such a centerline may extend outside the model. The ideal deposition radius is a visualization input, not a suggested printer setting. The upper-height image cannot represent hidden voids or printability. No machining/printing instructions or G-code are emitted. Fine details between grid samples may be missed.

The purpose is to explore an editable *strategy vocabulary*. A next phase could add explicit morphological/offset fields, shell sequencing, hatch clipping at deposition envelopes, path-ordering and layer-dependent choices as independently authored and testable transformations. The editor need not know what a slicer is.

## Verification

`slicing_check`: analytic rectangle and circle boundaries, annular hole and rotated line spacing, three ambiguous-cell decisions (including zero tie), disconnected path stitching/composition, clipped/full/empty window handling, nonfinite and sampling-budget errors, truncated layer sequence, ideal capsule continuity, and 900 upper-height footprint/all-sweep comparisons.

`slicing_graph_check examples/programmable-slice.gid`: evaluates the actual authored document via the Skinny runtime, including edits to spacing, layer pitch and preview scope; verifies selected-layer and ideal-deposit projection shapes plus GID roundtrip.
