# Optional Fidget analytic geometry
The native renderer accepts a pure, typed symbolic expression built by the authored function. The optional IO worker does not change the CAM path strategy or the reference Lean evaluator.

The optional backend is integrated in this checkout. The portable companion
crate and vendored Fidget source are in `native/fidget-bridge`; the baseline
Fidget source remains unchanged by the isolated VM optimization experiment.

Native Fidget is optional. No Rust or native shared library is required to build or run the Lean editor. Without the backend, the same field is interpreted by Lean and displayed as a 96² fallback with an explicit label. (On Emscripten the native stub always falls back.) On Linux/macOS build the companion library:

```sh
cd native/fidget-bridge
# The vendor directory contains the original Fidget from the prototype.
cargo build --release --lib
# Linux:
export PROGRED_FIDGET_LIB="$PWD/target/release/libgeometry_spike.so"
# macOS: use target/release/libgeometry_spike.dylib instead.
export RAYON_NUM_THREADS=4
cd ../..
# From editor repo:
.lake/build/bin/cad_check examples/fidget-cube.gid preview
.lake/build/bin/progred
# Examples → Fidget Cube CAD/CAM
```

Rust 1.95+ required by vendored Fidget 0.5.1. The companion C ABI is gs_compile / gs_render / gs_free (see geometry_spike.h). It does not issue IO from authored code nor require native objects in the document. All finite constants are reduced to f32 for Fidget; the kernel-checked reference uses Lean Float. The exact equality theorem concerns the Lean interpreter and reified expression only, not the native implementation or raster accuracy. The analytic top image is the unknurled base shape; actual machining grooves appear in the separate authored path and swept-stock views.

## Performance observations

The optional C ABI preserves the symbolic source expression and lowers to
the Fidget VM. On a representative 128³ grid (2,097,152 samples), scalar
VM point calls took roughly 869ms, bulk evaluation about 90ms, and adaptive
evaluation about 25ms; checked sampled occupancy agreed. Timings depend on
machine load and domain complexity.

A separate Fidget improvement extends its alias-safe float bulk operations.
A quieter ABBA replay measured baseline 70.97/73.09ms versus patched
57.88/59.19ms: about **19% lower latency**, or 23% higher throughput.
The sample values were exactly equal and the 267 core release tests
passed. This is an isolated patch in
[the optimization study](../studies/fidget-optimization/README.md),
not a change to the baseline vendor, nor a claim about all geometries.

For six repetitions of camera/material views over simple and textured
analytic fields, median Fidget lowering+compile was 0.044–0.109ms, versus
128² raster 9–19ms and 512² raster 51–123ms. Reusing compiled handles
did not materially change latency for these small graphs. Prioritize compact
pixel buffers, progressive resolution, and latest-only scheduling before
adding a general compiled-field cache. Actual bigger graphs may justify a
bounded worker-owned cache keyed by full versioned expression bytes, including
exact constant bit patterns, not document labels or identity hashes.

The woven orb example is a separate authored analytic stress case:
frequency changes the real expression and geometry; material changes only
appearance. It is not a milling strategy or proof of manufacturability.

The [compact raster path](compact-raster.md) now keeps ephemeral native image buffers out of the graph blob/list representation. Its exact equality preserves the existing graphics axiom guards. This removes avoidable conversion overhead without changing source geometry.

Do not use any render as CNC verification. A preview samples the field;
the ideal ball sweeps, tool paths, stock and checked review program are
separate representations with different assumptions.
