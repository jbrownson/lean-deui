# Exact analytic field slab study (CPU only)

An independent diagnostic for the actual editable `examples/fidget-cube.gid` at Lean Deui source commit `0f363af206d5087e814d8bf5c2ba6f239640ea83`. No production code, renderer defaults, dynamic document semantics, Fidget integration, or CAM/toolpath calculation is changed. The workflow archives this specific source, copies only the study exporter into its disposable Spike directory and appends a study executable to that archive's lakefile. The official Lean 4.34.0 Linux archive is SHA256-verified using the existing native CAM cache. Workflow only runs for the development branch and these study paths or explicit dispatch; it is not a prerequisite for the editor build.

## Actual data path

The exporter reads the actual pinned graph with CamExport.readDoc; control edits replace the genuine stored Value wrappers exactly as existing ColumnCheck. CamExport.eval calls the authored `fidget cube` with arguments read from those wrappers, returning Symbolic.Field from actual Lean typed elaboration. It writes Symbolic.exportExpr field.expression (FIELD1 CSE tape, bit-identical literals). The Lean reference uses field.run.at coordinates independently and calls production CAD.traceChecked for every ray. The JS consumer never reads/parses GID and never substitutes a second cube formula. It strictly parses the bounded FIELD1 tape and compares both an independently interpreted scalar tape and a direct straight-line F64 function against actual reference sample bits.

Cases: actual 30/3/12 mm; control point depth edit 16; size/chamfer/depth edited to 36/4/8. The exporter checks the actual control values. Camera and arithmetic copied from CAD.render for 96×96 orthographic pixels, 33 coarse sample positions (32 intervals) and 10 refinement iterations in CAD.traceChecked. Not the 512² Fidget voxel renderer or the machined stock texture. All 304,128 positions (including those behind first hit) and all 9,216 ray hit/miss/clipped tags and inside/outside point bit patterns per case must agree. Exact signed-zero min/max comparison order follows Lean Float Min/Max definitions, not generic JS Math.max/fmin. Field values are finite in this fixture. F64 bracket comparison covers sampled reference, not continuous geometry.

Each case's folder:
- field.txt: genuine FIELD1 export.
- samples.bin: j/i/k order, four little-endian Float64 bit patterns per point (x,y,z,field); 32 bytes × 304,128 positions.
- brackets.bin: j/i order, 49 bytes each: tag u8 (0 miss, 1 starts inside, 2 observed outside/inside bracket), six f64 bit patterns (inside xyz then outside xyz; zero sentinel for absent points).
- verified.json and logs at evidence root contain actual study timing, point counts and validation outcome.

## Candidate and checks

A direct JS F64 specialized function is generated solely from validated tape opcodes/constants. This is a CPU V8 benchmark and proof-of-concept codegen, not production browser/Wasm integration. The alternate route classifies 8×8-pixel tiles ×4 depth samples with interval arithmetic over exact sample-coordinate corner extrema. On this fixed affine orthographic camera, coordinate component calculation is monotone in the relevant pixel/ray indices. Basic finite Float64 interval arithmetic uses one neighboring representable value outward for +, -, *, / (division refused when divisor interval crosses zero), abs/neg/square and monotonic min/max. Nonfinite or unbounded intervals, unsupported/cos ops are unknown; never skip such samples. This candidate covers **tested finite operations**, not a verified Lean interval arithmetic library. Direct and slab pass the same exact generator function and refine with the same bracket steps. Classifiable slabs certify a numerical sign only (strictly positive lower bound outside, nonpositive upper bound inside). Independent exhaustive checks compare every actual Lean lattice value in each classified slab, not just first hits. Zero-splitting, cos, nonfinite and signed-zero tie controls are explicit.

The default and depth edit use an unchanged camera/sampling lattice. Compare exact rooted opcode/ordered-operand graph identity (not a hash) and take hull only of corresponding finite literal slots. Reuse the enclosing-parameter sign certificate only when every actual literal is inside its envelope and the rooted graph topology and camera match. Check both endpoint reference lattices exhaustively, and both actual F64 bracket sets when reusing the same mask. Negative controls reject a literal just outside envelope, changed ordered operands, and changed camera. Endpoint tests are evidence, not a proof of arbitrary edit safety. Retain only signs/certificates, not surface hits/normals. For default this fixed source should reproduce ~60% point evaluation elimination, not necessarily lower wall time.

Timing: seven alternating pairs after three warmups, same actual specialized JS evaluator. Direct complete trace versus fresh slab classification+trace; log mask cost, trace cost, warm retained mask trace separately. Setup tape→function compilation separate. Actual correctness verification and binary loading excluded from timed comparison; sample counts include all coarse points actually evaluated and the ten fine evaluations for an observed bracket. No timing threshold: hosted CPU contention and BigInt interval implementation affect elapsed time. Report all runs, median and range, real Node/V8 version and CPU model. Do not conflate point evaluation reduction with wall-time speedup or GPU performance. Validation includes real Lean field values, but no machining reuse or tooling certification, and no guarantee thin unsampled continuous features are found.

## Run locally with matching source/toolchain

From the development checkout, with Lean 4.34.0 installed and native HarfBuzz/ICU build dependencies:
```sh
mkdir /tmp/slab-native
git archive 0f363af206d5087e814d8bf5c2ba6f239640ea83 | tar -xf - -C /tmp/slab-native
cp studies/progred-geometry-slab/GeometrySlabExport.lean /tmp/slab-native/Spike/GeometrySlabExport.lean
cat >> /tmp/slab-native/lakefile.lean <<'EOF'

lean_exe geometry_slab_export where
  root := `Spike.GeometrySlabExport
  supportInterpreter := true
EOF
(cd /tmp/slab-native && lake build geometry_slab_export &&
 .lake/build/bin/geometry_slab_export examples/fidget-cube.gid slab-evidence)
node studies/progred-geometry-slab/compare.cjs /tmp/slab-native/slab-evidence
```
Artifacts: `slab-evidence/verified.json` and actual binary/text reference data. No GPU context or external services are required beyond toolchain download when missing.
