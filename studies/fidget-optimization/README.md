# Fidget VM bulk optimization (separate from Progred integration)

Patch extends the existing alias-safe slice operations in the user's vendored Fidget 0.5.1 float bulk VM. Does not touch point, interval or gradient VM, or baseline vendor. Full core tests: 267/267 passed.

Clean(er) repeat of ABBA over the same density-8 Lean-emitted 128³ grid (2,097,152 points):
- Baseline 70.97/73.09 ms.
- Patched 57.88/59.19 ms.
- 19% lower elapsed time, approximately 23% higher throughput. Identical sample values/occupancy. Raster gains were noisy and are not an unconditional claim.

The earlier busy-host ABBA is included for transparency; don't use its much larger apparent speedup as the representative result. The complete standalone test harness is included in the separately delivered Fidget optimization archive. This repo also includes the unmodified baseline vendor in native/fidget-bridge. Apply the patch only in a disposable checkout, not to the baseline. From the standalone package:

```sh
export RUSTFLAGS="-C target-cpu=native" RAYON_NUM_THREADS=4
cargo build --release --bin geometry-spike
cp target/release/geometry-spike baseline
patch vendor/fidget-core/src/vm/mod.rs fidget-opt/bulk-slots.patch
cargo test --release -p fidget-core --lib
cargo build --release --bin geometry-spike
cp target/release/geometry-spike optimized
for build in baseline optimized optimized baseline; do
  echo "=== $build ==="; ./$build 128 8
done
```
