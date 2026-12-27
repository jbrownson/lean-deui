# Exact generated F64 vertical column batches

Standalone native-oracle/Node WebAssembly component study, not integrated browser/editor performance. The actual selected fidget GID typed stock and machining requests supply the FIELD1 graph, stock dimensions, tool setup, face and path rows. Size36 changes *only* size from the authored default (30). No alternate cube or CAM planner, machine control, publishing or remote commit.

Use a preinstalled verified official Lean 4.34.0 toolchain and Node24, native build prerequisites and C headers (HarfBuzz, ICU as for existing native CI). Run `bash run-local.sh /path/to/repository /existing/disposable-parent`; script checks exact source commit 89ffc673851cd81ad5786d1dc556b98c98fae451 and verified old FIELD1 compiler SHA256. It creates a new disposable archive; no existing project overwritten. Actual local first execution reused the previously verified native study checkout; geometry/CAD/Symbolic/StockRender/CamExport source dependencies were unchanged from that pin.

The original renderer binary stays byte-identical when using ordinary `emitWasm`; column mode changes only the generated point transform (vertical local direction, exact indexed Face.point) and 24/96 coarse interval count. Existing finite checks, first-entry scan, bracket ordering and ten bisections retained. Inputs are true Lean f64 origin words, not reconstructed from rounded UI text. Outputs are tag/padding/inside-t/outside-t 24-byte records. Every tag and each reconstructed local bracket coordinate is compared bit-for-bit to actual CAD.traceChecked; sparse raw FIELD1 values also compared. The Lean verifier decodes all candidate bytes, compares actual stock base to original and frozen, stamps actual paths against independent reference, passes candidate rays to original CAD.sampleGridWith using exact UInt64 coordinate keys, then uses original planFromGrid and compares actual typed review G-code. All six faces, signed zero, misses/clipped/bracket entries, nonfinite final sample, unsupported cosine/NaN constants, invalid extent/policy and stale-batch discard checked. No cross-platform speed claim.

## Recorded local single-run evidence (x86_64, Node v24.24.0)

| Actual field | Rays | Native original grid ms | Native frozen grid ms | Generated cold compile + copied batch ms | Warm chunked ms |
|---|---:|---:|---:|---:|---:|
| size30 stock36 | 1,296 | 95 | 51 | 2.895 | 0.312 |
| size30 stock64 | 4,096 | 372 | 187 | 2.441 | 1.195 |
| size30 CAM | 9,025 | 2,317 | 1,183 | 16.731 | 7.870 |
| size36 stock36 | 1,296 | 94 | 49 | 4.017 | 0.335 |
| size36 stock64 | 4,096 | 304 | 160 | 3.045 | 0.588 |
| size36 CAM | 12,321 | 2,777 | 1,468 | 14.441 | 7.170 |

The Node measurement includes generated module creation, input/output byte copies and 512-column chunks, not browser owner/worker IPC or Lean decoding. Cold compiler timing also checks ordinary renderer binary identity. Native frozen grid timing includes its own assembly; separately, actual checked CAM grid assembly from decoded rays took 4ms/7ms (prior size30/36), not including independent parity recomputation. Exact comparison covered 32,190 rays (60 synthetic edge rays: 8 misses, 42 clipped, 10 brackets) and 720 raw field sample values, all passed. Native actual stock-grid/stamp, CAM-grid/plan and typed review G-code parity passed both sizes. Actual stock typed request 186/94ms and CAM typed 54/105ms; stock64 stamp 4/3ms and lighting 148/147ms, CAM plan assembly 88/133ms. These remain real work outside the column kernel. Native default and browser release untouched.

Future integration must retain a strict separate column-only effect mailbox/session and fail current requests back to existing pure sampler, never publish/install stale or partial results. A successful accelerated preview is not a substitute for original pure typed review/export.
