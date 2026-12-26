# Native build boundary experiment

This is an isolated Lean 4.34.0 experiment, not a migration of the editor.
The branch-only native CI also measures a real headless editor/proof build
and tests the raw embedded-font dependency.

Run the two experiments from a fresh checkout with the pinned Lean toolchain,
a C compiler, and HarfBuzz/ICU development headers:

```sh
LEAN_NUM_THREADS=2 python3 -u Spike/native-font-deps.py --out native-build-results/font --require-cold
LEAN_NUM_THREADS=2 python3 -u studies/native-build-scaling/measure.py --out native-build-results/modules --fanout 8 24
```

The font regression replaces each bundled font at its existing path with the
other bundled valid font, separately, then restores its exact original bytes.
It checks that the native object and linked executable actually contain the
new font data, actual shaped widths change as expected, the unrelated native
objects and every Lean proof/module artifact remain unchanged, and the warmed
build reports no Lean recompilations. Native archive/relink work is expected.
The final runtime-import check exercises both the narrow default and trusted
full-Lean opt-in. The source tree is restored even after a failed check.

The module study generates equivalent temporary packages with two layouts:
ordinary legacy modules, and new-module public APIs/private imports behind a
fan-out of consumers. The proof and native/dynamic host harness is held
constant. Each build starts cold and then measures a no-op, a public
function body-only change, a separate internal offset implementation change,
an ABI change adding a defaulted field to a public request record (unchanged
consumer source), and a final no-op. Each stage checks exact native branch
results, a fresh narrow dynamic Lean environment evaluating the API, and
axiom-free lower-bound proofs. A failure of dynamic import/evaluation is a
compatibility result, not a reason to disable the check.

JSON and individual build logs separate wall time, elaborated modules,
native object work, linking, and changed public/private oleans. The source
edit sets and results are checked independently; timings are measurements,
not extrapolations to every large app. The experiment tests whether public/private module boundaries actually reduce rebuilds rather than assuming a benefit.
No build-artifact cache is restored for the cold measurements.

## Verified result (2026-12-26)

[Actions run 52022697206](https://github.com/jbrownson/lean-deui/actions/runs/52022697206) passed the actual native cold/no-op, both font substitutions/restorations, runtime-import, editor smoke and embedded source tests, and every isolated module-boundary case. The prior independent native font run also passed; the first scale-study attempt only failed due to a generated `if ... do` syntax typo, corrected without changing the experiment.

Measured Lean elaboration jobs / wall seconds (standard Linux runner, 2 Lean threads):

| Fan-out | Change | Legacy | Module |
|---:|---|---:|---:|
| 8 | Body only | 11 / 2.88s | 3 / 2.08s |
| 8 | Internal leaf | 12 / 2.99s | 3 / 2.08s |
| 8 | Record ABI | 11 / 3.18s | 11 / 3.18s |
| 24 | Cold | 28 / 5.25s | 28 / 5.05s |
| 24 | No-op | 0 / 0.37s | 0 / 0.37s |
| 24 | Body only | 27 / 4.19s | 3 / 2.08s |
| 24 | Internal leaf | 28 / 4.38s | 3 / 2.18s |
| 24 | Record ABI | 27 / 4.99s | 27 / 5.10s |

All static and fresh dynamic typed evaluations passed, along with exact source edit sets and proof checks. These isolated measurements show that private module boundaries can prevent unnecessary downstream elaboration in this workload. ABI changes still invalidate consumers as expected. They do not establish whole-editor scaling or justify a blind broad module migration. A future migration should select one bounded leaf/interface at a time and measure actual artifact and runtime-elaboration effects.
