# Development performance measurements

Measure cold startup, first useful evaluation, warm edit and undo, packed
raster handling, and build/link separately. Timings below are on one shared
development cloud machine, not guaranteed on another machine or target.

## Native Lean with Canvas transport

With the recovered Lean 4.34.0 toolchain and bounded three-CPU affinity,
two Lean threads, the actual web executable was rebuilt successfully
(164 jobs; executable link 1.1s in the build log). A no-source-change build
using the new `Spike/bench-build.sh` took 3.351s, sampled process-tree
peak 827 MiB. The original cold build elapsed was not instrumented as an
end-to-end measurement.

The `web/bench.mjs` benchmark communicates with the real local editor and
checks the changed result and normal undo each time. It reports time to
first packet, first settled evaluation, per-trial warm edit/undo, total
wire bytes, and JS scene-application time. It includes local transport and
polling, not GPU frame time. Repeated trials may reuse exact evaluation
results, so preserve individual timings.

| Example | Start response | First evaluation | Warm edit trials | Undo trials |
| --- | ---: | ---: | ---: | ---: |
| Odd squares, range 10 → 14 | 3.42s | 3.46s | 37ms median (5 trials) | 36ms median |
| Fidget cube, pure Lean 96² fallback, density 5 → 8, earlier dependencies | 0.89s | 5.85s | 5.11, 5.33s | 5.35, 5.39s |
| Same cube and fallback, isolated geometry dependency | 3.52s | 8.52s | 3.44, 3.55s | 3.48, 3.56s |

Cold startup varied with concurrent host activity; compare warm edits
under the same relevant dependencies, not the cold times across runs.
The actual analytic preview used to depend on a mixed geometry-and-CAM
validity function, unnecessarily recomputing the base shape on a density
or cutter-only edit. Separating the authored geometry validity condition
allows ordinary exact request caching to retain the unchanged analytic
render. `cad_check` verifies equal syntax closures on a density change and
different closures on size/material changes. The actual fallback renderer
was invoked only once in the latter two-edit/undo run; previously it ran
five times. Density edit latency improved roughly one third in this small
comparison; native Fidget's cheaper renderer would reduce the absolute
benefit. Full machining re-evaluation remains substantial and has not
been advertised as instantaneous.

The packed buffer and Fidget experiments are documented separately in
[compact raster](compact-raster.md) and [Fidget](fidget-backend.md). The
33,062-line checked review format and ideal swept stock are different
consumers; a renderer microbenchmark is not the time for a complete edit.

## Reproduce

```sh
LEAN_NUM_THREADS=2 PROGRED_BUILD_CPUS=0-2 bash Spike/bench-build.sh
# In another terminal:
lake env node web/server.mjs
node web/bench.mjs math 5
node web/bench.mjs cad 3
```

Use the actual machine's affinity list; omit PROGRED_BUILD_CPUS if the
platform has no taskset. For a cold build run the same script in a fresh
checkout, then repeat without changes. Sampled sum of RSS across a
process tree counts shared memory repeatedly and is not a precise unique
resident set measure.

The browser-resident Lean study is pinned to matching 32-bit artifacts,
with its own build and runtime measurements under `studies/wasm-port`.
It must not be confused with the native Canvas transport.

## Narrow import and build-input follow-up

The native CAD module now imports `Init` rather than the whole compiler;
the modules that actually use a standard-library hash map explicitly import
`Std.Data.HashMap`. All axiom guards, completion checks, editor smoke,
49-region choice checks, and authored CAD/stock tests passed in the grouped
204-job rebuild. A subsequent native Canvas run on the same host reported
odd-squares start response 457ms, first evaluated 644ms, 45ms median edit
and 38ms median undo. CAD start response 401ms, first settled result 5.26s,
density edits 4.06 and 3.51s; the pure Lean fallback was used. The startup
work is smaller, but cold timings vary with host contention and caches.

Bundled GID sources are tracked by three leaf libraries; pure protocol,
layout and proof modules no longer depend on those bytes. In an actual
root build, inserting one newline into the Fidget example (then restoring
its exact original bytes) produced:

- editor web executable rebuilt in 8.781s, restore build 5.405s;
- only menu-source leaf, mapping, outside boundary and web executable
  consumers rebuilt, rather than the prior dozens of unrelated modules;
- normal library's example parse checker directly rebuilt and passed;
- all 12 embedded source strings exactly matched the actual input files
  before/after restoration. Proof/layout modules remained cached.

The isolated Lake harness additionally verified a stale-test correctness
problem in the original broad dependency: editing a fixture could rebuild
the library but not the test executable containing the literal. The
separate fixture leaf and raw byte tracking correct that. See
[build input dependencies](build-input-dependencies.md).

The dynamic notebook environment's default is intentionally narrow:
Init, the domain prelude, and their actual dependencies. An advanced
trusted notebook that used the formerly accidental ambient metaprogram
declarations can launch the native editor with
`PROGRED_FULL_LEAN=1` to restore the full Lean import. This is a
runtime selection, not a restriction on the expression language or a
claim that every Lean declaration is always preloaded. It does not
change the separate trusted source-import frontend.
