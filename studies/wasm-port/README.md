# Progred WebAssembly portability study

**Experimental, not yet a browser editor release.** The native Lean editor and native-process Canvas gallery remain the supported working demos. This study uses the exact earlier source checkpoint `2139c6b`, rather than silently claiming every later domain feature has been ported. In the publicly checkpointed branch the same exact tree is reachable at commit `672ed80abf3d0c8b4c4ef8017e23d9444fdb7e69` (Git tree `3061544a799a312d6b3274c4b9a0791cb6ce3a7d`); the prepare script verifies it.

## What has actually been verified

- The real Progred CAD declarations compiled with a matching 32-bit Lean compiler, imported into a real Chromium WebAssembly Worker, and evaluated with newly elaborated Lean code. Sphere samples returned **2.0** and **-5.0**, and Float.cos 0 returned **1.0**, with no errors.
- A known upstream 32-bit runtime bug was independently reproduced in the Emscripten Lean fork ([Lean #15530](https://github.com/leanprover/lean4/issues/15530), closed October 7, 2026). The release lines v4.33.0 and v4.34.0 still contain the initialization; current master no longer has this helper. This is corroboration, not a novel report. `string_to_list_core` set List.nil to `lean_box_uint32(0)`, which allocates a heap object on a 32-bit target. List.nil instead needs immediate `lean_box(0)`. [The one-line source patch](aot-spike/string-list-nil.patch) replaces exactly that initialization. Runtime tests check empty, ASCII, combining accent and ZWJ emoji text, exact Unicode scalars, tagged immediate nil, and String↔List round-trip. Original runtime fails all four; corrected native i386 interposition test and corrected Wasm static runtime pass all four. No upstream fix or protected proof is asserted.
- Replacing the single corrected runtime object in the exact CI archive allowed real Lean-generated AOT code that previously failed with `std::bad_alloc` to produce `["abc"]` and `["one ", "two ", "three"]` and exit cleanly.
- Re-linking the actual compiler with the corrected runtime and the fork's slim export manifest succeeded. Actual Chromium Worker also dynamically elaborated those String/List functions, then changed code and recompiled in the resident environment. Cold and warm diagnostics were verified, no errors.

## Measured feasibility (same hosted 32-bit toolchain; not production benchmarks)

| Test | Observation |
|---|---:|
| Earlier raw compiler CAD Worker, full public Lean+CAD import, lazy individual files including IR signatures | 500.39s cold compilation |
| Earlier raw compiler CAD in Node | 212.139s cold import; 141ms cached check (meta-import restriction on direct eval in that older control) |
| Corrected slim compiler shell link, 2 pinned CPUs, capped 2500MB Node heap, -O1 profiling build | 16.366s; peak single-process RSS 874.16MiB; sampled aggregate RSS 802.42MiB |
| Corrected slim browser runtime initialization, streamed 35.1MB gzip Init bundle | 2.98s |
| Corrected slim browser first dynamic String/List compile, 629 imported modules | 6.84s |
| Corrected slim browser changed-source compile, same cached environment | 93.8ms |
| Corrected slim browser page-to-both results | 9.92s |
| Corrected slim browser process-tree peak sampled RSS (Init) | 1284.92MiB; peak single process 862.91MiB |
| Corrected slim browser runtime initialization, 188MB streamed gzip CAD bundle | 6.87s |
| Corrected slim browser cold CAD import and compile, 2309 imported modules | 14.04s |
| Corrected slim browser warm CAD changed-source compile | 22.51ms |
| Corrected slim browser page-to-both CAD results | 20.95s |
| Corrected slim browser process-tree peak sampled RSS (CAD) | 2001.11MiB; peak single process 1581.96MiB |

The cold CAD/Init cases are not directly comparable: different import closures, export manifests, runtime bug, and file delivery. There is no full-editor performance claim. The thin link used 16,928 core export stems rather than 104,678. It produced roughly 100MB Wasm with profiling names and 3.6MB JS, gzip tar of both ~18MB. A production link should measure optimized size separately. Lazy-file HTTP request overhead, compiled environment construction, and dynamic evaluation are distinct. The fork supports build/function-table-paired snapshots; an optimized AOT editor plus cached narrow Prelude runtime remains attractive.

## Reproduce

Linux x86_64, Python 3, fontTools, Node, CMake, curl/git/tar/zstd, GNU binutils, patch, Playwright for the optional headless browser test. Scripts isolate all output under the study, not desktop source. CI binaries are public **temporary artifacts** (expiry possible); if unavailable rebuild exact fork or forward-port the narrow one-line patch to a pinned current version. Do not mix 64-bit oleans or different Wasm/native ABI.

1. `bash recovery/prepare-project.sh /path/to/lean-deui` reconstructs 2139c6b and applies exact old-Lean compatibility edits, adds actual session boundaries. Review compatibility.py and temporary text backend; both isolated. The default applies a verified CAD import-only reduction from Lean to Init; set WASM_NARROW_CAD=0 to reconstruct the original import closure.
2. `bash recovery/fetch-toolchains.sh both`, `bash recovery/fetch-i386.sh`, `bash recovery/fetch-emsdk.sh`. The exact fork is cauli/lean4 `5d697411f611214daee70d86b50613b25370d187`, v4.33.0-pre, CI run `40356593359`, matching native 32-bit and Wasm artifacts. Emscripten release 4.0.22 / hash `bebaf7e50e31865b0724f17eaa52e161e2dfef5a`. Desktop uses 4.34.0; this spike explicitly pins both host and Wasm to the same older compiler. Native wrapper uses QEMU when the host can't directly execute i386.
3. `bash recovery/fix-runtime.sh` applies patch and replaces only object.cpp.o in a copied libleanrt.a. `bash recovery/build-libuv.sh` builds fork's patched v1.48.0 libuv using same SDK/thread/EH flags. Verify native runtime with `bash recovery/verify-i386-runtime.sh` and Wasm with `bash recovery/verify-wasm-runtime.sh`.
4. `python3 recovery/measured.py bash recovery/relink-fixed-shell.sh` links corrected slim compiler. **Do not run multiple memory-heavy links concurrently.** Script caps Node heap and compiler cores.
5. `python3 browser-spike/prepare-manifests.py; python3 browser-spike/pack.py init`. The package preserves .ir.sig sidecars: fork's readIRPartsOfMod otherwise refuses to read .ir; missing files yield extern stubs, not a working interpreter. `bash recovery/fetch-chromium.sh` obtains official Linux Debian headless package if no browser available. Set CHROMIUM to existing executable if desired. Then:
   ```sh
   WASM_PAGE='probe.html?kind=init&assetBase=/aot-spike/fixed-shell' \
     python3 recovery/measured.py python3 browser-spike/run.py
   ```
   Also repeat with actual Progred CAD code:
   ```sh
   bash recovery/prepare-cad-control.sh
   python3 browser-spike/prepare-manifests.py
   python3 browser-spike/pack.py cad
   WASM_PAGE='probe.html?kind=cad&assetBase=/aot-spike/fixed-shell' \
     python3 recovery/measured.py python3 browser-spike/run.py
   ```
   Cold CAD sample results are 2, -5, 1; warm changed declaration returns 3, -5, 1. The 188MB gzip library expands to ~447MB in 6,927 files.

   This serves COOP/COEP for SharedArrayBuffer, streams gzip/USTAR into Emscripten FS, uses actual browser Worker. Check changed source and exact verified diagnostics, not just IO return tag. Browser assets have 25MiB deployment limits on some static hosts; split archive by compressed bytes and expose a ReadableStream to stream-archive.js rather than buffering the full uncompressed library.

## Narrower runtime import (verified proof compilation)

The CAD module only requires Init. Changing `import Lean` to `import Init` compiled with the pinned 32-bit compiler without any edits to theorem statements or bodies, including the later expanded CAD implementation. The complete dynamic Prelude dependency chain then uses roughly 665 project and standard-library modules rather than the ~2,309 full Lean modules. A preliminary source DAG manifest contains ~325MiB of private metadata and IR files (versus ~1.28GiB for full editor). The same actual CAD browser control was verified on both full and narrowed import closures:

| CAD cold/warm test | Full Lean import | Narrow Init import |
|---|---:|---:|
| Streamed gzip bundle | 188 MB | 35.3 MB |
| Imported modules | 2,309 | 630 |
| Runtime ready | 6.87s | 3.26s |
| Cold import and dynamic compile | 14.04s | 7.17s |
| Changed declaration (warm) | 22.51ms | 68.50ms |
| Page-to-both verified results | 20.95s | 10.55s |
| Peak sampled browser aggregate RSS | 2001.11 MiB | 1269.55 MiB |

Both evaluate exactly 2, -5 and 1, then 3, -5 and 1. Same corrected slim compiler, single runs under comparable concurrent host workload, not a statistical speed benchmark. Reproduce via `WASM_PAGE='probe.html?kind=cadnarrow&assetBase=/aot-spike/fixed-shell'` after prepare-cad-control. The earlier snapshot's first usable frame was subsequently measured in CI, below. `recovery/cad-narrow-import.patch` records the exact one-line change.

## Actual editor route (historical snapshot verified)

`python3 recovery/measured.py python3 build32.py -j 2 --emit-c Progred.WasmExecutable` compiles the existing proof closure and C code; no theorem statements weakened or sorry introduced. Native source legacy non-module imports require a private environment: the fork's ordinary raw compiler forces public exported level. HostBootstrap caches actual private legacy editor environment for experiment; production AOT host starts the genuine narrower Prelude runtime. Invoke `python3 browser-spike/prepare-manifests.py; python3 browser-spike/pack.py editor` for raw compiler mode or `python3 browser-spike/pack.py aot` for the exact dynamic Prelude metadata of the AOT editor. Browser editor harness uses original scene/event packet decoder and actual GID notebook. It attempts click value 10 → 14, eval 165 → 455, export actual GID, and undo back to original state. **The earlier snapshot's complete editor regression passed in Chromium on the GitHub Actions run below.**

AOT candidate: `python3 aot-spike/compile-objects.py`, then serialized `python3 recovery/measured.py bash recovery/link-aot-app.sh`; it selects slim core stems and adds real compiled application symbols. AOT app entrypoints are original Lean editor session start/step, not a reimplemented UI/model in JS. Run browser harness `WASM_PAGE='editor.html?aot=1' python3 browser-spike/run.py` once app + archive exist. Native disk replace effect stub fails if invoked; actual browser uses only in-memory files. Production must use exact HarfBuzz/ICU shaping (see text-port) and match application/runtime ABI/module artifacts. The temporary pure Lean glyph and break adapter is explicitly not text parity.

Forward-port: overlay only source changes since 2139c6b and rebuild impacted dependencies, preserving native existing workflow. Later source import, native Fidget, additive slicing, or other domains need targeted validation. No browser claim for those modules at this checkpoint.

## Reproducible CI (experimental; verified historical editor snapshot)

The branch-scoped [WebAssembly workflow](../../.github/workflows/progred-wasm.yml) runs the pinned historical editor snapshot on a standard Linux runner, records compiler/runtime/link memory and elapsed time, and caches only content-verified compiler outputs. It uses direct i386 execution when available, otherwise QEMU. The source snapshot, native and Wasm artifacts, and toolchain version are explicit; no proof changes or secrets are needed. The workflow publishes the runnable editor artifact only if Chromium verifies real editing, evaluation, canonical GID export and exact undo, and retains diagnostic logs on failure. This establishes the earlier historical snapshot, not yet the current expanded editor, in Wasm.

After a successful run, download and extract the `progred-wasm-editor` artifact, run `python3 browser-spike/serve.py` from its root, and open the address printed by the server. The local server supplies the cross-origin isolation headers required by Wasm shared memory. The browser uses the actual compiled editor—not a JavaScript substitute. Artifacts are experimental and expire after three days; final deployment is distinct from CI verification.

### Verified run (2026-12-26)

[GitHub Actions run 52019441748](https://github.com/jbrownson/lean-deui/actions/runs/52019441748), commit `0dbcc195a9c807d89147b3f8984f51444a2b8227`, built and tested the actual editor. The earlier run 52018797874 compiled 67 of 72 modules, then the fork's `simp` left the reflexive ByteArray equality unsolved; `<;> rfl` completed the unchanged theorem. The retry reused all 67 verified cache entries and compiled the remaining five in 31.148s. All 72 succeeded. The original cold 67-module build consumed 221.517s and peaked at 2,149 MiB aggregate sampled RSS. The native i386 compiler ran directly on the CI executor, not via QEMU.

| Verified Chromium result | Time |
|---|---:|
| Slim corrected compiler link | 15.975s |
| AOT editor object compilation | 76.75s |
| AOT editor link (25,075 exported symbols) | 12.279s |
| Runtime ready | 4.292s |
| First actual canvas frame | 13.813s |
| First settled frame | 14.900s |
| Structured edit and evaluation | 235.940ms |
| Undo and evaluation | 209.815ms |

The harness selected the actual literal 10, sent editing events to replace it with 14, verified the result changed from 165 to 455, checked the exact canonical GID changed to contain the little-endian encoding of 14 and became dirty, then verified undo restored the original byte-for-byte and cleared the dirty flag. It captured real frames before the edit, after the edit, and after undo. Browser aggregate sampled RSS peaked at 2,158 MiB. The AOT metadata manifest has 665 modules / 3,301 files / 341,178,196 uncompressed bytes. The downloadable artifact contains 114,934,736-byte Wasm, 157,732,755-byte gzip metadata, and the actual editor host and document. **This remains an experimental historical checkpoint with temporary unshaped text**, not a browser validation of the expanded CAD/CAM, Lean/Slim projection or other domains. No deployment or public domain changes were made.

### Current expanded source profile (pending CI verification)
Use `PROGRED_WASM_PROFILE=current bash recovery/prepare-project.sh` to reconstruct pinned native snapshot `c6f3f2252dfd396efe005465c267bc69faa5a5b8` (tree `1851adfb481cc920e6ff5d1ddb30f2be663415c3`). The local default and manual CI baseline profile still reproduce the historical proof. Branch pushes build the current profile and its unchanged Slim kernel/guard tests, then require the actual current math edit/undo and fidget-cube notebook edit, typed field, offline G-code, real raster and canonical GID undo checks. Fidget Rust/native rendering is unavailable in this target; it explicitly uses the existing labeled pure Lean reference fallback (capped at 96) and temporary unshaped text adapter. No machine is connected and no G-code is executed. The current profile remains unverified until its own CI passes.
