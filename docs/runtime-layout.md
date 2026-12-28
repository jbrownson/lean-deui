# Required native runtime and local staging plan

Progred is an editor with dynamically evaluated document functions, not
a static document viewer. The ordinary editor and local native Canvas
bridge therefore require their matching domain prelude. A missing
`lib/lean/Progred/Prelude.olean`, missing Lean sysroot, or failed
transitive import produces an actionable startup error before the SDL
window is opened. Moving only the executable must not silently disable
computed projections. The explicit standalone Lean-only experiment
(`Runtime.loadCore`) does not load the domain prelude; no ordinary
editor or compiler worker selects that experiment.

The actual executable path determines the project module directory:
`<root>/bin/progred` uses `<root>/lib/lean`. The source, direct-check,
and checked equation-swap workers are self-spawned from that executable,
not found by a new PATH search. Their search path starts with the same
required project module directory, even when they change the current
directory to a trusted source workspace. An unrelated `LEAN_PATH` cannot
rescue a missing sibling Prelude. Additional trusted project dependencies
may still be supplied through Lean's normal search path.

The Lean sysroot is discovered by `LEAN_SYSROOT`, if set, or the actual
Lean toolchain selected by PATH. It needs the matching installed runtime
and module artifacts (the native developer recipe pins 4.34.0). The
runtime checks its Init/Lean root artifacts and uses Lean's real reader
to import the matching closure, retaining its version/dependency errors.
No attempt is made to download dependencies in the runtime loader.
An imported graph can still be a reading snapshot if the *source itself*
has errors, but missing installation data gets a native worker error,
not a misleading successful fallback.

## Disposable local staging test

```sh
lake build runtime_layout_check
bash tests/runtime_layout_test.sh
```

The headless probe calls the same real loader, authoritative source
import and direct compiler-check functions as Main; it has the same
self-spawn protocol, but does not link or invoke SDL. The shell harness
copies the probe into a temporary path containing spaces and stages
immutable hardlinks to the matching project module tree and Lean library.
It runs from an unrelated ordinary source workspace, with an empty PATH,
explicit absolute LEAN_SYSROOT, and no ambient LEAN_PATH. It exercises
missing Prelude even with external module paths, explicit core-only
experiment, structured worker errors, real runtime imports and dynamic
evaluation, missing transitive artifact even with ambient modules, corrupt Prelude,
invalid or undiscoverable sysroot, then native
source capture and exact ordinary Lean bytes plus actual direct check
via independently spawned children. Test assets are removed afterwards;
no installed files are overwritten. Hardlinks are a local test
optimization, not distributable artifacts.

This is not a presented native window test, package build, or proof of
all dynamic imports. Current SDL/ThorVG/WebGPU/HarfBuzz/ICU dependency
closure must still be separately verified on the distribution platform.

## Prototype distribution layout (not a release)

A relocatable development staging directory can use:

```text
Progred/
  bin/progred                 # exact native executable, interpreter support
  lib/lean/                   # exact built project module tree
  lib/                        # matching native graphics and text shared libs
  lean-runtime/lib/lean/      # matching installed Lean module/runtime tree
  run                         # local launcher sets absolute runtime paths
```

The staging launcher resolves its own absolute root, exports
`LEAN_SYSROOT=<root>/lean-runtime` and the appropriate local library
search path, then executes `bin/progred` without selecting a projection
or workspace. Its child workers inherit the same absolute runtime
environment. The runtime's strict sibling test prevents a checkout or
different installation from being used accidentally. Distribution
staging must copy immutable files, not link into a developer cache.
Default application launch should not depend on a developer shell, Git,
a compiler installation, Homebrew or internet access. An optional
explicit source toolchain is a separate developer capability.

The first manifest should conservatively retain the complete matching
project module directory (`.olean`, `.olean.private`, `.olean.server`,
`.ir`, `.ir.sig`, `.ilean`, and any other generated artifacts the
real compiler/importer uses) and the official matching Lean library.
This avoids guessing the minimal dependency closure before actual
import, runtime and worker tests. Later optimization may remove build-
only static archives or artifacts only after an independently tested
closure. Preserve module layout and exact toolchain identity; no hidden
absolute build paths or cache fallback.

Native runtime libraries are dynamically opened, so an executable
link-dependency listing alone is incomplete. The actual renderer names
are SDL3, wgpu-native, ThorVG (same shared WebGPU implementation),
HarfBuzz, and the ICU SONAME matching the headers used at compilation.
Linux needs the Vulkan loader and a compatible display/driver.
Mac needs Cocoa/Metal, Mach-O architecture and correct install names and
rpaths; a future app bundle's actual executable can use
`Contents/MacOS/progred` with modules in `Contents/lib/lean`.
Record every transitive shared-library dependency, native build version
and hash, module-tree manifest, platform architecture, fonts and
applicable dependency notices. Bundled Noto fonts are embedded in the
native executable, but their notices still need to be preserved.

Provide actual staged launch/check evidence from a fresh directory with
spaces, a clean PATH/no developer environment, no build checkout, and
offline operation; validate missing/corrupt files, cold and warm launch,
real SDL window presentation, text, clipboard/save/reopen, native source
import/check workers and quit. At the package boundary, make startup
errors visible even when the user has no terminal (e.g. launcher UI).
The current developer launch reports the precise error to its terminal,
before opening the renderer. Signing, notarization, distribution
licensing and public package delivery are deliberately not decisions
made by this local staging exercise.
