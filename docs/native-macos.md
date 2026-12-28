# Native Progred on Apple silicon

This is a developer build, not a signed app or a standalone distribution.
The supported first gate is native ARM64 compile/link and a headless editor
smoke. An actual Cocoa/Metal window requires a graphical Mac; the graphical
verification instructions are separate below. Do not infer GPU availability
from the GitHub VM.

## Build and run

From the Progred checkout that contains this file. See also the
[native first-use guide](native-first-use.md).

```sh
make run
```

If a system prerequisite is missing, the build tells you what to install
and stops. Install [Homebrew](https://brew.sh), Xcode Command Line Tools
(or Xcode), and any missing formulas yourself:

```sh
brew install cmake ninja meson pkgconf zstd harfbuzz icu4c@78
```

With these available, Make provisions the pinned project-local build
dependencies in the ignored `.native-macos/` directory and asks Lake to
build the `progred` target. It does not install or update system packages.
Subsequent builds reuse the verified local dependency receipt and Lake's
incremental build. You can also provision or check the local build
dependencies separately:

```sh
make deps          # provision only project-local dependencies
make check-deps    # check only, no provisioning
make run           # build as needed and open the editor
```

The native executable itself selects the macOS process main thread before
Lean starts its entry point (Cocoa requires this). No environment override
or launch flag is needed. Trusted compiler subprocesses keep Lean's
ordinary headless worker execution; the GUI does not export its startup
override to them.

The window works without launch arguments. Open an existing GID through
File → Open, or convert ordinary Lean source through File → Import;
use File → Open Lean workspace to browse
a trusted source folder after launch. Use the Examples menu for the
bundled Fidget Cube, nonogram, evidence and other documents. Native Lean
source import explicitly asks for trust before compiling; no source is
elaborated merely by launching the editor.

This is a developer launcher rather than a standalone app. It works
from the usual macOS shells without sourcing any environment yourself.
It builds from its checkout and uses your current directory for file
and folder choices. It does not install Homebrew or Xcode on your behalf.

## Explicit Lake workflow

If you prefer to build from Bash instead of using the launcher:

```sh
make deps
source scripts/native-macos-env.sh
lake build progred
.lake/build/bin/progred
```

The `progred` target builds its actual imports, native objects, and the
additional Lean artifacts needed to read the shipped source workspace. It
does not build unrelated command-line or test executables. The existing
bare `lake build` remains the headless proof/library check for developers
who have not installed the graphics SDKs.

The dependency script verifies exact published checksums for Lean 4.34.0,
SDL 3.4.20, wgpu-native 29.0.1.1, and ThorVG 1.1.4. HarfBuzz and ICU are
installed by Homebrew, with the ICU ABI major pinned to 78 and their actual
versions recorded by CI. It does not replace system libraries or require
sudo. All pinned downloads and compiled dependencies go in `.native-macos/`
(or one explicit absolute `PROGRED_MACOS_DEPS` directory, shareable by
checkouts using the same recipe). Only a verified setup writes the local
receipt; missing or changed pinned dependency files trigger local setup
instead of blindly trusting a cached installation. Homebrew packages
are never installed or upgraded by the build. ThorVG is
compiled with `-Dengines=wg -Dbindings=capi`, not Homebrew's CPU-only
ThorVG formula, and dynamically links exactly the wgpu-native version
the editor uses.

The environment script sets the same header selection and runtime library
search paths. Run the built executables directly in that shell. Do not put
the DYLD path globally into shell startup or turn off SIP. The Mac graphics and text C targets include the selected native header
configuration in their build trace. If you switch to an unrelated
toolchain, use a fresh checkout or clean its Lake build first.

## Optional developer checks

These are tests, not prerequisites to launch Progred. From the checkout
in Bash, after setup:

```sh
source scripts/native-macos-env.sh
lake build progred_play progred_integrity native_deps_check
.lake/build/bin/native_deps_check
.lake/build/bin/progred_integrity
.lake/build/bin/progred_play smoke
.lake/build/bin/native_deps_check --window  # optional graphical Mac test
```

The optional final command creates a real window, calls the ordinary draw
path and closes, twice; visually confirm a filled dark panel rather than
assume a successful return proves presented pixels. For Progred itself,
inspect Retina size, text shaping, pointer placement, resize, scroll,
clipboard, direct object editing/undo, save/reopen, and closing/relaunching.
Compare a known math and nonogram edit with browser behavior. For the CAD
example, change material and size, then undo and check the resulting
preview. This is a review tool: do not interpret previews or generated
machine programs as authorization to run CNC hardware.

The GUI depends on Cocoa/Metal, whereas text/projection/graph manipulation
and compiler checks are native headless tasks. The browser is a separate
Canvas backend. The default native build uses the exact binary64 field
evaluator for supported analytic and CAM preview expressions and retains
the original pure Lean interpreter as the fallback. The optional Fidget
Rust preview is not required here.

Do not relocate only the `progred` binary: keep its sibling
`.lake/build/lib/lean` and the exact Lean runtime on PATH (or use the
absolute matching `LEAN_SYSROOT`). Missing required modules fail
startup explicitly. See [the runtime layout](runtime-layout.md). A future
relocatable package needs dylibs, license notices, validated install names,
rpaths, a launch wrapper, and the matching Lean runtime and module data.
An app bundle and distribution signing/notarization are deliberately
outside this first developer gate.
