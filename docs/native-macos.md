# Native Progred on Apple silicon

This is a developer build, not a signed app or a standalone distribution.
The supported first gate is native ARM64 compile/link and a headless editor
smoke. An actual Cocoa/Metal window requires a graphical Mac and is checked
separately below. Do not infer GPU availability from the GitHub VM.

## Build

Use the Progred checkout containing this document. Install Xcode Command Line
Tools (or Xcode), and Homebrew. Then in Bash from the project root:

```sh
brew install cmake ninja meson pkgconf zstd harfbuzz icu4c@78
bash scripts/native-macos-deps.sh
source scripts/native-macos-env.sh
lake build progred progred_play progred_lean progred_integrity native_deps_check
.lake/build/bin/native_deps_check
.lake/build/bin/progred_integrity
.lake/build/bin/progred_play smoke
```

The dependency script verifies exact published checksums for Lean 4.34.0,
SDL 3.4.20, wgpu-native 29.0.1.1, and ThorVG 1.1.4. HarfBuzz and ICU are
installed by Homebrew, with the ICU ABI major pinned to 78 and their actual
versions recorded by CI. It does not replace system libraries or require
sudo. All downloaded and compiled dependencies go in `.native-macos/`
(or one explicit absolute `PROGRED_MACOS_DEPS` directory). ThorVG is
compiled with `-Dengines=wg -Dbindings=capi`, not Homebrew's CPU-only
ThorVG formula, and dynamically links exactly the wgpu-native version
the editor uses.

The environment script sets the same header selection and runtime library
search paths. Run the built executables directly in that shell. Do not put
the DYLD path globally into shell startup or turn off SIP. If a build was
already made with different headers or another toolchain, use a fresh
checkout or clean its Lake build before switching SDKs.

## Launch and review

```sh
source scripts/native-macos-env.sh
.lake/build/bin/native_deps_check --window  # real GPU/window; must be a graphical Mac
.lake/build/bin/progred --slim examples/odd-squares.gid
.lake/build/bin/progred examples/fidget-cube.gid
.lake/build/bin/progred --slim --source-root .  # trusted implementation-source workspace
```

The optional first command creates a real window, calls the ordinary draw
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
`.lake/build/lib/lean` and the exact Lean runtime on PATH. A future
relocatable package needs dylibs, license notices, validated install names,
rpaths, a launch wrapper, and the matching Lean runtime and module data.
An app bundle and distribution signing/notarization are deliberately
outside this first developer gate.
