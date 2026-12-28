# Native Progred on x86-64 Linux

This is the native developer launch, not a packaged application. See the
[native first-use guide](native-first-use.md) once the window opens.
Apple silicon uses [a separate setup](native-macos.md). Windows, Intel
Mac and Linux ARM64 are not supported by the launcher at present.

## Install prerequisites yourself

- A C toolchain (compiler/linker, libc headers), GNU Make, Python 3.
- The exact Lean toolchain named in `lean-toolchain`, including Lake.
  With elan, explicitly install it first: `elan toolchain install leanprover/lean4:v4.34.0`.
  The launcher uses the already-installed toolchain, not the elan download proxy.
- HarfBuzz development headers and matching shared library, ICU
  development headers and matching shared library.
- SDL **3.4.20**, wgpu-native **29.0.1.1**, ThorVG **1.1.4** built with
  the WebGPU engine and C API (`-Dengines=wg -Dbindings=capi`), linked to
  the same shared wgpu-native version. These versions match the native
  renderer's pinned Mac recipe. Build or install them separately.
- A Vulkan loader and a working Vulkan driver (hardware, or a software
  implementation for testing); an X11 or Wayland graphical session.

Distribution packages for generic prerequisites on Debian/Ubuntu include
`build-essential`, `make`, `python3`, `libharfbuzz-dev`, `libicu-dev`,
`libvulkan1` and a suitable driver. Package names and availability vary.
The specialized graphics SDK versions above may need manual installation;
a CPU-only ThorVG library is not a substitute for the WebGPU build.

If the graphics SDK is installed in a non-system prefix, it can have
`include/SDL3/SDL.h`, `include/webgpu/webgpu.h`,
`include/thorvg-1/thorvg_capi.h`, and shared libraries in `lib/` or
`lib64/` (including `libSDL3.so.0`, `libwgpu_native.so`,
`libthorvg-1.so.1`). Set `PROGRED_LINUX_SDK` to its existing absolute
path. Existing explicit compiler/loader paths are retained. This is
an optional SDK configuration, not an editor argument. It may point
to a manually installed SDK under the checkout's ignored `.lake/`
build directory; Progred does not create or alter that SDK.

## Launch

```sh
make check-deps   # read-only, reports missing or incompatible components
make deps         # same read-only check; no Linux downloads/installation
make run          # build only progred as needed and open the native editor
```

Neither check uses the network, a package manager, sudo, nor creates
build outputs. The check validates header availability, actual C API
compilation without writing any output, dynamic library names and
representative entry points. It does **not** prove driver support,
version identity or successful window presentation. Use the pinned
graphics versions and their matching headers/libraries. Lake's native
C objects track the selected SDK header metadata and include paths.
Ordinary builds write their artifacts under `.lake/build`.

Open a document with File → Open (GID), Import (ordinary Lean, with
explicit trust), or the Examples menu. No launch arguments or projection
mode are needed.

For a manual direct Lake workflow, source the same Linux environment:

```sh
source scripts/native-linux-env.sh
lake build progred
.lake/build/bin/progred
```

## Graphical acceptance

A separate private-display regression runs actual SDL input, clipboard,
pixel comparisons and saved documents, rather than reconstructing a scene
headlessly. With an installed Vulkan software or hardware driver and
Xvfb, xdotool, ImageMagick, and GNU timeout:

```sh
source scripts/native-linux-env.sh
lake build progred progred_integrity
bash Spike/window.sh
```

The launcher check and shell-flow fixtures do not substitute for this test.
An opt-in [graphical CI workflow](../.github/workflows/progred-native-linux-graphical.yml)
stages the pinned SDK in the ephemeral runner and is designed to capture
actual no-argument launch and tour pixels on a private Mesa software Vulkan
display before running the existing regression. It is intentionally
dispatch-only until an actual hosted run validates the complete recipe.
The application's native graphical Linux launch remains to be verified
on a fresh machine with the complete SDK and these tools. Prior headless
editor/domain checks do not imply a presented window. The developer
launcher is not an installer or relocatable package.
