#!/usr/bin/env bash
set -euo pipefail
[[ "$(uname -s)" == Darwin && "$(uname -m)" == arm64 ]] || {
  echo "This installer is for native Apple silicon only" >&2; exit 1;
}
for tool in brew cmake ninja meson pkg-config zstd shasum curl unzip; do
  command -v "$tool" >/dev/null || { echo "Missing dependency: $tool" >&2; exit 1; }
done
# No sudo, system symlink, or edits to Homebrew's cellar. Build in a
# versioned local prefix and explicitly choose the corresponding headers/libs.
root="$(cd "$(dirname "$0")/.." && pwd)"
base="${PROGRED_MACOS_DEPS:-$root/.native-macos}"
mkdir -p "$base"
base="$(cd "$base" && pwd)"
prefix="$base/prefix"
mkdir -p "$base/downloads" "$base/src" "$prefix/lib/pkgconfig"
fetch() {
  local url="$1" sha="$2" dest="$3"
  if [[ ! -f "$dest" ]]; then
    curl -fL --retry 3 -o "$dest.partial" "$url"
    mv "$dest.partial" "$dest"
  fi
  printf '%s  %s\n' "$sha" "$dest" | shasum -a 256 -c -
}
fetch https://github.com/leanprover/lean4/releases/download/v4.34.0/lean-4.34.0-darwin_aarch64.tar.zst \
  69f263fa6e21bbc2466bbfb1affcd92479ee2714c883a07de548e099a5922932 "$base/downloads/lean.tar.zst"
fetch https://github.com/libsdl-org/SDL/releases/download/release-3.4.20/SDL3-3.4.20.tar.gz \
  f3bb06f55bed9557227a700af2ea62e49497ebdf58037732a731a5fb3ef8581f "$base/downloads/sdl.tar.gz"
fetch https://github.com/gfx-rs/wgpu-native/releases/download/v29.0.1.1/wgpu-macos-aarch64-release.zip \
  a5797a37b1adf720bcd5dcffb291edbbd5b7b14be0a3874c28e6393a655a7a3e "$base/downloads/wgpu.zip"
fetch https://github.com/thorvg/thorvg/archive/refs/tags/v1.1.4.tar.gz \
  efd8162187992d2ab33851a6da1668f05e2b5e725b307b344d2c1bdff44d7b0d "$base/downloads/thorvg.tar.gz"
# Extract once per local prefix; never silently accept a different toolchain.
if [[ ! -x "$base/lean/bin/lean" ]]; then
  mkdir -p "$base/lean"
  zstd -dc "$base/downloads/lean.tar.zst" | tar -xf - --strip-components 1 -C "$base/lean"
fi
"$base/lean/bin/lean" --version | grep -F '4.34.0'
tar -xzf "$base/downloads/sdl.tar.gz" -C "$base/src"
tar -xzf "$base/downloads/thorvg.tar.gz" -C "$base/src"
# Use only shared wgpu to prevent ThorVG from embedding a second independent
# copy of WebGPU objects while the editor dynamically opens another.
unzip -oq "$base/downloads/wgpu.zip" 'include/*' 'lib/libwgpu_native.dylib' -d "$prefix"
test -f "$prefix/include/webgpu/webgpu.h"
test -f "$prefix/lib/libwgpu_native.dylib"
cat > "$prefix/lib/pkgconfig/wgpu_native.pc" <<EOF
prefix=$prefix
exec_prefix=\${prefix}
libdir=\${prefix}/lib
includedir=\${prefix}/include
Name: wgpu_native
Description: pinned native WebGPU implementation
Version: 29.0.1.1
Libs: -L\${libdir} -lwgpu_native
Cflags: -I\${includedir}
EOF
cmake -S "$base/src/SDL3-3.4.20" -B "$base/sdl-build" -G Ninja \
  -DCMAKE_INSTALL_PREFIX="$prefix" -DCMAKE_INSTALL_LIBDIR=lib \
  -DCMAKE_BUILD_TYPE=Release -DSDL_SHARED=ON -DSDL_STATIC=OFF \
  -DSDL_FRAMEWORK=OFF -DSDL_TESTS=OFF -DSDL_TEST_LIBRARY=OFF
cmake --build "$base/sdl-build" --parallel 2
cmake --install "$base/sdl-build"
export PKG_CONFIG_PATH="$prefix/lib/pkgconfig"
[[ "$(pkg-config --modversion wgpu_native)" == 29.0.1.1 ]]
# Do not use the Homebrew ThorVG formula, which builds its CPU engine.
# This source builds the actual WebGPU engine and C bindings.
if [[ ! -d "$base/thorvg-build/meson-private" ]]; then
  meson setup "$base/thorvg-build" "$base/src/thorvg-1.1.4" \
    --prefix="$prefix" --libdir=lib -Dbuildtype=release \
    -Ddefault_library=shared -Dengines=wg -Dbindings=capi \
    -Dextra=lottie_exp
else
  meson configure "$base/thorvg-build" -Dengines=wg -Dbindings=capi \
    -Ddefault_library=shared -Dextra=lottie_exp
fi
meson compile -C "$base/thorvg-build" -j 2
meson install -C "$base/thorvg-build"
for library in libSDL3.0.dylib libwgpu_native.dylib libthorvg-1.1.dylib; do
  test -f "$prefix/lib/$library"
  lipo "$prefix/lib/$library" -verify_arch arm64
  otool -L "$prefix/lib/$library"
done
# The ThorVG library must link the same dynamic WebGPU implementation.
otool -L "$prefix/lib/libthorvg-1.1.dylib" | grep -F libwgpu_native.dylib
brew list --versions harfbuzz icu4c@78
test -f "$(brew --prefix harfbuzz)/lib/libharfbuzz.0.dylib"
test -f "$(brew --prefix icu4c@78)/lib/libicuuc.78.dylib"
echo "Native dependency prefix: $prefix"
