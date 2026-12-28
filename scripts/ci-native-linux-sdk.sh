#!/usr/bin/env bash
# CI-only SDK recipe. Never called by the developer launcher.
set -euo pipefail
[[ "${GITHUB_ACTIONS:-}" == true && -n "${RUNNER_TEMP:-}" ]] || {
  echo "This recipe is for the ephemeral GitHub Actions runner, not developer setup." >&2
  exit 1
}
[[ "$(uname -s)" == Linux && "$(uname -m)" == x86_64 ]]
base="$RUNNER_TEMP/progred-linux-sdk"
prefix="$base/prefix"
mkdir -p "$base/downloads" "$base/src" "$prefix/lib/pkgconfig"

fetch() {
  local url="$1" digest="$2" dest="$base/downloads/$3"
  if [[ ! -f "$dest" ]]; then
    curl --fail --location --retry 3 --output "$dest.partial" "$url"
    printf '%s  %s\n' "$digest" "$dest.partial" | sha256sum -c -
    mv "$dest.partial" "$dest"
  fi
  printf '%s  %s\n' "$digest" "$dest" | sha256sum -c -
}
# Source archive hashes match native macOS's already pinned recipe.
# SDL and wgpu binary asset hashes additionally match the upstream release
# expanded-assets manifests. No mutable latest tag or source checkout.
fetch https://github.com/libsdl-org/SDL/releases/download/release-3.4.20/SDL3-3.4.20.tar.gz \
  f3bb06f55bed9557227a700af2ea62e49497ebdf58037732a731a5fb3ef8581f SDL.tar.gz
fetch https://github.com/gfx-rs/wgpu-native/releases/download/v29.0.1.1/wgpu-linux-x86_64-release.zip \
  95a4d90c071005a98d03eab348beaa6b07e16eb00d1dcdb9f8348f75eb97ec5a wgpu.zip
fetch https://github.com/thorvg/thorvg/archive/refs/tags/v1.1.4.tar.gz \
  efd8162187992d2ab33851a6da1668f05e2b5e725b307b344d2c1bdff44d7b0d thorvg.tar.gz

tar -xzf "$base/downloads/SDL.tar.gz" -C "$base/src"
tar -xzf "$base/downloads/thorvg.tar.gz" -C "$base/src"
# The shared copy is the one used by both the editor and ThorVG.
unzip -oq "$base/downloads/wgpu.zip" 'include/*' 'lib/libwgpu_native.so' -d "$prefix"
test -s "$prefix/include/webgpu/webgpu.h"
test -s "$prefix/include/webgpu/wgpu.h"
test -s "$prefix/lib/libwgpu_native.so"
cat > "$prefix/lib/pkgconfig/wgpu_native.pc" <<PC
prefix=$prefix
exec_prefix=\${prefix}
libdir=\${prefix}/lib
includedir=\${prefix}/include
Name: wgpu_native
Description: pinned native WebGPU implementation
Version: 29.0.1.1
Libs: -L\${libdir} -lwgpu_native
Cflags: -I\${includedir}
PC
export PKG_CONFIG_PATH="$prefix/lib/pkgconfig"
export LD_LIBRARY_PATH="$prefix/lib"
[[ "$(pkg-config --modversion wgpu_native)" == 29.0.1.1 ]]
# X11 is explicitly required for Xvfb. No dummy/offscreen video fallback.
cmake -S "$base/src/SDL3-3.4.20" -B "$base/sdl-build" -G Ninja \
  -DCMAKE_INSTALL_PREFIX="$prefix" -DCMAKE_INSTALL_LIBDIR=lib \
  -DCMAKE_BUILD_TYPE=Release -DSDL_SHARED=ON -DSDL_STATIC=OFF \
  -DSDL_X11=ON -DSDL_WAYLAND=OFF -DSDL_VULKAN=ON \
  -DSDL_TESTS=OFF -DSDL_TEST_LIBRARY=OFF
cmake --build "$base/sdl-build" --parallel 2
cmake --install "$base/sdl-build"
[[ "$(pkg-config --modversion sdl3)" == 3.4.20 ]]
meson setup "$base/thorvg-build" "$base/src/thorvg-1.1.4" \
  --prefix="$prefix" --libdir=lib --buildtype=release --wrap-mode=nodownload \
  -Ddefault_library=shared -Dengines=wg -Dbindings=capi -Dextra=lottie_exp
meson compile -C "$base/thorvg-build" -j 2
meson install -C "$base/thorvg-build"
# Verify the renderer's actual loader names, not just installed files
# or a successful compiler return. Same dynamic wgpu library, no static
# duplicate, and no unresolved transitive runtime dependencies.
for name in libSDL3.so.0 libwgpu_native.so libthorvg-1.so.1; do
  test -s "$prefix/lib/$name"
  file "$prefix/lib/$name"
  readelf -h "$prefix/lib/$name" | grep -F 'Advanced Micro Devices X86-64'
  ldd "$prefix/lib/$name" | tee "$base/$name.ldd"
  ! grep -F 'not found' "$base/$name.ldd"
done
readelf -d "$prefix/lib/libthorvg-1.so.1" | grep -F 'libwgpu_native.so'
grep -F "$prefix/lib/libwgpu_native.so" "$base/libthorvg-1.so.1.ldd"
echo "Pinned Linux SDK: $prefix"
