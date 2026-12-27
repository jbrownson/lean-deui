#!/usr/bin/env bash
set -euo pipefail
mode=install
case "${1:-}" in
  "") ;;
  --ensure) mode=ensure; shift ;;
  --check) mode=check; shift ;;
  *) echo "Usage: $0 [--ensure|--check]" >&2; exit 2 ;;
esac
[[ $# == 0 ]] || { echo "Usage: $0 [--ensure|--check]" >&2; exit 2; }
[[ "$(uname -s)" == Darwin && "$(uname -m)" == arm64 ]] || {
  echo "This installer is for native Apple silicon only" >&2; exit 1;
}
for tool in brew cmake ninja meson pkg-config zstd shasum curl unzip lipo otool; do
  command -v "$tool" >/dev/null || { echo "Missing dependency: $tool" >&2; exit 1; }
done
# No sudo, system symlink, or edits to Homebrew's cellar. Build in a
# versioned local prefix and explicitly choose the corresponding headers/libs.
root="$(cd "$(dirname "$0")/.." && pwd -P)"
if [[ "$(cat "$root/lean-toolchain")" != leanprover/lean4:v4.34.0 ]]; then
  echo "lean-toolchain and the pinned Mac dependency recipe disagree; update the recipe for the selected Lean release." >&2
  exit 1
fi
base="${PROGRED_MACOS_DEPS:-$root/.native-macos}"
[[ "$base" == /* ]] || { echo "PROGRED_MACOS_DEPS must be an absolute directory path." >&2; exit 1; }
if [[ "$mode" == check && ! -d "$base" ]]; then
  echo "Native build dependencies have not been provisioned. Run make deps." >&2
  exit 1
fi
[[ "$mode" == check ]] || mkdir -p "$base"
base="$(cd "$base" && pwd -P)"
prefix="$base/prefix"
stamp="$base/.ready-v1"
hb="$(brew --prefix harfbuzz)"
icu="$(brew --prefix icu4c@78)"
for text_file in "$hb/include/harfbuzz/hb.h" "$hb/lib/libharfbuzz.0.dylib" \
    "$icu/include/unicode/ubrk.h" "$icu/include/unicode/utext.h" "$icu/lib/libicuuc.78.dylib"; do
  [[ -s "$text_file" ]] || {
    echo "Homebrew text dependency missing: $text_file. Try brew reinstall harfbuzz icu4c@78." >&2
    exit 1
  }
done

lean_files=("$base/lean/bin/lean" "$base/lean/bin/lake"
  "$base/lean/include/lean/lean.h" "$base/lean/lib/lean/Init.olean"
  "$base/lean/lib/lean/Lean.olean")
lean_ready() {
  local file
  for file in "${lean_files[@]}"; do [[ -s "$file" ]] || return 1; done
  [[ -x "$base/lean/bin/lean" && -x "$base/lean/bin/lake" ]] &&
    lipo "$base/lean/bin/lean" -verify_arch arm64 &&
    lipo "$base/lean/bin/lake" -verify_arch arm64 &&
    "$base/lean/bin/lean" --version | grep -Eq 'version 4\.34\.0([, )]|$)'
}

# This is a setup receipt, not a substitute for the pinned archive checks.
# Only a completed installation writes it. Include the actual recipe bytes,
# canonical install path and the metadata of critical installed files, so
# a missing or changed header/library/toolchain invalidates the fast path.
# Hashing the recipe by content lets two checkouts reuse one absolute prefix.
ready_fingerprint() {
  local file
  local files=(
    "${lean_files[@]}"
    "$prefix/include/SDL3/SDL.h" "$prefix/include/SDL3/SDL_metal.h"
    "$prefix/include/webgpu/webgpu.h" "$prefix/include/thorvg-1/thorvg_capi.h"
    "$prefix/lib/libSDL3.0.dylib" "$prefix/lib/libwgpu_native.dylib"
    "$prefix/lib/libthorvg-1.1.dylib" "$prefix/lib/pkgconfig/wgpu_native.pc"
  )
  for file in "${files[@]}"; do [[ -s "$file" ]] || return 1; done
  lean_ready || return 1
  printf 'prefix=%s\n' "$prefix"
  shasum -a 256 < "$root/scripts/native-macos-deps.sh" || return 1
  shasum -a 256 < "$root/lean-toolchain" || return 1
  stat -L -f '%N|%z|%m|%c|%i' "${files[@]}" || return 1
}
if [[ "$mode" != install && -f "$stamp" ]] && fingerprint="$(ready_fingerprint)" &&
    [[ "$fingerprint" == "$(cat "$stamp")" ]]; then
  echo "Native dependencies ready: $prefix"
  exit 0
fi
if [[ "$mode" == check ]]; then
  echo "Native build dependencies are absent or stale. Run make deps." >&2
  exit 1
fi

# Avoid two first launches provisioning the same prefix at once.
lock="$base/.install-lock"
if ! mkdir "$lock" 2>/dev/null; then
  echo "Native dependency setup is already running at $base. Retry after it completes." >&2
  echo "If a previous setup was interrupted and no process is active, remove the empty lock directory: $lock" >&2
  exit 1
fi
trap 'rmdir "$lock"' EXIT
# A failed or interrupted installation must not look ready. If a previous
# receipt points at changed Lean artifacts, re-extract the verified archive
# rather than certifying those files with a new receipt.
repair_lean=false
if [[ -f "$stamp" ]]; then
  old_prefix="$(sed -n 's/^prefix=//p' "$stamp")"
  if [[ -n "$old_prefix" && "$old_prefix" != "$prefix" ]]; then
    # CMake and Meson remember absolute paths. An intentionally moved
    # cache can keep its downloads but cannot keep those build directories.
    for build_dir in sdl-build thorvg-build; do
      if [[ -d "$base/$build_dir" ]]; then
        mv "$base/$build_dir" "$base/$build_dir.previous-location.$$"
      fi
    done
  fi
  old_lean="$(grep -F "$base/lean/" "$stamp" || true)"
  if ! current_lean="$(stat -L -f '%N|%z|%m|%c|%i' "${lean_files[@]}")" ||
      [[ "$old_lean" != "$current_lean" ]]; then
    repair_lean=true
  fi
fi
rm -f "$stamp"
mkdir -p "$base/downloads" "$base/src" "$prefix/lib/pkgconfig"
fetch() {
  local url="$1" sha="$2" dest="$3" partial="$3.partial"
  if [[ -f "$dest" ]] &&
      printf '%s  %s\n' "$sha" "$dest" | shasum -a 256 -c - >/dev/null; then
    return
  fi
  # Never install a partial/unverified transfer, even if an old archive is
  # corrupt or the pinned recipe changes to another release.
  curl -fL --retry 3 -o "$partial" "$url"
  printf '%s  %s\n' "$sha" "$partial" | shasum -a 256 -c -
  mv "$partial" "$dest"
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
if $repair_lean || ! lean_ready; then
  mkdir -p "$base/lean"
  zstd -dc "$base/downloads/lean.tar.zst" | tar -xf - --strip-components 1 -C "$base/lean"
fi
lean_ready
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
fingerprint="$(ready_fingerprint)"
printf '%s\n' "$fingerprint" > "$stamp.tmp"
mv "$stamp.tmp" "$stamp"
echo "Native dependency prefix: $prefix"
