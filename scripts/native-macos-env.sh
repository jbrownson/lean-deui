# Source in the current shell; do not put these paths in system-wide settings.
# Run from Bash. The same environment is used for the build and direct launch.
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
base="${PROGRED_MACOS_DEPS:-$root/.native-macos}"
[[ "$base" == /* ]] || { echo "PROGRED_MACOS_DEPS must be an absolute directory path." >&2; return 1; }
[[ -d "$base" ]] || { echo "Run make deps first" >&2; return 1; }
base="$(cd "$base" && pwd -P)" || return 1
prefix="$base/prefix"
hb="$(brew --prefix harfbuzz)"
icu="$(brew --prefix icu4c@78)"
test -x "$base/lean/bin/lean" || { echo "Run make deps first" >&2; return 1; }
export PATH="$base/lean/bin:$PATH"
export C_INCLUDE_PATH="$prefix/include:$hb/include:$icu/include"
export DYLD_LIBRARY_PATH="$prefix/lib:$hb/lib:$icu/lib"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
# Lake's native C targets trace the configured dependencies, not just
# their C source. A different prefix/SDK or changed text headers must not
# reuse objects from the old setup; unchanged launches keep the same key.
native_trace="$(
  set -o pipefail
  {
    printf '%s\n' "$C_INCLUDE_PATH"
    if [[ -f "$base/.ready-v1" ]]; then cat "$base/.ready-v1"; fi
    stat -L -f '%N|%z|%m|%c|%i' \
      "$prefix/include/SDL3/SDL.h" "$prefix/include/SDL3/SDL_metal.h" \
      "$prefix/include/webgpu/webgpu.h" "$prefix/include/thorvg-1/thorvg_capi.h" \
      "$hb/include/harfbuzz/hb.h" "$icu/include/unicode/ubrk.h" \
      "$icu/include/unicode/utext.h"
  } | shasum -a 256
)" || return 1
export PROGRED_MACOS_NATIVE_TRACE="${native_trace%% *}"
