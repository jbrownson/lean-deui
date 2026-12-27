# Source in the current shell; do not put these paths in system-wide settings.
# Run from Bash. The same environment is used for the build and direct launch.
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
base="${PROGRED_MACOS_DEPS:-$root/.native-macos}"
prefix="$base/prefix"
hb="$(brew --prefix harfbuzz)"
icu="$(brew --prefix icu4c@78)"
test -x "$base/lean/bin/lean" || { echo "Run scripts/native-macos-deps.sh first" >&2; return 1; }
export PATH="$base/lean/bin:$PATH"
export C_INCLUDE_PATH="$prefix/include:$hb/include:$icu/include"
export DYLD_LIBRARY_PATH="$prefix/lib:$hb/lib:$icu/lib"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
