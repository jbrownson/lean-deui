# Sourced by run, after selecting Linux x86-64. Does not install anything.
# Also usable from Bash for explicit Lake/graphical developer tests.
linux_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
linux_missing=()
for tool in cc python3; do
  command -v "$tool" >/dev/null || linux_missing+=("$tool")
done
if [[ -n "${linux_missing[*]:-}" ]]; then
  echo "Missing Linux prerequisites: ${linux_missing[*]}. Install a C toolchain and Python 3 yourself; see docs/native-linux.md." >&2
  return 1
fi

# A direct pinned toolchain is preferable to an elan proxy: merely checking
# prerequisites must not trigger elan's automatic download of a missing Lean.
linux_expected="$(cat "$linux_root/lean-toolchain")"
linux_lean="$(command -v lean || true)"
linux_lake="$(command -v lake || true)"
linux_elan="$(command -v elan || true)"
if [[ -n "$linux_elan" && ( "$linux_lean" -ef "$linux_elan" || "$linux_lake" -ef "$linux_elan" ) ]]; then
  linux_installed="${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---${linux_expected##*:}/bin"
  linux_lean="$linux_installed/lean"
  linux_lake="$linux_installed/lake"
fi
if [[ ! -x "$linux_lean" || ! -x "$linux_lake" || "$(dirname "$linux_lean")" != "$(dirname "$linux_lake")" ]]; then
  echo "Missing installed Lean and Lake ($linux_expected). Install that toolchain yourself (elan toolchain install $linux_expected), then retry. No download attempted." >&2
  return 1
fi
if ! "$linux_lean" --version | grep -Fq "version ${linux_expected##*:v}," ||
   ! "$linux_lake" --version | grep -Fq "(Lean version ${linux_expected##*:v})"; then
  echo "Lean on PATH does not match $linux_expected. Select the installed pinned toolchain; see docs/native-linux.md." >&2
  return 1
fi
export PATH="$(dirname "$linux_lean"):$PATH"

# Optional manually provisioned SDK prefix. No directories are created here.
# Retain explicit caller paths (e.g. distribution multiarch layouts).
if [[ -n "${PROGRED_LINUX_SDK:-}" ]]; then
  if [[ "$PROGRED_LINUX_SDK" != /* || ! -d "$PROGRED_LINUX_SDK" || "$PROGRED_LINUX_SDK" == *:* ]]; then
    echo "PROGRED_LINUX_SDK must be an existing absolute SDK directory without a colon." >&2
    return 1
  fi
  linux_prefix="$(cd "$PROGRED_LINUX_SDK" && pwd -P)"
  export C_INCLUDE_PATH="$linux_prefix/include${C_INCLUDE_PATH:+:$C_INCLUDE_PATH}"
  export LD_LIBRARY_PATH="$linux_prefix/lib:$linux_prefix/lib64${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
fi
# No compilation outputs, cache, package manager, or network activity. Probe
# the actual header and dynamic-loader choices used by the native renderer.
PROGRED_LINUX_NATIVE_TRACE="$(python3 "$linux_root/scripts/native-linux-check.py" "$linux_root")" || return 1
export PROGRED_LINUX_NATIVE_TRACE
echo "Native Linux dependencies ready (manual SDK; no graphical window tested)."
