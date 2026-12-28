#!/usr/bin/env bash
# Strict native runtime, actual dynamic evaluation and source/check child
# layout. This is a developer regression, not a package installer.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
exe="$root/.lake/build/bin/runtime_layout_check"
test -x "$exe"
test -s "$root/.lake/build/lib/lean/Progred/Prelude.olean"
sysroot="$(lean --print-prefix)"
test -s "$sysroot/lib/lean/Init.olean"
# Tests use immutable hardlinks in a new disposable stage for inexpensive
# isolation. Only unlink stage names; never edit hardlinked file contents.
# Do not stage an actual distributable archive from these links.
work="$(mktemp -d "$root/.lake/runtime-layout.XXXXXX")"
trap 'rm -rf "$work"' EXIT
stage="$work/relocated editor"
toolchain="$work/pinned Lean runtime"
source="$work/ordinary source workspace"
mkdir -p "$stage/bin" "$stage/lib" "$source" "$toolchain/lib" "$work/empty-path"
cp -p "$exe" "$stage/bin/runtime_layout_check"
cp -al "$sysroot/lib/lean" "$toolchain/lib/lean"
# Use a clean process PATH that has no Lean installation. LEAN_SYSROOT
# directs the actual relocated process and its self-spawned worker.
probe="$stage/bin/runtime_layout_check"
run() {
  (cd "$source" && env -u LEAN_PATH -u LEAN_SRC_PATH -u PROGRED_FULL_LEAN \
      PATH="$work/empty-path" LEAN_SYSROOT="$toolchain" "$probe" "$@")
}
fail() {
  local name="$1" message="$2"
  shift 2
  if run "$@" > "$work/$name.log" 2>&1; then
    echo "Unexpected successful $name" >&2; exit 1
  fi
  grep -F "$message" "$work/$name.log"
}
# A lone executable must reject the absent prelude even if a checkout
# happens to be reachable through LEAN_PATH.
fail missing-prelude 'Incomplete Progred installation: missing'
if (cd "$source" && env PATH="$work/empty-path" LEAN_SYSROOT="$toolchain" \
    LEAN_PATH="$root/.lake/build/lib/lean" "$probe") > "$work/ambient.log" 2>&1; then
  echo "Unexpected ambient library fallback" >&2; exit 1
fi
grep -F 'Incomplete Progred installation: missing' "$work/ambient.log"
run --core-only
# Workers use structured errors, rather than silently importing a
# snapshot from a broken installation or checking with other modules.
run --trusted-source-worker "$source/Relocated.lean" Relocated.lean "$work/source-error"
grep -Fx 'error' <(head -n1 "$work/source-error")
grep -F 'Incomplete Progred installation' "$work/source-error"
run --trusted-check-worker "$work/absent.gid" "$work/check-error"
grep -F 'Incomplete Progred installation' "$work/check-error"
run --trusted-equation-swap-worker "$work/absent.gid" "$work/swap-error" invalid invalid invalid 0
grep -Fx 'error' <(head -n1 "$work/swap-error")
grep -F 'Incomplete Progred installation' "$work/swap-error"
# Copy the complete matching module tree alongside the actual executable.
cp -al "$root/.lake/build/lib/lean" "$stage/lib/lean"
run
# The preload file exists, but a real transitive artifact is missing.
rm "$stage/lib/lean/Progred/CAD.olean"
fail missing-transitive 'Cannot load the Progred runtime modules from'
grep -F 'CAD.olean' "$work/missing-transitive.log"
if (cd "$source" && env PATH="$work/empty-path" LEAN_SYSROOT="$toolchain" \
    LEAN_PATH="$root/.lake/build/lib/lean" "$probe") > "$work/transitive-ambient.log" 2>&1; then
  echo "Unexpected ambient transitive library fallback" >&2; exit 1
fi
grep -F 'CAD.olean' "$work/transitive-ambient.log"
ln "$root/.lake/build/lib/lean/Progred/CAD.olean" "$stage/lib/lean/Progred/CAD.olean"
# A corrupt module is not the same as an absent optional projection.
# Unlink the staged hardlink BEFORE creating a separate corrupt file.
rm "$stage/lib/lean/Progred/Prelude.olean"
printf 'not a Lean module\n' > "$stage/lib/lean/Progred/Prelude.olean"
fail corrupt-prelude 'Cannot load the Progred runtime modules from'
rm "$stage/lib/lean/Progred/Prelude.olean"
ln "$root/.lake/build/lib/lean/Progred/Prelude.olean" "$stage/lib/lean/Progred/Prelude.olean"
# Missing/wrong sysroot is distinguished from a missing sibling module tree.
if (cd "$source" && env -u LEAN_PATH PATH="$work/empty-path" LEAN_SYSROOT="$work/not a runtime" "$probe") > "$work/sysroot.log" 2>&1; then
  echo "Unexpected successful missing sysroot" >&2; exit 1
fi
grep -F 'Incomplete Lean runtime: missing' "$work/sysroot.log"
if (cd "$source" && env -u LEAN_PATH -u LEAN_SYSROOT PATH="$work/empty-path" "$probe") > "$work/no-toolchain.log" 2>&1; then
  echo "Unexpected successful missing toolchain" >&2; exit 1
fi
grep -F 'Cannot locate the Lean runtime' "$work/no-toolchain.log"
cat > "$source/Relocated.lean" <<'LEAN'
import Progred.Prelude
def relocatedProbe : Nat := 41 + 1
theorem relocatedProbe_ok : relocatedProbe = 42 := by decide
LEAN
run --self-spawn "$source/Relocated.lean" "$source"
echo 'Required module layout, explicit core-only experiment, relocated actual dynamic evaluation and native worker self-spawn passed.'
