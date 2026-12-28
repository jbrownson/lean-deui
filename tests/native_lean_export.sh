#!/usr/bin/env bash
# Native editor exports ordinary Lean to a new path, with no CLI export.
set -euo pipefail
root="$(pwd -P)"
out="$1"
mkdir -p "$out"
out="$(cd "$out"; pwd -P)"
work="$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/progred-source-export.XXXXXX")"
trap 'rm -rf "$work"' EXIT
"$root/.lake/build/bin/native_source_workspace_check" --lean-export-only "$root" "$work/physical" | tee "$out/physical.log"
test "$(cat "$work/physical/lean-export-verified.txt")" = true
cp "$work/physical/"*-scene.json "$out/"
# A separate ordinary Lean build, no re-import or GID compiler, proves
# both files are useful to someone who does not run Progred.
mkdir -p "$work/source/Progred" "$work/source/examples" "$work/stock/Progred" "$work/stock/examples"
# Lean resolves a module's import roots coherently. Mirror all unchanged
# checked artifacts with symlinks, not copies, and deliberately exclude
# the two independently compiled exports. Portable on Linux and macOS.
python3 - "$root/.lake/build/lib/lean" "$work/stock" <<'PYLINK'
from pathlib import Path
import sys
source, dest = map(Path, sys.argv[1:])
for file in source.rglob("*"):
    if not file.is_file():
        continue
    rel = file.relative_to(source)
    if str(rel).startswith(("Progred/Slim.", "examples/NumericMath.")):
        continue
    target = dest / rel
    target.parent.mkdir(parents=True, exist_ok=True)
    target.symlink_to(file.resolve())
PYLINK
cp "$work/physical/Slim-native-export.lean" "$work/source/Progred/Slim.lean"
cp "$work/physical/NumericMath-native-export.lean" "$work/source/examples/NumericMath.lean"
(cd "$work/source"; LEAN_PATH="$root/.lake/build/lib/lean" lean -o "$work/stock/Progred/Slim.olean" Progred/Slim.lean)
(cd "$work/source"; LEAN_PATH="$root/.lake/build/lib/lean" lean -o "$work/stock/examples/NumericMath.olean" examples/NumericMath.lean)
cat > "$work/Consumer.lean" <<'LEAN'
import Progred.Slim
import examples.NumericMath
open Progred.Slim
example : pipeline.power = 2 := rfl
example : hexAnswer = 42 := rfl
example : hexAnswer = binaryAnswer := sameAnswer.1
LEAN
LEAN_PATH="$work/stock" lean "$work/Consumer.lean" | tee "$out/ordinary-downstream.log"
# Both authoritatively unsaved and subsequently saved GID export the exact
# same ordinary source. Original repository bytes checked in native test.
cmp "$work/physical/Slim-native-export.lean" "$work/physical/Slim-saved-export.lean"
# The native exclusive publisher never replaces any entry; concurrent
# creation can produce exactly one complete new file, no leaked temp.
mkdir "$work/paths" "$work/paths/dir.lean"
printf untouched > "$work/paths/regular.lean"
ln "$work/paths/regular.lean" "$work/paths/hard.lean"
ln -s regular.lean "$work/paths/sym.lean"
ln -s absent.lean "$work/paths/dangling.lean"
"$root/.lake/build/bin/native_source_workspace_check" --lean-export-paths "$work/paths/fresh.lean" "$work/paths/regular.lean" "$work/paths/hard.lean" "$work/paths/sym.lean" "$work/paths/dangling.lean" "$work/paths/dir.lean" | tee "$out/publication.log"
test "$(cat "$work/paths/regular.lean")" = untouched
test "$(cat "$work/paths/hard.lean")" = untouched
test "$(readlink "$work/paths/sym.lean")" = regular.lean
test "$(readlink "$work/paths/dangling.lean")" = absent.lean
test ! -e "$work/paths/absent.lean"
test -z "$(find "$work/paths" -name '.progred-*' -print -quit)"
printf 'true\n' > "$out/verified.txt"
