#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
repo=${1:-$(git rev-parse --show-toplevel)}
base=${PROGRED_WASM_BASE_REF:-2139c6b}
# The public checkpoint forms an additional ancestor of this branch.
# Its tree is identical to the original local-history snapshot.
if ! git -C "$repo" cat-file -e "$base^{commit}" 2>/dev/null; then
  base=672ed80abf3d0c8b4c4ef8017e23d9444fdb7e69
fi
actual=$(git -C "$repo" rev-parse "$base^{tree}")
test "$actual" = 3061544a799a312d6b3274c4b9a0791cb6ce3a7d || {
  echo "Wrong source snapshot: $actual" >&2; exit 1;
}
mkdir -p project
git -C "$repo" archive "$base" Deui Progred Deui.lean Progred.lean examples assets |tar -xf - -C project
mkdir -p legacy-text-original
cp project/Deui/{Font,Pixels,Breaks}.lean legacy-text-original/
python3 recovery/compatibility.py
# Proven equivalent import closure for CAD; use WASM_NARROW_CAD=0 for original baseline.
if [ "${WASM_NARROW_CAD:-1}" = 1 ]; then patch -d project -p1 < recovery/cad-narrow-import.patch; fi
python3 recovery/prepare-fallback-text.py
cp recovery/WasmSession.lean project/Progred/WasmSession.lean
cp recovery/WasmExecutable.lean project/Progred/WasmExecutable.lean
git -C "$repo" show "$base":native/text.c > text-port/text.c
git -C "$repo" show "$base":native/text.h > text-port/text.h
