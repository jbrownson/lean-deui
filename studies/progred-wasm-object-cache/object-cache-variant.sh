#!/usr/bin/env bash
# Two independently elaborated leaf variants. Baseline proof cache is untouched.
set -euo pipefail
cd "$(dirname "$0")/.."
test "$(cat project/wasm-profile)" = current
test "$(cat project/wasm-text-backend)" = browser
root="$PWD"
v="$PWD/recovery/object-cache-variant"
test ! -e "$v"
mkdir -p "$v"
src="$root/project/Progred/WasmExecutable.lean"
cp "$src" "$v/original.lean"
trap 'cp "$v/original.lean" "$src"' EXIT
for value in 17 29; do
 d="$v/$value"
 mkdir -p "$d/out/Progred" "$d/generated"
 cp "$v/original.lean" "$src"
 cat >>"$src" <<LEAN

@[export progred_object_cache_probe]
def objectCacheProbe (n : UInt32) : UInt32 := n + $value

theorem objectCacheProbe_law : objectCacheProbe 7 = objectCacheProbe 0 + 7 := rfl
#print axioms objectCacheProbe_law
LEAN
 cp "$src" "$d/edited.lean"
 (
  cd project
  env LEAN_PATH="$root/project/out" "$root/lean32" -j 1 \
   -o "$d/out/Progred/WasmExecutable.olean" \
   -c "$d/generated/Progred.WasmExecutable.c" Progred/WasmExecutable.lean
 ) 2>&1 | tee "$d/proof.log"
 grep -F 'does not depend on any axioms' "$d/proof.log"
 ! grep -Ei 'warning:.*declaration uses .sorry.' "$d/proof.log"
 test -s "$d/out/Progred/WasmExecutable.olean"
 test -s "$d/generated/Progred.WasmExecutable.c"
done
cp "$v/original.lean" "$src"
trap - EXIT
sha256sum -c recovery/ci-source-sha256.txt --quiet
(cd "$v"; find . -type f ! -name sha256.txt -print0 | sort -z | xargs -0 sha256sum >sha256.txt)
