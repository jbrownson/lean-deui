#!/usr/bin/env bash
# Source-only draft. Execute in an isolated Linux checkout using the pinned
# native toolchain and existing CI HarfBuzz/ICU prerequisites.
# EDITED_GID is the actual Colors-typed.lean.gid from native_source_workspace_check,
# never hand-generated Lean text. OUT must be a fresh ignored build subdirectory.
set -euo pipefail
test "$#" = 2
edited="$(realpath "$1")"
out="$(realpath -m "$2")"
root="$(git rev-parse --show-toplevel)"
cd "$root"
case "$out" in "$root/.lake/build/"*) ;; *) echo 'OUT must be within .lake/build'; exit 1;; esac
test ! -e "$out"
mkdir -p "$out"
graph="$root/Progred/Colors.lean.gid"
test ! -e Progred/Colors.lean
test -s "$edited"
sha256sum "$graph" > "$out/graph-before.sha256"
targets=(gid_direct_compile +Progred.Colors:olean Progred:static Deui:static libtext libfield libsave)
lake build "${targets[@]}" 2>&1 | tee "$out/stock-build.log"
b="$root/.lake/build"
lib="$b/lib/lean"
setup="$b/ir/Progred/Colors.setup.json"
stockC="$b/ir/Progred/Colors.c"
virtual="$b/gid-source/Progred/Colors.lean"
driver="$b/bin/gid_direct_compile"
test -s "$setup" && test -s "$stockC" && test -s "$virtual"
stock=("$lib/Progred/Colors.olean" "$lib/Progred/Colors.ilean" "$stockC")
sha256sum "${stock[@]}" > "$out/stock-before.sha256"
stat -c '%n %s %Y %Z %i' "${stock[@]}" > "$out/stock-before.stat"
"$driver" --header "$graph" > "$out/stored-header.json"
# First actual legacy artifacts from stored pre-expansion Syntax through
# the real native compiler. Move the ignored stock text out of the way:
# the filename exists only as a diagnostic/source-location label.
savedSource="$out/stock-generated-source.lean"
restore_source() {
  if [[ -e "$savedSource" ]]; then
    test ! -e "$virtual" || { echo "Unexpected generated text during direct compile" >&2; return 1; }
    mv "$savedSource" "$virtual"
  fi
}
mv "$virtual" "$savedSource"
trap restore_source EXIT
test ! -e "$virtual"
"$driver" --compile "$graph" "$setup" "$virtual" "$out/direct"
"$driver" --compile "$graph" "$setup" "$virtual" "$out/repeated"
"$driver" --compile "$edited" "$setup" "$virtual" "$out/edited"
test ! -e "$virtual"
restore_source
trap - EXIT
parity=0
for f in Progred/Colors.olean Progred/Colors.ilean Colors.c; do
  test -s "$out/direct/$f" && test -s "$out/edited/$f" && test -s "$out/repeated/$f"
  if ! cmp "$out/direct/$f" "$out/repeated/$f"; then parity=1; fi
done
# Capture strict artifact equality before using them independently. Don't
# suppress metadata differences or a mismatching native generated program.
for pair in "$lib/Progred/Colors.olean|Progred/Colors.olean" \
  "$lib/Progred/Colors.ilean|Progred/Colors.ilean" "$stockC|Colors.c"; do
  original="${pair%%|*}"
  result="${pair#*|}"
  sha256sum "$original" "$out/direct/$result" | tee -a "$out/artifact-parity.txt"
  if ! cmp "$original" "$out/direct/$result"; then parity=1; fi
done
# Use copied ordinary dependency archives, explicitly REMOVE the original
# native Colors object so the downstream executable cannot satisfy its
# initialization or references from stock generated code.
findlib() {
  local found
  mapfile -t found < <(find "$b" -type f -name "$1")
  test "${#found[@]}" = 1
  printf '%s\n' "${found[0]}"
}
progred=$(findlib libProgred.a)
deui=$(findlib libDeui.a)
textlib=$(findlib libtext.a)
fieldlib=$(findlib libfield.a)
savelib=$(findlib libsave.a)
cp "$progred" "$out/no-stock-colors.a"
# Package IDs are part of native initialization symbols in Lean 4.34.
# Derive the exact symbol from the independently stock-produced C output.
mapfile -t initSymbols < <(sed -nE 's/^LEAN_EXPORT lean_object\* (initialize_[A-Za-z0-9_]*Progred_Colors)\(uint8_t builtin\).*/\1/p' "$stockC" | sort -u)
test "${#initSymbols[@]}" = 1
init="${initSymbols[0]}"
mapfile -t colorsObjects < <(nm -A --defined-only "$out/no-stock-colors.a" | awk -F: -v sym="$init" '{n=split($NF,a," "); if(a[n]==sym) print $2}' | sort -u)
test "${#colorsObjects[@]}" = 1
ar d "$out/no-stock-colors.a" "${colorsObjects[0]}"
if nm -A --defined-only "$out/no-stock-colors.a" | awk -v sym="$init" '$NF==sym {found=1; print} END {exit !found}'; then
  echo "Stock Colors object remains" >&2; exit 1
fi
for version in direct edited; do
  if [[ "$version" = edited ]]; then expected=$((0x00A0B0)); else expected=$((0xFCFBF8)); fi
  dst="$out/$version"
  deps="$dst/deps"
  # Symlink the immutable stock dependencies, but remove EVERY stock Colors
  # metadata file. Direct-produced .olean/.ilean are the only Colors authority.
  mkdir "$deps"
  cp -as "$lib/." "$deps/"
  rm -f "$deps/Progred/Colors."*
  cp "$dst/Progred/Colors.olean" "$dst/Progred/Colors.ilean" "$deps/Progred/"
  cat > "$dst/PaletteProbe.lean" <<EOF
import Progred.Colors
example : Progred.Editor.paper = $expected := rfl
#guard Progred.Editor.color .ink == 0x252F2C
def main : IO Unit := IO.println Progred.Editor.paper.toNat
EOF
  LEAN_PATH="$deps" lean --root="$dst" -o "$dst/PaletteProbe.olean" -c "$dst/PaletteProbe.c" "$dst/PaletteProbe.lean"
  # The real generated downstream init graph must call Colors.
  grep -F "$init" "$dst/PaletteProbe.c"
  lake env leanc -O2 -o "$dst/probe" "$dst/PaletteProbe.c" "$dst/Colors.c" \
    -Wl,--start-group "$out/no-stock-colors.a" "$deui" "$textlib" "$fieldlib" "$savelib" -Wl,--end-group -ldl
  actual="$("$dst/probe")"
  printf 'Native direct %s value %s (expected %s)\n' "$version" "$actual" "$expected"
  test "$actual" = "$expected"
done
# A malformed input cannot write a partial artifact or replace a prior output.
printf 'invalid GID\n' > "$out/Invalid.lean.gid"
if "$driver" --compile "$out/Invalid.lean.gid" "$setup" "$virtual" "$out/invalid"; then
  exit 1
fi
test ! -e "$out/invalid" && test ! -e "$out/invalid.partial"
if "$driver" --compile "$graph" "$setup" "$virtual" "$out/direct"; then exit 1; fi
# Stock normal build is unchanged by this isolated experiment.
lake build "${targets[@]}" 2>&1 | tee "$out/stock-noop.log"
sha256sum -c "$out/stock-before.sha256"
stat -c '%n %s %Y %Z %i' "${stock[@]}" > "$out/stock-after.stat"
cmp "$out/stock-before.stat" "$out/stock-after.stat"
sha256sum -c "$out/graph-before.sha256"
git diff --exit-code
# A strict first-pilot artifact comparison failure remains a failure.
test "$parity" = 0
printf 'true\n' > "$out/direct-native-verified.txt"
