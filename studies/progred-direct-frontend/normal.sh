#!/usr/bin/env bash
# Disposable Linux hosted check of direct GID corruption, race and native palette behavior under ordinary Lake.
set -euo pipefail
test "$#" = 2
edited="$(realpath "$1")"
out="$(realpath -m "$2")"
root="$(git rev-parse --show-toplevel)"
cd "$root"
case "$out" in "$root/.lake/build/"*) ;; *) echo 'OUT must be in .lake/build'; exit 1;; esac
test ! -e "$out"
mkdir -p "$out"
b="$root/.lake/build"
lib="$b/lib/lean"
graph="$root/Progred/Colors.lean.gid"
twin="$root/Progred/Colors.lean"
virtual="$b/gid-source/Progred/Colors.lean"
snapshot="$b/gid-direct-input/Progred/Colors.lean.gid"
header="$snapshot.header.json"
headerSeal="$header.seal"
canonical="$snapshot.canonical"
attempts="$lib/Progred/Colors.trace.direct-seal.attempts"
receipt="$lib/Progred/Colors.trace.direct-seal"
probe="$b/bin/repository_colors_probe"
targets=(repository_colors_probe +Progred.Colors:olean +Progred.Colors:c +Progred.Form:olean +Progred.CAD:olean)
test ! -e "$twin"
cp "$graph" "$out/original.lean.gid"
restore() {
  if ! cmp -s "$graph" "$out/original.lean.gid"; then
    cp "$out/original.lean.gid" "$graph.direct-pilot-tmp"
    mv "$graph.direct-pilot-tmp" "$graph"
  fi
  if [[ -f "$twin" ]] && grep -Fxq -- '-- direct-pilot competing authority test' "$twin"; then rm "$twin"; fi
}
trap restore EXIT
installGraph() {
  cp "$1" "$graph.direct-pilot-tmp"
  mv "$graph.direct-pilot-tmp" "$graph"
}
build() {
  local label="$1"
  shift
  echo "== $label =="
  time lake build "$@" "${targets[@]}" 2>&1 | tee "$out/$label.log"
  test ! -e "$virtual" && test ! -e "$twin"
  cmp "$graph" "$snapshot"
}
build initial
test -s "$headerSeal" && test -s "$receipt" && test -s "$attempts" && test -s "$canonical"
test -s "$probe"
"$probe" original | tee "$out/native-original.json"
python3 - "$out/native-original.json" <<'PY'
import json,sys
v=json.load(open(sys.argv[1]));assert v[-1]==0xFCFBF8
PY
# Exact prior stock-versus-direct native CI hash, same source/toolchain.
# Native .olean, .ilean and C are all mandatory artifacts.
outputs=("$lib/Progred/Colors.olean" "$lib/Progred/Colors.ilean" "$b/ir/Progred/Colors.c")
sha256sum "${outputs[@]}" | tee "$out/initial-output-hashes.txt"
printf '%s  %s\n' \
  308faff9d661d6f5b86dc65c5955ec152c2454c5bdbb628b023e256249f9f164 "${outputs[0]}" \
  7dd231eaeb3a309b7566639e1172d74fb1d1c5a73dbda2dcf2ce46440fd69deb "${outputs[1]}" \
  58a41a82c3bed37d64fc4334be55db77914674ed5121f4345373d1d10e1c872c "${outputs[2]}" \
  > "$out/stock-reference.sha256"
sha256sum -c "$out/stock-reference.sha256"
# User-visible ordinary downstream text imports the actual direct module.
# The direct module's own graph imports ordinary textual Progred.Occ.
test -f Progred/Occ.lean
cat > "$out/Consumer.lean" <<'EOF'
import Progred.Colors
example : Progred.Editor.paper = 0xFCFBF8 := rfl
#guard Progred.Editor.color .ink == 0x252F2C
EOF
LEAN_PATH="$lib" lean "$out/Consumer.lean"
tracked=("$snapshot" "$header" "$headerSeal" "$canonical" "$header.attempts" "$receipt" "$attempts" "${outputs[@]}" \
  "$b/ir/Progred/Colors.setup.json" "$b/ir/Progred/Colors.c.o.export" "$probe" "$lib/Progred/Form.olean" "$lib/Progred/CAD.olean")
stamp() {
  python3 - "$@" <<'PY'
import hashlib,pathlib,sys
for name in sys.argv[1:]:
 p=pathlib.Path(name);s=p.stat()
 print(name,s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_ino,hashlib.sha256(p.read_bytes()).hexdigest())
PY
}
stamp "${tracked[@]}" > "$out/stamps-before.txt"
build no-op
lake build --no-build "${targets[@]}" 2>&1 | tee "$out/no-build.log"
stamp "${tracked[@]}" > "$out/stamps-after.txt"
cmp "$out/stamps-before.txt" "$out/stamps-after.txt"
# No compile invocation, not merely equal final artifacts.
test "$(wc -l < "$attempts")" = 1
test "$(wc -l < "$header.attempts")" = 1
stamp "$lib/Progred/CAD.olean" > "$out/unrelated-stamp.txt"
# Each corruption/deletion is repaired from exact graph input, not from
# stale receipts or regenerated text. Check same actual native behavior.
for f in "${outputs[@]}" "$receipt" "$header" "$snapshot" "$canonical" "$b/ir/Progred/Colors.setup.json"; do
  echo "Corrupting only $f"
  printf 'corruption\n' >> "$f"
  build "corrupt-$(basename "$f")"
  sha256sum -c "$out/stock-reference.sha256"
done
for f in "${outputs[@]}" "$receipt" "$headerSeal" "$canonical" "$b/ir/Progred/Colors.setup.json"; do
  echo "Deleting only $f"
  rm "$f"
  build "delete-$(basename "$f")"
  sha256sum -c "$out/stock-reference.sha256"
done
# Formatting updates the raw receipt but retains exact canonical graph
# identity. The compiler and every semantic downstream artifact stay cached.
cp "$graph" "$out/format.lean.gid"
printf '\n' >> "$out/format.lean.gid"
stamp "${outputs[@]}" "$canonical" "$lib/Progred/Form.olean" "$b/ir/Progred/Colors.c.o.export" "$probe" > "$out/format-downstream-before.txt"
compileBefore="$(wc -l < "$attempts")"
headerBefore="$(wc -l < "$header.attempts")"
installGraph "$out/format.lean.gid"
build graph-format
test "$(wc -l < "$attempts")" = "$compileBefore"
test "$(wc -l < "$header.attempts")" = "$((headerBefore+1))"
sha256sum -c "$out/stock-reference.sha256"
stamp "${outputs[@]}" "$canonical" "$lib/Progred/Form.olean" "$b/ir/Progred/Colors.c.o.export" "$probe" > "$out/format-downstream-after.txt"
cmp "$out/format-downstream-before.txt" "$out/format-downstream-after.txt"
# Snapshot race: change the original after the real direct compiler's
# attempt log increments, before it can publish the receipt. Bounded poll.
installGraph "$out/original.lean.gid"
build restored-for-race
installGraph "$out/format.lean.gid"
# Force an artifact compile independently of the formatting-only change.
rm "$receipt"
before="$(wc -l < "$attempts")"
lake build "${targets[@]}" > "$out/race.log" 2>&1 &
pid=$!
changed=0
for _ in $(seq 1 800); do
  if [[ -f "$attempts" ]] && [[ "$(wc -l < "$attempts")" -gt "$before" ]]; then
    installGraph "$edited"
    changed=1
    break
  fi
  if ! kill -0 "$pid" 2>/dev/null; then break; fi
  sleep .01
done
if wait "$pid"; then raceStatus=0; else raceStatus=$?; fi
cat "$out/race.log"
test "$changed" = 1 && test "$raceStatus" != 0
# The synchronized mutation may win before the compiler's initial byte
# comparison or later while elaborating. Both must fail closed with their
# precise authority mismatch diagnostic; the receipt must remain absent.
grep -E 'Snapshot differs from canonical GID authority|Direct GID snapshot or (authority changed; retry|setup changed during compilation; retry)' "$out/race.log"
test ! -e "$receipt"
# Now the genuine UI-edited graph must be compiled natively by ordinary Lake.
build actual-edited
"$probe" edited | tee "$out/native-edited.json"
python3 - "$out/native-original.json" "$out/native-edited.json" <<'PY'
import json,sys
a,b=[json.load(open(x)) for x in sys.argv[1:]]
assert a[:-1]==b[:-1] and a[-1]==0xFCFBF8 and b[-1]==0x00A0B0
PY
sed 's/0xFCFBF8/0x00A0B0/' "$out/Consumer.lean" > "$out/EditedConsumer.lean"
LEAN_PATH="$lib" lean "$out/EditedConsumer.lean"
# A structurally valid graph with one unbound type reference must fail
# actual Lean elaboration. The fixture computes its owned anchor and range
# independently of the error reporter.
"$b/bin/gid_direct_compile" --diagnostic-fixture "$out/original.lean.gid" "$out/unbound.lean.gid" > "$out/unbound-expected.txt"
read -r anchor range byteRange < "$out/unbound-expected.txt"
test -n "$anchor" && test -n "$range" && test -n "$byteRange"
installGraph "$out/unbound.lean.gid"
if lake build "${targets[@]}" > "$out/unbound.log" 2>&1; then exit 1; fi
cat "$out/unbound.log"
grep -F "$graph:$range" "$out/unbound.log"
grep -F 'lean.synthInstanceFailed' "$out/unbound.log"
grep -F 'OfNat' "$out/unbound.log"
grep -F '__progred_direct_missing_type' "$out/unbound.log"
grep -F "GID source anchor: $anchor" "$out/unbound.log"
grep -F "GID decoded Lean byte range: $byteRange" "$out/unbound.log"
grep -F 'Stored Syntax did not elaborate' "$out/unbound.log"
test ! -e "$receipt"
for f in "${outputs[@]}"; do test ! -e "$f"; done
test ! -e "$virtual"
installGraph "$out/original.lean.gid"
build restored-after-unbound
sha256sum -c "$out/stock-reference.sha256"
"$probe" original | cmp "$out/native-original.json" -
# An actual competing authority and malformed graph fail closed.
printf '%s\n' '-- direct-pilot competing authority test' > "$twin"
if lake build "${targets[@]}" > "$out/competing.log" 2>&1; then exit 1; fi
grep -F 'Competing .lean and .lean.gid module authorities' "$out/competing.log"
rm "$twin"
printf 'invalid GID\n' > "$out/malformed.lean.gid"
installGraph "$out/malformed.lean.gid"
if lake build "${targets[@]}" > "$out/malformed.log" 2>&1; then exit 1; fi
grep -F 'gid-direct-header' "$out/malformed.log"
# Exact restoration and shared parallel requests must compile only once
# per invalidated direct output receipt; normal other consumer facets stock.
installGraph "$out/original.lean.gid"
build restored
sha256sum -c "$out/stock-reference.sha256"
for threads in 1 2 4; do
  rm "$receipt"
  before="$(wc -l < "$attempts")"
  LEAN_NUM_THREADS="$threads" build "parallel-$threads"
  test "$(wc -l < "$attempts")" = "$((before+1))"
  sha256sum -c "$out/stock-reference.sha256"
done
"$probe" original | cmp "$out/native-original.json" -
stamp "$lib/Progred/CAD.olean" | cmp "$out/unrelated-stamp.txt" -
# Mandatory absence of a real Lean scheduler warning/backtrace, including
# every cold/rebuild/negative/race/parallel subprocess log.
if grep -RF --include='*.log' 'Task.get called from a (sync := true) task' "$out"; then
  echo 'Direct frontend used a blocking synchronous task'; exit 1
fi
git diff --exit-code
test ! -e "$virtual"
printf 'true\n' > "$out/direct-normal-verified.txt"
