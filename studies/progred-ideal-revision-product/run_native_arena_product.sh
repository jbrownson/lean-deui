#!/usr/bin/env bash
set -euo pipefail
repo=$(cd "$1" && pwd)
parent=$(cd "$2" && pwd)
out=$3
base=dbdb83abd217cef74047ff34f2bb5b9ec0215dc9
tree=af4f719c41864540de3775dced1ebeb1e5851c43
structural=33299fdde8622334eb1ef04796e212c331391c2b
structural_tree=008fdac4b4d716914a8dd03d8ca32acf64f7f8f1
study="$repo/studies/progred-ideal-revision-product"
mkdir -p "$(dirname "$out")"
test ! -e "$out"
work=$(mktemp -d "$parent/progred-revision-product.XXXXXX")
phase=pin
cleanup() {
  local rc=$?
  trap - EXIT
  if [[ "$rc" != 0 && ! -e "$out" ]]; then
    printf '{"schema":1,"correctness_passed":false,"performance_eligible":false,"stage":"%s","exit":%s}\n' "$phase" "$rc" > "$out"
    cat "$out"
  fi
  rm -rf -- "$work"
  exit "$rc"
}
trap cleanup EXIT
test "$(uname -m)" = arm64
test "$(git -C "$repo" rev-parse "$base^{tree}")" = "$tree"
test "$(git -C "$repo" rev-parse HEAD^)" = "$structural"
test "$(git -C "$repo" rev-parse "$structural^{tree}")" = "$structural_tree"
test "$(git -C "$repo" hash-object --no-filters "$study/native_arena_product_overlay.json")" = "4de3098ea0af9395a2424452c02704e2c231712b"
test "$(git -C "$repo" hash-object --no-filters "$study/native_arena_metrics.py")" = "17253cce1f6ad173bb17b312e9ae0a1e35a6c8e5"
test "$(git -C "$repo" hash-object --no-filters "$study/metrics.py")" = "f307b21393b6688658577ac6b1f6e8a2972f88e9"
mkdir "$work/baseline" "$work/candidate"
git -C "$repo" archive "$base" | tar -xf - -C "$work/baseline"
git -C "$repo" archive "$structural" | tar -xf - -C "$work/candidate"
while read -r sha path; do
  test "$(git -C "$repo" hash-object --no-filters "$work/baseline/$path")" = "$sha"
done <<'BASE'
ccb47a4c54000b078fe859866ee76edbc493cda6 Progred/IdealTimeline.lean
dd447f81e4f21a3224c22c783ed9ab69bbb6412c Progred/IdealTimelineRender.lean
2ba8903213540a7f55d53ee5f3f6eed476af67e7 Progred/IdealLocality.lean
621593e67b2fa6b775fa455725903b0713f6e7bc Progred/IdealSweep.lean
abdb205d76c22662c21ce2f2117ad94bb287b990 Progred/CAD.lean
2ed926202d7769a09480dc6f443b99b8f4a081c0 Progred/NativeExactField.lean
0d0446a4a82f4110396ed42c0cad852dd549a354 Progred/ProgressiveRaster.lean
aa3261661e0c0f446a9c43a7f363d43432781dd2 Progred/Outside.lean
f693f5e8977f0e4f171e7c3bb07e13702067f9bd Spike/IdealTimelineEditorCheck.lean
f41146084b4552644937fd27ab42639e478a86ff lakefile.lean
12359f928f18e4a89ebd1444a0310b025931b17d lean-toolchain
965083b47f6b85217de9c2e3356665a11b1ec1bd examples/fidget-cube-ideal-timeline.gid
ea63213e4c017cf1b91a55a8b7bf439fd5cf6830 tests/fixtures/asymmetric-ideal.gid
6947e635197fbe4ffe12c98254b16bdd8a04aeba scripts/native-macos-deps.sh
026b97a2f7b1040ff084e0ccdb1dbf68dafa3b47 scripts/native-macos-env.sh
BASE
while read -r sha path; do
  test "$(git -C "$repo" hash-object --no-filters "$work/candidate/$path")" = "$sha"
done <<'CANDIDATE'
013667bf7432abe004bc30e26698da4563f078e6 Progred/IdealTimeline.lean
c35369c2d1681a6017f3adc328cec1721c7939d5 Progred/IdealTimelineRender.lean
892fa9e9b78178bcd833d26196bd5d057c22bf37 native/field.c
a3cc2202f27ed11c9e0e84275acae9d39c8eb967 Progred/IdealLocality.lean
a33e13571111d4a5dbec9d4b4aca16ad8e133da0 Progred/IdealRevision.lean
3cc07ff27b29fdf2178690094ba60469873538c9 Spike/IdealRevisionProductPerf.lean
50ab01b9ea5af76b2914952b64ee3af89ce6b768 Spike/IdealRevisionProductCheck.lean
641128d45ff10dde01318263edc22f1335621699 lakefile.lean
9b47989e405cbeebcb7edf636d736eade21a01ca Spike/IdealTimelineEditorCheck.lean
f307b21393b6688658577ac6b1f6e8a2972f88e9 studies/progred-ideal-revision-product/metrics.py
CANDIDATE
phase=exact-arena-overlay
(
  cd "$work/candidate"
  python3 - "$study/native_arena_product_overlay.json" <<'OVERLAY'
import hashlib,json,pathlib,sys
def blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
v=json.loads(pathlib.Path(sys.argv[1]).read_text())
if (v["schema"]!=1 or v["structuralBase"]!="33299fdde8622334eb1ef04796e212c331391c2b" or
    v["verifiedArenaStudyCommit"]!="9996e750b4f04d9d8a1be1a107f3a21ec591c0fd" or
    v["verifiedArenaRun"]!=52516653471):
    raise SystemExit("unexpected exact arena overlay base")
files=v["source"]
if [f["path"] for f in files]!=["Progred/IdealTimelineRender.lean","native/field.c",
        "Progred/NativeRasterWorkspace.lean","Spike/NativeRasterArenaCheck.lean"]:
    raise SystemExit("unexpected exact arena overlay paths")
for f in files:
    p=pathlib.Path(f["path"])
    if f["before"] is None:
        if p.exists() or set(f)!={"path","before","after","content"}:
            raise SystemExit("arena overlay new path invalid")
        raw=f["content"].encode("utf-8")
    else:
        original=p.read_bytes()
        if blob(original)!=f["before"]:
            raise SystemExit("arena overlay original blob mismatch")
        if "append" in f:
            if f["path"]!="native/field.c" or set(f)!={"path","before","after","append"}:
                raise SystemExit("arena overlay append invalid")
            raw=original+f["append"].encode("utf-8")
        else:
            text=original.decode("utf-8")
            for h in f["hunks"]:
                if text.count(h["before"])!=1:
                    raise SystemExit("arena overlay anchor mismatch")
                text=text.replace(h["before"],h["after"])
            raw=text.encode("utf-8")
    if blob(raw)!=f["after"]:
        raise SystemExit("arena overlay candidate blob mismatch")
    p.write_bytes(raw)
OVERLAY
)
while read -r sha path; do
  test "$(git -C "$repo" hash-object --no-filters "$work/candidate/$path")" = "$sha"
done <<'ARENA'
5721e3eaf0ed837b62896efba6555f6fb6e437b1 Progred/IdealTimelineRender.lean
0ff643e227e85306eb4b144949f03c4fa8a529c9 native/field.c
96369344f3f4099b93bb909af7e46d0e64f6cc18 Progred/NativeRasterWorkspace.lean
06e93d3ca6ed28cc60369b37f679d205acbd6411 Spike/NativeRasterArenaCheck.lean
3cc07ff27b29fdf2178690094ba60469873538c9 Spike/IdealRevisionProductPerf.lean
50ab01b9ea5af76b2914952b64ee3af89ce6b768 Spike/IdealRevisionProductCheck.lean
f307b21393b6688658577ac6b1f6e8a2972f88e9 studies/progred-ideal-revision-product/metrics.py
ARENA
cat >> "$work/candidate/lakefile.lean" <<'TARGET'

lean_exe native_raster_arena_check where
  root := `Spike.NativeRasterArenaCheck
  supportInterpreter := true
TARGET
# Both builds use identical original perf harness bytes. Only the candidate
# has the verified arena overlay, and its extra check is another test target.
cp "$work/candidate/Spike/IdealRevisionProductPerf.lean" "$work/baseline/Spike/"
cat >> "$work/baseline/lakefile.lean" <<'TARGET'

lean_exe ideal_revision_product_perf where
  root := `Spike.IdealRevisionProductPerf
  supportInterpreter := true
TARGET
printf 'Exact baseline/candidate inputs verified.\n'
phase=dependencies
(cd "$work/candidate"; bash scripts/native-macos-deps.sh) > "$work/deps.private.log" 2>&1
build() {
  local dir=$1
  shift
  (
    cd "$work/$dir"
    source scripts/native-macos-env.sh > "$work/$dir.env.private.log" 2>&1 || exit 2
    lake build "$@" > "$work/$dir.build.private.log" 2>&1
  ) || {
    python3 - "$work/$dir.build.private.log" <<'DIAGNOSTICS'
import pathlib,re,sys
p=pathlib.Path(sys.argv[1])
if p.exists():
    for line in p.read_text(errors="replace").splitlines():
        loc=r"(?:Progred/Ideal(?:TimelineRender|Timeline|Revision|Locality)\.lean|Progred/NativeRasterWorkspace\.lean|native/field\.c|Spike/NativeRasterArenaCheck\.lean|Spike/IdealRevisionProduct(?:Perf|Check)\.lean|lakefile\.lean)"
        line=re.sub(r"\x1b\[[0-9;]*m","",line)
        m=re.search(r"("+loc+r"):(\d+):(\d+):\s*(?:fatal )?error:\s*(.*)",line)
        if not m: m=re.search(r"(?:fatal )?error:\s*[^\n]*?("+loc+r"):(\d+):(\d+):\s*(.*)",line)
        if m:
            path,num,col,msg=m.groups()
            msg=re.sub(r"/[^\s:]+/(?:[^\s:]+)","<path>",msg)
            msg=re.sub(r"0x[0-9a-fA-F]{10,}","<hex>",msg)
            print(("Static compile diagnostic: "+path+":"+num+":"+col+": error: "+msg)[:320])
DIAGNOSTICS
    return 2
  }
}
phase=baseline-build
build baseline ideal_revision_product_perf
phase=candidate-build
build candidate progred ideal_timeline_core_check ideal_locality_check ideal_revision_product_perf ideal_revision_product_check ideal_timeline_editor_check native_raster_arena_check
phase=arena-abi
(
  cd "$work/candidate"
  nm -j -gU .lake/build/native/field.o > "$work/arena-defs.private.txt"
  nm -j -u .lake/build/ir/Progred/NativeRasterWorkspace.c.o.export .lake/build/ir/Progred/IdealTimelineRender.c.o.export > "$work/arena-refs.private.txt"
  for op in create seen write seed snapshot stats close; do
    if ! grep -Fxq "_progred_owned_raster_${op}" "$work/arena-defs.private.txt"; then
      printf 'Missing native arena definition: progred_owned_raster_%s\n' "$op"; exit 2
    fi
    if ! grep -Fxq "_progred_owned_raster_${op}" "$work/arena-refs.private.txt"; then
      printf 'Missing native arena reference: progred_owned_raster_%s\n' "$op"; exit 2
    fi
  done
)
printf 'Both native products compiled; starting existing core/locality/editor regressions.\n'
phase=regression
(
  cd "$work/candidate"
  source scripts/native-macos-env.sh > "$work/regression.env.private.log" 2>&1
  .lake/build/bin/ideal_timeline_core_check > "$work/core.private.log" 2>&1
  .lake/build/bin/ideal_locality_check > "$work/locality.private.log" 2>&1
  .lake/build/bin/ideal_timeline_editor_check "$work/editor-private" --draft-only > "$work/draft.private.log" 2>&1
  .lake/build/bin/ideal_timeline_editor_check "$work/editor-private-full" > "$work/editor-full.private.log" 2>&1
)
printf 'Existing native core, locality and editor draft gates passed.\n'
timed() {
  local dir=$1 exe=$2 label=$3
  (
    cd "$work/$dir"
    source scripts/native-macos-env.sh > "$work/$label.runtime-env.private.log" 2>&1
    /usr/bin/time -l ".lake/build/bin/$exe" > "$work/$label.private.log" 2> "$work/$label.private.stderr"
  )
  awk -v label="$label" '/maximum resident set size/ {print label, $1}' "$work/$label.private.stderr" >> "$work/rss.txt"
}
phase=baseline-perf
timed baseline ideal_revision_product_perf baseline
phase=candidate-perf
timed candidate ideal_revision_product_perf candidate
phase=candidate-certificates
timed candidate ideal_revision_product_check cert
# Run only one extra native arena executable after all original timed product
# workloads, so the same-host timing comparisons are not prewarmed by it.
phase=arena-protocol-actual-bridge
(
  cd "$work/candidate"
  source scripts/native-macos-env.sh > "$work/arena.env.private.log" 2>&1
  PROGRED_DISABLE_OWNED_RASTER=0 .lake/build/bin/native_raster_arena_check > "$work/arena.private.log" 2> "$work/arena.private.stderr"
  PROGRED_DISABLE_OWNED_RASTER=1 .lake/build/bin/native_raster_arena_check --pure-fallback > "$work/fallback.private.log" 2> "$work/fallback.private.stderr"
)
phase=aggregate
rc=0
python3 "$study/metrics.py" "$work/baseline.private.log" "$work/candidate.private.log" "$work/cert.private.log" "$work/rss.txt" "$out" || rc=$?
if [[ "$rc" != 0 && "$rc" != 3 ]]; then exit "$rc"; fi
phase=arena-aggregate
python3 "$study/native_arena_metrics.py" "$out" "$work/arena.private.log" "$work/fallback.private.log" "$rc"
exit "$rc"
