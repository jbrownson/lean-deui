#!/usr/bin/env bash
set -euo pipefail
repo=$(cd "$1" && pwd)
parent=$(cd "$2" && pwd)
out=$3
base=dbdb83abd217cef74047ff34f2bb5b9ec0215dc9
tree=af4f719c41864540de3775dced1ebeb1e5851c43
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
test "$(git -C "$repo" rev-parse HEAD^)" = "b140aa17c948337afc8cd57111016ecca9c5a121"
mkdir "$work/baseline" "$work/candidate"
git -C "$repo" archive "$base" | tar -xf - -C "$work/baseline"
git -C "$repo" archive HEAD | tar -xf - -C "$work/candidate"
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
a3cc2202f27ed11c9e0e84275acae9d39c8eb967 Progred/IdealLocality.lean
a33e13571111d4a5dbec9d4b4aca16ad8e133da0 Progred/IdealRevision.lean
3cc07ff27b29fdf2178690094ba60469873538c9 Spike/IdealRevisionProductPerf.lean
50ab01b9ea5af76b2914952b64ee3af89ce6b768 Spike/IdealRevisionProductCheck.lean
641128d45ff10dde01318263edc22f1335621699 lakefile.lean
9b47989e405cbeebcb7edf636d736eade21a01ca Spike/IdealTimelineEditorCheck.lean
f307b21393b6688658577ac6b1f6e8a2972f88e9 studies/progred-ideal-revision-product/metrics.py
CANDIDATE
# Both builds use identical perf harness bytes; only the baseline inserts
# the test target, not product code. The candidate compiles its real tree.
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
        m=re.search(r"(?:Progred/Ideal(?:TimelineRender|Timeline|Revision|Locality)\.lean|Spike/IdealRevisionProduct(?:Perf|Check)\.lean|lakefile\.lean):[0-9]+:[0-9]+:",line)
        if m and line.startswith("error:"):
            print(("Static compile diagnostic: "+line[m.start():])[:320])
DIAGNOSTICS
    return 2
  }
}
phase=baseline-build
build baseline ideal_revision_product_perf
phase=candidate-build
build candidate progred ideal_timeline_core_check ideal_locality_check ideal_revision_product_perf ideal_revision_product_check ideal_timeline_editor_check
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
phase=aggregate
python3 "$study/metrics.py" "$work/baseline.private.log" "$work/candidate.private.log" "$work/cert.private.log" "$work/rss.txt" "$out"
