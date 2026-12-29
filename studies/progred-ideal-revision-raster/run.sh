#!/usr/bin/env bash
# Source-overlay native study. Only numeric summary escapes disposable work.
set -euo pipefail
repo=$(cd "$1" && pwd)
parent=$(cd "$2" && pwd)
out=$3
test -n "$out"
mkdir -p "$(dirname "$out")"
study="$repo/studies/progred-ideal-revision-raster"
base=ca0265a9cf6abdb3817b13a202ce2228d6e3418a
tree=f7e40e03e16d75e1d0e448262922366e5b7b8b31
work=$(mktemp -d "$parent/progred-ideal-revision.XXXXXX")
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
test "$(git -C "$repo" rev-parse "$base^{commit}")" = "$base"
test "$(git -C "$repo" rev-parse "$base^{tree}")" = "$tree"
git -C "$repo" archive "$base" | tar -xf - -C "$work"
while read -r sha path; do
  test "$(git -C "$repo" rev-parse "$base:$path")" = "$sha"
  test "$(git -C "$repo" hash-object --no-filters "$work/$path")" = "$sha"
done <<'PINNED_FILES'
abdb205d76c22662c21ce2f2117ad94bb287b990 Progred/CAD.lean
2ba8903213540a7f55d53ee5f3f6eed476af67e7 Progred/IdealLocality.lean
621593e67b2fa6b775fa455725903b0713f6e7bc Progred/IdealSweep.lean
ccb47a4c54000b078fe859866ee76edbc493cda6 Progred/IdealTimeline.lean
dd447f81e4f21a3224c22c783ed9ab69bbb6412c Progred/IdealTimelineRender.lean
2ed926202d7769a09480dc6f443b99b8f4a081c0 Progred/NativeExactField.lean
0d0446a4a82f4110396ed42c0cad852dd549a354 Progred/ProgressiveRaster.lean
965083b47f6b85217de9c2e3356665a11b1ec1bd examples/fidget-cube-ideal-timeline.gid
9fb13aa94a09f04b1f858337dd4702e900ae6bb7 lakefile.lean
12359f928f18e4a89ebd1444a0310b025931b17d lean-toolchain
6947e635197fbe4ffe12c98254b16bdd8a04aeba scripts/native-macos-deps.sh
026b97a2f7b1040ff084e0ccdb1dbf68dafa3b47 scripts/native-macos-env.sh
ea63213e4c017cf1b91a55a8b7bf439fd5cf6830 tests/fixtures/asymmetric-ideal.gid
PINNED_FILES
test "$(git -C "$repo" hash-object --no-filters "$study/IdealRevisionRasterStudy.lean")" = "df0a9a4158ad6f3013f2f61cda8d5024773d162a"
test ! -e "$work/Spike/IdealRevisionRasterStudy.lean"
cp "$study/IdealRevisionRasterStudy.lean" "$work/Spike/IdealRevisionRasterStudy.lean"
cat >> "$work/lakefile.lean" <<'TARGET'

lean_exe ideal_revision_raster_study where
  root := `Spike.IdealRevisionRasterStudy
  supportInterpreter := true
TARGET
test "$(git -C "$repo" hash-object --no-filters "$work/lakefile.lean")" = "8424b99ccfb32051b214e8677a3c289a6404ed99"
test "$(git -C "$repo" hash-object --no-filters "$work/Spike/IdealRevisionRasterStudy.lean")" = "df0a9a4158ad6f3013f2f61cda8d5024773d162a"
printf 'Pinned source overlay and exact input blobs verified.\n'
cd "$work"
phase=dependencies
# Use the established pinned macOS native dependency recipe. This is a
# hosted disposable runner, not a developer laptop. No GPU claim.
bash scripts/native-macos-deps.sh > "$work/deps.private.log" 2>&1
source scripts/native-macos-env.sh > "$work/env.private.log" 2>&1
phase=compile
if ! lake build ideal_revision_raster_study > "$work/compile.private.log" 2>&1; then
  # Only static diagnostic locations/single-line messages of the added
  # study or Lake overlay are emitted; no raw log/artifact upload.
  python3 - "$work/compile.private.log" <<'DIAGNOSTICS'
import re, sys, pathlib
for line in pathlib.Path(sys.argv[1]).read_text(errors="replace").splitlines():
    m = re.search(r"(?:Spike/IdealRevisionRasterStudy\.lean|lakefile\.lean):[0-9]+:[0-9]+:", line)
    if m and line.startswith("error:"):
        print(("Static compile diagnostic: " + line[m.start():])[:320])
DIAGNOSTICS
  exit 2
fi
test -x .lake/build/bin/ideal_revision_raster_study
printf 'Study compiled; starting exact native selected-raster gate.\n'
phase=runtime
set +e
/usr/bin/time -l .lake/build/bin/ideal_revision_raster_study > "$work/runtime.private.log" 2> "$work/runtime.private.stderr"
runtime_exit=$?
set -e
phase=aggregate
# Python receives raw logs only inside disposable work and emits a strict
# whitelist of case aggregates. No GID, raw raster, binary, graphs, or
# compiler artifacts are copied to the metrics directory.
python3 "$study/metrics.py" "$work/runtime.private.log" "$work/runtime.private.stderr" "$out" --runtime-exit "$runtime_exit"
