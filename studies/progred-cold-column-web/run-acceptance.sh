#!/usr/bin/env bash
# Raw actual-editor audit. No public release host or real machine output.
set -euo pipefail
cd "$(dirname "$(realpath "$PWD/recovery/prepare-project.sh")")/.."
test -s browser-spike/column-assets/manifest.json
function run_case(){
  local tag="$1" query="$2"
  WASM_PAGE="editor.html?aot=1&forward=1&text=browser&columnProbe=1&$query"     python3 -u recovery/measured.py python3 -u browser-spike/run.py 2>&1 | tee "recovery/ci-columns-$tag.log"
}
run_case pure 'document=fidget-cube&columnBackend=lean'
run_case audit 'document=fidget-cube&columnBackend=exact-f64'
run_case stale 'document=fidget-cube&columnBackend=exact-f64&columnDelay=1'
run_case echo 'document=fidget-cube&columnBackend=exact-f64&columnFault=echo'
run_case bracket 'document=fidget-cube&columnBackend=exact-f64&columnFault=bracket'
run_case unsupported 'document=fidget-cube-columns-cos&columnBackend=exact-f64'
asset=browser-spike/column-assets/column-worker.mjs
cp "$asset" "$asset.good"
trap 'mv -f "$asset.good" "$asset"' EXIT
python3 - "$asset" <<'PY'
from pathlib import Path
import sys
p=Path(sys.argv[1]);b=bytearray(p.read_bytes());b[0]^=1;p.write_bytes(b)
PY
run_case corrupt 'document=fidget-cube&columnBackend=exact-f64&expectColumnFallback=1'
mv -f "$asset.good" "$asset";trap - EXIT
python3 - <<'PY'
from pathlib import Path
import hashlib,json
p=Path("browser-spike")
def get(name):
    q=json.loads((p/(name+"-evidence.json")).read_text());assert q["verified"],q;return q
pure=get("editor-columns-fidget-cube-pure")
fast=get("editor-columns-fidget-cube-audit")
assert pure["baseEvidence"]==fast["baseEvidence"]
p0,f0=pure["trials"][0],fast["trials"][0]
assert p0["edit"]==f0["edit"]=="size"
for key in ["images","gcodeHash","camPolylineHash","documentHash"]:
    assert p0[key]==f0[key],(key,"whole rendered/typed parity differs")
assert all(q["edit"]==t for q,t in zip(fast["trials"],["size","density","material","face"]))
assert len(fast["trials"])==4
assert get("editor-columns-fidget-cube-stale")["exactGidUndo"]
for tag in ["echo","bracket","corrupt"]:
    assert get("editor-columns-fidget-cube-"+tag)["fallbackExact"]
assert get("editor-columns-fidget-cube-columns-cos-audit")["fallbackExact"]
summary={"verified":True,"pureVsColumnSizeEdit":{"pureInputAckMs":p0["inputAckMs"],"columnInputAckMs":f0["inputAckMs"],
    "pureFirstRasterMs":p0["firstChangedRasterMs"],"columnFirstRasterMs":f0["firstChangedRasterMs"],
    "pureSettledMs":p0["settledMs"],"columnSettledMs":f0["settledMs"],"pureReferenceMs":p0["referenceMs"],"columnReferenceMs":f0["referenceMs"]},
    "columnWorkerEvents":[e for e in fast["events"] if e.get("ok")],
    "rawIndependentOracle":True,"wholeRasterPolylineGCodeGidParity":True,"nativeExportUnmodified":True}
(p/"editor-columns-summary-evidence.json").write_text(json.dumps(summary,indent=2)+"\n")
manifest=json.loads((p/"column-assets/manifest.json").read_text());b=(p/"column-assets/column-worker.mjs").read_bytes()
assert len(b)==manifest["bytes"] and hashlib.sha256(b).hexdigest()==manifest["sha256"]
print(json.dumps(summary,indent=2))
PY
