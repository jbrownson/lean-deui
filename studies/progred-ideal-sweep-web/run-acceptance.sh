#!/usr/bin/env bash
# Run only in the isolated prepared raw editor Wasm workspace; never deploy.
set -euo pipefail
test -s browser-spike/ideal-assets/manifest.json
python3 - <<'PY'
import hashlib,json,pathlib
root=pathlib.Path('browser-spike/ideal-assets')
d=json.loads((root/'manifest.json').read_text()); b=(root/'ideal-worker.mjs').read_bytes()
assert d['path']=='/browser-spike/ideal-assets/ideal-worker.mjs'
assert d['bytes']==len(b)<=1000000 and d['sha256']==hashlib.sha256(b).hexdigest()
PY
run(){
  local doc="$1" tag="$2" query="$3"
  WASM_PAGE="editor.html?aot=1&forward=1&document=$doc&text=browser&ideal=1$query" \
    python3 -u recovery/measured.py python3 -u browser-spike/run.py 2>&1 | tee "recovery/ci-ideal-$doc-$tag.log"
  python3 -c 'import json,sys; assert json.load(open(sys.argv[1]))["verified"]' "browser-spike/editor-ideal-$doc-$tag-evidence.json"
}
run fidget-cube-ideal audit ''
run fidget-cube-ideal-160 audit ''
python3 - <<'PY'
import json
for doc,n in [('fidget-cube-ideal',96),('fidget-cube-ideal-160',160)]:
    r=json.load(open(f'browser-spike/editor-ideal-{doc}-audit-evidence.json'))
    assert r['verified'] and r['exactFinalPaint'] and r['exactPayload'] and r['base']['resolution']==n
    if n==96:assert r['exactGidUndo'] and r['exactTypedGcode'] and {x['edit'] for x in r['trials']}=={'material','density10','depth16','size36'}
PY
run fidget-cube-ideal stale '&idealDelay=1'
python3 -c 'import json; r=json.load(open("browser-spike/editor-ideal-fidget-cube-ideal-stale-evidence.json")); assert r["staleDropped"] and r["exactGidUndo"] and r["obsolete"]["held"]'
target=browser-spike/ideal-assets/ideal-worker.mjs
original=$(mktemp)
cp "$target" "$original"
trap 'cp "$original" "$target"; rm -f "$original"' EXIT
python3 -c 'from pathlib import Path; p=Path("browser-spike/ideal-assets/ideal-worker.mjs"); b=bytearray(p.read_bytes()); b[-1]^=1; p.write_bytes(b)'
run fidget-cube-ideal corrupt '&expectIdealFallback=1'
python3 -c 'import json; r=json.load(open("browser-spike/editor-ideal-fidget-cube-ideal-corrupt-evidence.json")); assert r["corruptFallback"] and r["exactFinalPaint"]'
