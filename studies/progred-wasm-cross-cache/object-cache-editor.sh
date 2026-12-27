#!/usr/bin/env bash
# Same production link and actual browser editor probe; disposable checkout.
set -euo pipefail
cd "$(dirname "$0")/.."
expected="$1"
phase="$2"
case "$expected" in 24|36) ;; *) exit 2;; esac
python3 -u recovery/measured.py bash recovery/link-aot-app.sh 2>&1 | tee "recovery/ci-cross-link-$phase.log"
python3 recovery/check-link-symbols.py "recovery/ci-cross-link-$phase.log"
python3 browser-spike/prepare-manifests.py --require-aot
python3 browser-spike/pack.py aot | tee "recovery/ci-cross-pack-$phase.log"
worker=browser-spike/worker.js
backup="recovery/cross-worker-$phase.original.js"
cp "$worker" "$backup"
trap 'cp "$backup" "$worker"' EXIT
python3 - "$expected" <<'PY'
from pathlib import Path
import sys
p=Path('browser-spike/worker.js')
s=p.read_text();anchor="ready=true;post('ready',{textBackend});"
assert s.count(anchor)==1
n=int(sys.argv[1]);assert n in [24,36]
s=s.replace(anchor,f"if(Module._progred_object_cache_probe(7)!=={n})throw Error('Stale edited AOT object');console.log('OBJECT CACHE PROBE {n}');"+anchor,1)
p.write_text(s)
PY
WASM_PAGE='editor.html?aot=1&text=browser&forward=1' python3 -u recovery/measured.py python3 -u browser-spike/run.py 2>&1 | tee "recovery/ci-cross-editor-$phase.log"
python3 -c 'import json; assert json.load(open("browser-spike/editor-evidence.json"))["verified"]'
cp browser-spike/editor-evidence.json "recovery/cross-editor-$expected.json"
cp "$backup" "$worker"
trap - EXIT
