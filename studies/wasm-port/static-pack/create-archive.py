#!/usr/bin/env python3
"""Make the exact verified runtime input ZIP from this CI build, no network."""
from pathlib import Path
import sys,zipfile
root=Path(__file__).resolve().parent.parent
profile=(root/'project/wasm-profile').read_text().strip()
if profile not in ('baseline','current'):raise SystemExit('Unexpected source profile')
files=['aot-spike/app/lean.js','aot-spike/app/lean.wasm','aot-spike/app/package.json',
 'browser-spike/library-aot.tar.gz','browser-spike/manifest-aot.json',
 'browser-spike/editor.html','browser-spike/editor.mjs','browser-spike/worker.js',
 'browser-spike/scene.mjs','browser-spike/events.mjs','browser-spike/stream-archive.js',
 'browser-spike/serve.py','project/examples/odd-squares.gid',
 'project/wasm-source-tree','project/wasm-profile','project/assets/NotoSans-Regular.ttf',
 'project/assets/NotoSansMono-Regular.ttf']
if profile=='current':files.append('project/examples/fidget-cube.gid')
with zipfile.ZipFile(sys.argv[1],'x',compression=zipfile.ZIP_DEFLATED,compresslevel=6) as z:
    for path in files:
        if not (root/path).is_file():raise SystemExit('Missing verified input '+path)
        z.write(root/path,path)
