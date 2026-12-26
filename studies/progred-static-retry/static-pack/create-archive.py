#!/usr/bin/env python3
"""Create exact static-pack input from an existing CI build/download. No network."""
from pathlib import Path
import argparse,zipfile
p=argparse.ArgumentParser();p.add_argument('output',type=Path);p.add_argument('--root',type=Path)
args=p.parse_args();root=(args.root or Path(__file__).resolve().parent.parent).resolve()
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
if args.root:
    observed={str(path.relative_to(root)) for path in root.rglob('*') if path.is_file()}
    if observed!=set(files):raise SystemExit('Unexpected artifact file inventory: '+str(observed^set(files)))
with zipfile.ZipFile(args.output,'x',compression=zipfile.ZIP_DEFLATED,compresslevel=6) as z:
    for path in files:
        src=root/path
        if src.is_symlink() or not src.is_file() or not src.resolve().is_relative_to(root):raise SystemExit('Missing or unsafe verified input '+path)
        # Match the previous verified local archive compression so manifest pin
        # also verifies the gzip-repacked exact Wasm bytes. ZIP mtimes do not enter manifest.
        z.write(src,path)
