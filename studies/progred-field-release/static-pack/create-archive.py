#!/usr/bin/env python3
"""Create exact static-pack input from an existing CI build/download. No network."""
from pathlib import Path
import argparse,zipfile
p=argparse.ArgumentParser();p.add_argument('output',type=Path);p.add_argument('--root',type=Path)
args=p.parse_args();root=(args.root or Path(__file__).resolve().parent.parent).resolve()
profile=(root/'project/wasm-profile').read_text().strip()
if profile not in ('baseline','current'):raise SystemExit('Unexpected source profile')
text_backend=(root/'project/wasm-text-backend').read_text().strip() if (root/'project/wasm-text-backend').exists() else 'fallback'
if text_backend not in ('browser','fallback'):raise SystemExit('Unexpected text backend')
files=['aot-spike/app/lean.js','aot-spike/app/lean.wasm','aot-spike/app/package.json',
 'browser-spike/library-aot.tar.gz','browser-spike/manifest-aot.json',
 'browser-spike/editor.html','browser-spike/editor.mjs','browser-spike/worker.js',
 'browser-spike/scene.mjs','browser-spike/events.mjs','browser-spike/stream-archive.js',
 'browser-spike/serve.py','project/examples/odd-squares.gid',
 'project/wasm-source-tree','project/wasm-profile','project/assets/NotoSans-Regular.ttf',
 'project/assets/NotoSansMono-Regular.ttf']
if profile!='current' or text_backend!='browser':raise SystemExit('Field release requires current/browser')
files.extend(['project/examples/fidget-cube.gid','project/examples/woven-orb.gid','project/examples/fidget-cube-ideal.gid','project/examples/fidget-cube-ideal-160.gid'])
files.extend('browser-spike/fidget-assets/'+name for name in ('manifest.json','exact-f64-worker.mjs','fidget-worker.mjs','geometry_spike.js','geometry_spike_bg.wasm','probe.mjs','exact-probe.mjs'))
files.extend('browser-spike/ideal-assets/'+name for name in ('manifest.json','ideal-worker.mjs','probe.mjs'))
domain_marker=root/'project/wasm-domain-fixtures'
if domain_marker.exists():
    mode=domain_marker.read_text().strip()
    if mode not in ('0','1'):raise SystemExit('Invalid domain fixture profile')
    files.append('project/wasm-domain-fixtures')
    if mode=='1':
        if profile!='current' or text_backend!='browser':raise SystemExit('Invalid domain source/text profile')
        files.extend('project/examples/'+slug+'.gid' for slug in ('nonogram','evidence','programmable-slice'))
source_marker=root/'project/wasm-source-reader'
if source_marker.exists():
    source_mode=source_marker.read_text().strip()
    if source_mode not in ('0','1'):raise SystemExit('Invalid source reader marker')
    files.append('project/wasm-source-reader')
    if source_mode=='1':
        if not domain_marker.exists() or domain_marker.read_text().strip()!='1':raise SystemExit('Source reader requires domain profile')
        files.append('project/examples/editor-source.gid')
if (root/'project/wasm-text-backend').exists():files.append('project/wasm-text-backend')
if (root/'browser-spike/text-assets.js').is_file():files.append('browser-spike/text-assets.js')
if text_backend=='browser':files.extend(['browser-spike/browser-text-core.js','aot-spike/app/browser-text.json'])
if args.root:
    observed={str(path.relative_to(root)) for path in root.rglob('*') if path.is_file()}
    if observed!=set(files):raise SystemExit('Unexpected artifact file inventory: '+str(observed^set(files)))
with zipfile.ZipFile(args.output,'x',compression=zipfile.ZIP_DEFLATED,compresslevel=6) as z:
    for path in files:
        src=root/path
        if src.is_symlink() or not src.is_file() or not src.resolve().is_relative_to(root):raise SystemExit('Missing or unsafe verified input '+path)
        z.write(src,path)
