from pathlib import Path
import shutil,json,re,sys
p=Path(__file__).resolve().parent.parent;root=p/'toolchain-wasm/lib/lean'
for d in ('Deui','Progred','Embedded'):
 if (p/'project/out'/d).exists():shutil.copytree(p/'project/out'/d,root/d,dirs_exist_ok=True)
for f in (p/'module-cad').glob('HostBootstrap.*'):
 if not f.name.endswith('.lean'):shutil.copy2(f,root/f.name)
for kind,modules,private in [('editor',('Init','Std','Lean','HostBootstrap','Deui','Progred','Embedded'),True),('cad',('Init','Std','Lean','CAD'),False),('init',('Init',),False),('cadnarrow',('Init','CADNarrowPublic'),False)]:
 files=[]
 for m in modules:
  for f in [*root.glob(m+'.*'),*root.joinpath(m).rglob('*')]:
   suffixes=('.olean','.olean.private','.olean.server','.ir','.ir.sig') if private else ('.olean','.ir','.ir.sig')
   if f.is_file() and f.name.endswith(suffixes):files.append(str(f.relative_to(root)))
 (p/f'browser-spike/manifest-{kind}.json').write_text(json.dumps(files));print(kind,len(files),sum((root/f).stat().st_size for f in files))

# AOT editor has compiled all editor functions into Wasm. Only modules
# dynamically imported by WasmSession.start need their metadata and IR files.
# Resolve the exact pinned source import DAG, not broad directory globs.
source_roots = [p/'project', p/'lean4-cauli/src']
def source(m):
    for base in source_roots:
        f = base.joinpath(*m.split('.')).with_suffix('.lean')
        if f.exists(): return f
    raise FileNotFoundError('No pinned source for dynamic import: '+m)
seen = set()
def visit(m):
    if m in seen: return
    seen.add(m)
    for line in source(m).read_text().splitlines():
        a = re.match(r'^(?:(?:public|private|meta)\s+)*import\s+(.+)',line)
        if not a: continue
        for dep in a[1].split():
            if dep == 'all': continue
            if not re.fullmatch(r'[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*',dep): break
            # Source import lines never require comments as module names.
            visit(dep)
visit('Init'); visit('Progred.Prelude')
files=[];missing=[]
for m in sorted(seen):
    for suffix in ('.olean','.olean.private','.olean.server','.ir','.ir.sig'):
        f=root.joinpath(*m.split('.')).with_suffix(suffix)
        # with_suffix would discard a final path-component suffix only, which
        # module components here do not contain.
        if f.is_file(): files.append(str(f.relative_to(root)))
    if not root.joinpath(*m.split('.')).with_suffix('.olean').exists():
        missing.append(m);print('AOT pending metadata:',m)
(p/'browser-spike/manifest-aot.json').write_text(json.dumps(files))
print('aot',len(seen),'modules,',len(files),'files',sum((root/f).stat().st_size for f in files))
if '--require-aot' in sys.argv and missing: raise SystemExit(f"Missing AOT metadata for {len(missing)} modules")
