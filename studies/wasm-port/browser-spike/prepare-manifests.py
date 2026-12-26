from pathlib import Path
import shutil,json
p=Path(__file__).resolve().parent.parent;root=p/'toolchain-wasm/lib/lean'
for d in ('Deui','Progred'):
 if (p/'project/out'/d).exists():shutil.copytree(p/'project/out'/d,root/d,dirs_exist_ok=True)
for f in (p/'module-cad').glob('HostBootstrap.*'):
 if not f.name.endswith('.lean'):shutil.copy2(f,root/f.name)
for kind,modules,private in [('editor',('Init','Std','Lean','HostBootstrap','Deui','Progred'),True),('cad',('Init','Std','Lean','CAD'),False),('init',('Init',),False)]:
 files=[]
 for m in modules:
  for f in [*root.glob(m+'.*'),*root.joinpath(m).rglob('*')]:
   suffixes=('.olean','.olean.private','.olean.server','.ir','.ir.sig') if private else ('.olean','.ir','.ir.sig')
   if f.is_file() and f.name.endswith(suffixes):files.append(str(f.relative_to(root)))
 (p/f'browser-spike/manifest-{kind}.json').write_text(json.dumps(files));print(kind,len(files),sum((root/f).stat().st_size for f in files))
