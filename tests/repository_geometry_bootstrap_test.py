#!/usr/bin/env python3
"""Actual repository camera and path geometry authority: native saved edits,
stable graph diffs, ordinary and direct Lean artifacts, native link and restore.
Run only in a disposable checkout with physical native workspace evidence.
"""
from pathlib import Path
import argparse, difflib, hashlib, json, os, shutil, subprocess, time

root=Path(__file__).resolve().parents[1]
os.chdir(root)
ap=argparse.ArgumentParser()
ap.add_argument('--physical',required=True,type=Path)
ap.add_argument('--out',required=True,type=Path)
a=ap.parse_args()
physical=a.physical.resolve(); out=a.out.resolve(); out.mkdir(parents=True,exist_ok=False)
b=root/'.lake/build'; exe=b/'bin'; lib=b/'lib/lean'; generated=b/'gid-source/Progred'
snapshots=b/'gid-direct-input/Progred'
modules=('OrbitCamera','Toolpaths')
paths={m:root/f'Progred/{m}.lean.gid' for m in modules}
saved={'OrbitCamera':physical/'OrbitCamera-edited.lean.gid','Toolpaths':physical/'Toolpaths.lean.gid'}
original={m:p.read_bytes() for m,p in paths.items()}
new={m:p.read_bytes() for m,p in saved.items()}
replacements={'OrbitCamera':(b'/720',b'/360'),'Toolpaths':(b'1e-12',b'1e-8')}
other={p:p.read_bytes() for p in (root/'Progred').glob('*.lean.gid') if p not in paths.values()}
rows=[]
def run(label,cmd,env=None):
    print('==',label,flush=True);t=time.monotonic()
    p=subprocess.run(list(map(str,cmd)),env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (out/f'{label}.log').write_bytes(p.stdout)
    rows.append({'stage':label,'seconds':round(time.monotonic()-t,3),'status':p.returncode})
    (out/'timings.json').write_text(json.dumps(rows,indent=2)+'\n')
    assert p.returncode==0,p.stdout.decode('utf-8','replace')
    return p.stdout.decode()
def stamp(p): return hashlib.sha256(p.read_bytes()).hexdigest(),p.stat().st_mtime_ns
def install(m,data):
    tmp=paths[m].with_suffix('.geometry-test-tmp');tmp.write_bytes(data);tmp.replace(paths[m])
def diff(m,before,after,suffix):
    lines=list(difflib.unified_diff(before.decode().splitlines(True),after.decode().splitlines(True),fromfile=m+'-before',tofile=m+'-after'))
    (out/f'{m}-{suffix}.diff').write_text(''.join(lines))
    assert sum(x.startswith('-') and not x.startswith('---') for x in lines)==1,(m,suffix,'deleted')
    assert sum(x.startswith('+') and not x.startswith('+++') for x in lines)==1,(m,suffix,'added')

targets=['lake','build','repository_geometry_probe','+Progred.OrbitSurface:olean','+Progred.IdealSweep:olean','+Progred.Slicing:olean','+Progred.Colors:olean']
cli=exe/'progred_lean'; probe=exe/'repository_geometry_probe'
assert all(not p.with_suffix('').exists() for p in paths.values())
run('initial',targets)
run('native-original',[probe,'original'])
for m in modules:
    run('direct-original-'+m,[cli,'check',paths[m],'--trusted'])
    run('export-'+m,[cli,'export',paths[m],out/f'{m}-original.lean'])
    assert not (generated/f'{m}.lean').exists()
    assert (snapshots/f'{m}.lean.gid').read_bytes()==original[m]
    # Native Save uses the stable bounded alias writer. A real single
    # spelling edit must be a one-line *graph* diff as well as source diff.
    diff(m,original[m],new[m],'graph')
    run('export-edited-'+m,[cli,'export',saved[m],out/f'{m}-edited.lean'])
    base=(out/f'{m}-original.lean').read_bytes();old,newtext=replacements[m]
    assert base.count(old)==1
    after=(out/f'{m}-edited.lean').read_bytes();assert after==base.replace(old,newtext)
    diff(m,base,after,'ordinary')
tracked={m:lib/f'Progred/{m}.olean' for m in modules}
tracked.update({'camera-consumer':lib/'Progred/OrbitSurface.olean','path-consumer':lib/'Progred/IdealSweep.olean','additive-consumer':lib/'Progred/Slicing.olean','unrelated':lib/'Progred/Colors.olean','native':probe})
initial={m:stamp(p) for m,p in tracked.items()}
run('no-op',targets);assert all(stamp(p)==initial[m] for m,p in tracked.items())
try:
    install('OrbitCamera',new['OrbitCamera'])
    run('orbit-edit',targets);run('native-orbit',[probe,'orbit'])
    assert (snapshots/'OrbitCamera.lean.gid').read_bytes()==new['OrbitCamera']
    assert not (generated/'OrbitCamera.lean').exists()
    assert stamp(tracked['OrbitCamera'])[0]!=initial['OrbitCamera'][0]
    assert stamp(tracked['camera-consumer'])[1]!=initial['camera-consumer'][1]
    assert all(stamp(tracked[m])==initial[m] for m in ['Toolpaths','path-consumer','additive-consumer','unrelated'])
    install('Toolpaths',new['Toolpaths'])
    run('toolpaths-edit',targets);run('native-both',[probe,'both'])
    assert (snapshots/'Toolpaths.lean.gid').read_bytes()==new['Toolpaths']
    assert not (generated/'Toolpaths.lean').exists()
    assert stamp(tracked['Toolpaths'])[0]!=initial['Toolpaths'][0]
    assert all(stamp(tracked[m])[1]!=initial[m][1] for m in ['path-consumer','additive-consumer'])
    assert stamp(tracked['unrelated'])==initial['unrelated']
    consumer=out/'GeometryConsumer.lean'
    consumer.write_text('''import Progred.OrbitCamera
import Progred.Toolpaths
open Progred
#guard (OrbitCamera.of ⟨360,0⟩).right.x < 0
#guard CAD.unitDirection ⟨1.000000001,0,0⟩
example : OrbitCamera.of .home = .home := OrbitCamera.of_home
#check CAD.mapPaths_rows
#check CAD.mapPaths_append
#check CAD.Face.inverse_inverse
#check CAD.orientedSweeps_append
#print axioms OrbitCamera.of_home
#print axioms CAD.orientedSweeps_append
''')
    run('ordinary-downstream',['lean',consumer],dict(os.environ,LEAN_PATH=str(lib)))
    direct=out/'direct'
    # Lean resolves a top-level namespace from one search-path root.
    # Use a disposable symlink overlay for unchanged dependency artifacts;
    # actual direct-authority module files are newly generated, never aliases.
    shutil.copytree(lib,direct,copy_function=os.symlink)
    try:
        for m in modules:
            for p in (direct/'Progred').glob(m+'.*'):p.unlink()
            run('direct-artifact-'+m,[cli,'compile',paths[m],direct/f'Progred/{m}.olean','--trusted'])
            assert not (direct/f'Progred/{m}.olean').is_symlink()
        run('direct-downstream',['lean',consumer],dict(os.environ,LEAN_PATH=str(direct)))
    finally:
        shutil.rmtree(direct)
finally:
    for m,data in original.items():install(m,data)
    run('restore',targets);run('native-restored',[probe,'original'])
assert all(p.read_bytes()==original[m] for m,p in paths.items())
assert all((snapshots/f'{m}.lean.gid').read_bytes()==original[m] and
    not (generated/f'{m}.lean').exists() for m in modules)
assert all(p.read_bytes()==x for p,x in other.items())
assert all(stamp(tracked[m])[0]==initial[m][0] for m in ['OrbitCamera','Toolpaths','native'])
print('Verified two actual repository GID authorities, exact one-line native Save diffs, mixed proof/artifact/link behavior, restoration and unchanged other authorities.')
(out/'verified.txt').write_text('true\n')
