#!/usr/bin/env python3
"""Actual graph-authoritative source reader: native Save, incremental stock
Lake, independent direct compiler artifact and ordinary consumer. Disposable
checkout only; restores the exact tracked GID even after a failed check."""
from pathlib import Path
import argparse, difflib, hashlib, json, os, shutil, subprocess, time

root=Path(__file__).resolve().parents[1]
os.chdir(root)
ap=argparse.ArgumentParser()
ap.add_argument('--physical',required=True,type=Path)
ap.add_argument('--out',required=True,type=Path)
a=ap.parse_args()
out=a.out.resolve();out.mkdir(parents=True,exist_ok=False)
physical=a.physical.resolve()
b=root/'.lake/build'; lib=b/'lib/lean'; exe=b/'bin'
authority=root/'Progred/LeanImport.lean.gid'
generated=b/'gid-source/Progred/LeanImport.lean'
snapshot=b/'gid-direct-input/Progred/LeanImport.lean.gid'
canonical=snapshot.with_suffix(snapshot.suffix+'.canonical')
native=exe/'native_source_workspace_check'
original=authority.read_bytes()
edited=(physical/'LeanImport-edited.lean.gid').read_bytes()
other={p:p.read_bytes() for p in (root/'Progred').glob('*.lean.gid') if p!=authority}
assert set(p.name for p in other) >= {m+".lean.gid" for m in
    ("Scrub","Completion","Colors","OrbitCamera","Toolpaths","LeanBuildMain",
     "KindAuthoring","ProjectionStarter")}
assert not authority.with_suffix('').exists()
assert all(not p.with_suffix('').exists() for p in other)
env=dict(os.environ,LEAN_PATH=str(lib))
cli=[str(exe/'progred_lean')] if (exe/'progred_lean').exists() else [
    'lean','--run','Progred/LeanImportMain.lean']
targets=['lake','build','native_source_workspace_check','Progred','+Progred.Main:olean']
rows=[]
def run(label,cmd,environment=env):
    print('==',label,flush=True);t=time.monotonic()
    p=subprocess.run(list(map(str,cmd)),env=environment,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (out/f'{label}.log').write_bytes(p.stdout)
    rows.append({'stage':label,'seconds':round(time.monotonic()-t,3),'status':p.returncode})
    (out/'timings.json').write_text(json.dumps(rows,indent=2)+'\n')
    assert p.returncode==0,p.stdout.decode('utf-8','replace')
    return p.stdout.decode()
def stamp(p):
    return hashlib.sha256(p.read_bytes()).hexdigest(),p.stat().st_mtime_ns
def install(data):
    tmp=authority.with_suffix('.leanimport-test-tmp')
    tmp.write_bytes(data);tmp.replace(authority)
def diff(before,after,label):
    lines=list(difflib.unified_diff(before.decode().splitlines(True),after.decode().splitlines(True),fromfile=label+'-before',tofile=label+'-after'))
    (out/f'{label}.diff').write_text(''.join(lines))
    assert sum(x.startswith('-') and not x.startswith('---') for x in lines)==1
    assert sum(x.startswith('+') and not x.startswith('+++') for x in lines)==1
def probe_text(expected):
    return f'''import Progred.LeanImport
open Lean Progred
def probeHeading : String := Id.run do
  let text := String.ofList (List.replicate 100 'x')
  let stx := Syntax.atom (.synthetic ⟨0⟩ ⟨text.utf8ByteSize⟩ true) text
  let r := LeanImport.fromSyntax text.toUTF8 .missing #[stx] [] [] false
  return r.blocks.head?.map (·.heading) |>.getD ""
#guard probeHeading.length == {expected}
-- fromSyntax calls a partial parser-tree traversal: the concrete fallback
-- is a checked executable observation, not a kernel-reducible theorem.
example (bytes : List UInt8) (p : LeanData.Piece) :
    (LeanData.checked bytes p).bytes = bytes := LeanData.checked_bytes bytes p
#check LeanData.checked_bytes
#print axioms LeanData.checked_bytes
'''
run('initial',targets)
run('native-original',[native,'--leanimport-linked-probe','72'])
run('direct-original',cli+['check',authority,'--trusted'])
run('export-original',cli+['export',authority,out/'original.lean'])
run('export-edited',cli+['export',physical/'LeanImport-edited.lean.gid',out/'edited.lean'])
base=(out/'original.lean').read_bytes()
assert not generated.exists() and snapshot.read_bytes()==original
canonical_before=stamp(canonical)
assert base.count(b'first.take 72')==1
assert (out/'edited.lean').read_bytes()==base.replace(b'first.take 72',b'first.take 40')
diff(original,edited,'graph')
diff(base,(out/'edited.lean').read_bytes(),'ordinary')
tracked={'reader':lib/'Progred/LeanImport.olean',
         'capture':lib/'Progred/LeanAuthoritative/Capture.olean',
         'workspace':lib/'Progred/NativeSourceWorkspace.olean',
         'native':native,'unrelated':lib/'Progred/Colors.olean',
         'seed':exe/'gid_seed_export','stage1':exe/'gid_build_export'}
initial={k:stamp(p) for k,p in tracked.items()}
consumer=out/'Consumer.lean'
consumer.write_text(probe_text(72))
run('ordinary-original',['lean',consumer])
run('no-op',targets)
assert all(stamp(p)==initial[k] for k,p in tracked.items())
try:
    install(original+b'\n')
    run('format-only',targets)
    assert not generated.exists() and snapshot.read_bytes()==original+b'\n'
    assert stamp(canonical)==canonical_before
    assert all(stamp(p)==initial[k] for k,p in tracked.items())
    install(edited)
    run('graph-edit',targets)
    assert not generated.exists() and snapshot.read_bytes()==edited
    run('export-built-edit',cli+['export',authority,out/'built-edit.lean'])
    assert (out/'built-edit.lean').read_bytes()==(out/'edited.lean').read_bytes()
    run('native-edited',[native,'--leanimport-linked-probe','40'])
    assert all(stamp(tracked[k])[1]!=initial[k][1] for k in ['reader','capture','workspace','native'])
    assert all(stamp(tracked[k])==initial[k] for k in ['unrelated','seed','stage1'])
    consumer.write_text(probe_text(40))
    run('ordinary-edited',['lean',consumer])
    direct=out/'direct'
    shutil.copytree(lib,direct,copy_function=os.symlink)
    try:
        for p in (direct/'Progred').glob('LeanImport.*'):p.unlink()
        run('direct-artifact',cli+['compile',authority,direct/'Progred/LeanImport.olean','--trusted'])
        assert not (direct/'Progred/LeanImport.olean').is_symlink()
        run('direct-edited',['lean',consumer],dict(env,LEAN_PATH=str(direct)))
    finally:
        shutil.rmtree(direct)
finally:
    install(original)
    run('restore',targets)
    run('native-restored',[native,'--leanimport-linked-probe','72'])
assert authority.read_bytes()==original
assert all(p.read_bytes()==v for p,v in other.items())
assert not generated.exists() and snapshot.read_bytes()==original
run('export-restored',cli+['export',authority,out/'restored.lean'])
assert (out/'restored.lean').read_bytes()==base
assert all(stamp(tracked[k])[0]==initial[k][0] for k in tracked)
(out/'verified.txt').write_text('true\n')
print('Verified actual LeanImport graph-only native Save, one-line identity-preserving diffs, format-only no-op, mixed direct and stock proofs, actual linked fallback behavior, exact restoration.')
