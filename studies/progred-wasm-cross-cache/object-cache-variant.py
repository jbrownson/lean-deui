#!/usr/bin/env python3
"""Fresh real build32 leaf variants, after baseline closure artifact upload."""
from pathlib import Path
from hashlib import file_digest,sha256
import json,os,re,shutil,subprocess,sys
root=Path(__file__).resolve().parent.parent
os.chdir(root)
project=root/'project';leaf='Progred.WasmExecutable'
src=project/'Progred/WasmExecutable.lean'
stamp=project/'build-stamps'/(leaf+'.json')
closure=project/'ci-closure.json';out=root/'recovery/object-cache-cross-variants'
out.mkdir(exist_ok=False)
assert (project/'wasm-profile').read_text().strip()=='current'
assert (project/'wasm-text-backend').read_text().strip()=='browser'
assert (project/'wasm-domain-fixtures').read_text().strip()=='0'
assert (project/'wasm-source-reader').read_text().strip()=='0'
def digest(p):
    with p.open('rb') as f:return file_digest(f,'sha256').hexdigest()
def key(v):return sha256(json.dumps(v,sort_keys=True,separators=(',',':')).encode()).hexdigest()
def load(p):return json.loads(p.read_text())
baseline=load(closure)
assert leaf in baseline['modules'] and baseline['targets']==[leaf,'Progred.SlimChecks']
original=src.read_text();shutil.copyfile(src,out/'original.lean')
shutil.copyfile(closure,out/'baseline-closure.json')
# Explicitly prove this is still a leaf in the current actual target closure.
for m in baseline['modules']:
    if m==leaf:continue
    p=project/Path(*m.split('.')).with_suffix('.lean')
    imports=[d for line in p.read_text().splitlines() if (match:=re.match(r'^(?:(?:public|meta) )*import\s+(.+)',line)) for d in match.group(1).split()]
    assert leaf not in imports,('Not a leaf',m)

previous=baseline
for number in [17,29]:
    d=out/str(number);d.mkdir()
    src.write_text(original+f'''

@[export progred_object_cache_probe]
def objectCacheProbe (n : UInt32) : UInt32 := n + {number}

theorem objectCacheProbe_law : objectCacheProbe 7 = objectCacheProbe 0 + 7 := rfl
#print axioms objectCacheProbe_law
''')
    log=d/'build32.log'
    cmd=[sys.executable,'-u','build32.py','-j',os.environ['PROGRED_NATIVE_JOBS'],'--emit-c',*baseline['targets']]
    with log.open('w') as f:
        subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT,check=True)
    print(log.read_text(),flush=True)
    built=[line.split()[1] for line in log.read_text().splitlines() if line.startswith('OK ')]
    assert built==[leaf],('Expected only real leaf re-elaboration',built)
    for line in (root/'recovery/ci-source-sha256.txt').read_text().splitlines():
        h,rel=line.split('  ',1);p=root/rel
        if p!=src:assert digest(p)==h,('Unexpected source change',rel)
    c=load(closure);s=load(stamp)
    assert c['targets']==baseline['targets'] and c['modules']==baseline['modules']
    assert {m for m in c['modules'] if c['fingerprints'][m]!=previous['fingerprints'][m]}=={leaf}
    assert c['fingerprints'][leaf]==key({'input':s['key'],'outputs':s['outputs']})
    proof=project/'logs'/(leaf+'.log')
    assert 'does not depend on any axioms' in proof.read_text()
    assert not re.search(r'warning:.*declaration uses .sorry.',proof.read_text(),re.I)
    shutil.copyfile(proof,d/'proof.log')
    # Capture only real fresh native leaf outputs plus changed stamp/source
    # and complete fresh closure fingerprint map; baseline artifact is separate.
    files=[src,stamp,closure]
    for rel,h in s['outputs'].items():
        p=(root/rel).resolve()
        assert p.is_relative_to(root) and digest(p)==h,rel
        assert rel=='aot-spike/generated/'+leaf+'.c' or rel.startswith('project/out/Progred/WasmExecutable.olean') or rel.startswith('project/out/Progred/WasmExecutable.ir'),rel
        files.append(p)
    recorded={}
    for p in files:
        rel=str(p.relative_to(root));target=d/'files'/rel
        target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,target)
        recorded[rel]=digest(target)
    manifest={'number':number,'freshBuilt':built,'leafFingerprint':c['fingerprints'][leaf],
              'previousFingerprint':previous['fingerprints'][leaf],
              'baselineClosureSha':digest(out/'baseline-closure.json'),
              'originalSourceSha':digest(out/'original.lean'),'files':recorded,
              'proofLogSha':digest(d/'proof.log'),'buildLogSha':digest(log)}
    (d/'manifest.json').write_text(json.dumps(manifest,indent=2))
    previous=c
a=(out/'17/files/project/Progred/WasmExecutable.lean').read_text()
b=(out/'29/files/project/Progred/WasmExecutable.lean').read_text()
assert a.replace(' := n + 17',' := n + 29',1)==b
print('Fresh actual source/proof/C variant deltas verified; no cache save.',flush=True)
