#!/usr/bin/env python3
"""Install independently elaborated variant delta into verified baseline closure."""
from pathlib import Path
from hashlib import file_digest,sha256
import json,os,shutil,sys,re
root=Path(__file__).resolve().parent.parent
os.chdir(root)
leaf='Progred.WasmExecutable';project=root/'project'
v=root/'recovery/object-cache-cross-variants';number=int(sys.argv[1]);assert number in [17,29]
d=v/str(number)
def digest(p):
    with p.open('rb') as f:return file_digest(f,'sha256').hexdigest()
def key(x):return sha256(json.dumps(x,sort_keys=True,separators=(',',':')).encode()).hexdigest()
def load(p):return json.loads(p.read_text())
m=load(d/'manifest.json');base=load(v/'baseline-closure.json')
assert m['number']==number and m['freshBuilt']==[leaf]
assert digest(v/'baseline-closure.json')==m['baselineClosureSha']
assert digest(v/'original.lean')==m['originalSourceSha']
assert digest(d/'proof.log')==m['proofLogSha'] and digest(d/'build32.log')==m['buildLogSha']
assert 'does not depend on any axioms' in (d/'proof.log').read_text()
assert not re.search(r'warning:.*declaration uses .sorry.',(d/'proof.log').read_text(),re.I)
assert [line.split()[1] for line in (d/'build32.log').read_text().splitlines() if line.startswith('OK ')]==[leaf]
new=load(d/'files/project/ci-closure.json');curr=load(project/'ci-closure.json')
assert new['modules']==base['modules']==curr['modules'] and new['targets']==base['targets']==curr['targets']
assert all(new['fingerprints'][mod]==base['fingerprints'][mod]==curr['fingerprints'][mod] for mod in base['modules'] if mod!=leaf)
assert new['fingerprints'][leaf]==m['leafFingerprint']
assert curr['fingerprints'][leaf]==m['previousFingerprint'],('Variant applied out of order',number)
src=project/'Progred/WasmExecutable.lean'
expected=(v/'original.lean') if number==17 else (v/'17/files/project/Progred/WasmExecutable.lean')
assert digest(src)==digest(expected)
s=load(d/'files/project/build-stamps'/ (leaf+'.json'))
assert new['fingerprints'][leaf]==key({'input':s['key'],'outputs':s['outputs']})
required={'project/Progred/WasmExecutable.lean','project/ci-closure.json','project/build-stamps/'+leaf+'.json'}
assert set(m['files'])==required|set(s['outputs'])
for rel,h in m['files'].items():
    p=(d/'files'/rel).resolve()
    assert p.is_relative_to(d/'files') and p.is_file() and digest(p)==h
    if rel not in required:
        assert rel=='aot-spike/generated/'+leaf+'.c' or rel.startswith('project/out/Progred/WasmExecutable.olean') or rel.startswith('project/out/Progred/WasmExecutable.ir')
        assert s['outputs'][rel]==h
# Remove only obsolete leaf sidecars; all current proof stamp outputs are
# independently checked again by the actual object compiler.
o=project/'out/Progred/WasmExecutable.olean'
for p in [o,*o.parent.glob(o.name+'.*'),*o.parent.glob(o.with_suffix('.ir').name+'*')]:
    p.unlink(missing_ok=True)
for rel,h in m['files'].items():
    p=root/rel;assert p.resolve().is_relative_to(root)
    shutil.copyfile(d/'files'/rel,p)
    assert digest(p)==h
for line in (root/'recovery/ci-source-sha256.txt').read_text().splitlines():
    h,rel=line.split('  ',1);p=root/rel
    if p!=src:assert digest(p)==h,('Unexpected installed source change',rel)
assert (project/'ci-closure.json').is_file()
print('Installed actual fresh proof/C/closure delta',number,flush=True)
