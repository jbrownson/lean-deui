#!/usr/bin/env python3
"""Exact reference/cross-run/link evidence guards for disposable AOT cache."""
from pathlib import Path
from hashlib import file_digest
import json,os,subprocess,sys,time
root=Path(__file__).resolve().parent.parent
os.chdir(root)
app=root/'aot-spike';rec=root/'recovery';project=root/'project';leaf='Progred.WasmExecutable'
def digest(p):
    with p.open('rb') as f:return file_digest(f,'sha256').hexdigest()
def load(p):return json.loads(p.read_text())
def write(p,v):
    p.write_text(json.dumps(v,indent=2));print(json.dumps(v,indent=2),flush=True)
def objects():
    modules=set(load(project/'ci-closure.json')['modules'])
    paths={p.stem:p for p in (app/'obj').glob('*.o')}
    assert set(paths)==modules
    return {m:digest(paths[m]) for m in sorted(modules)}
def report():
    p=load(rec/'ci-content-object-cache.json')
    assert p['verified'] and p['objectSha256']==objects()
    assert p['hitCount']+p['missCount']==len(p['objectSha256'])
    return p
def link():
    return {n:digest(app/'app'/n) for n in ['lean.js','lean.wasm','exports.txt']}
def editor(n):
    p=rec/f'cross-editor-{n}.json'
    assert load(p)['verified']
    return digest(p)
def closureSha():return digest(project/'ci-closure.json')
def cold():return load(rec/'cross-cold-input/cross-cold-manifest.json')
op=sys.argv[1]
if op=='strict':
    write(rec/'cross-strict.json',{'objects':objects(),'closureSha':closureSha()})
elif op=='cold':
    r=report();s=load(rec/'cross-strict.json')
    assert r['missCount']==len(s['objects']) and r['hitCount']==0 and r['cacheEligible']
    assert r['objectSha256']==s['objects'] and s['closureSha']==closureSha()
    write(rec/'cross-cold-objects.json',{'candidate':r,'strictParity':True,'closureSha':closureSha()})
elif op=='finish-cold':
    c=load(rec/'cross-cold-objects.json');assert c['candidate']['objectSha256']==objects()
    c.update({'linkSha':link(),'editorEvidenceSha':editor(24),'verified':True})
    write(rec/'cross-cold-manifest.json',c)
elif op=='warm':
    c=cold();r=report()
    assert c['verified'] and c['strictParity'] and c['closureSha']==closureSha()
    if r['toolKey']!=c['candidate']['toolKey']:
        # A different image/host/tool install must not be forced into a hit.
        assert r['hitCount']==0
        write(rec/'cross-inconclusive.json',{'reason':'different exact cross-run tool provenance; cache correctly missed',
              'coldToolKey':c['candidate']['toolKey'],'warmToolKey':r['toolKey'],
              'coldImage':c['candidate']['image'],'warmImage':r['image'],'candidate':r})
        raise SystemExit('Cross-run hit test inconclusive: different tool provenance')
    assert r['missCount']==0 and r['hitCount']==len(c['candidate']['objectSha256'])
    assert r['objectSha256']==c['candidate']['objectSha256'], 'Warm object bytes differ from strict reference'
    write(rec/'cross-warm-objects.json',{'candidate':r,'strictParity':True,'closureSha':closureSha()})
elif op=='finish-warm':
    c=cold();r=load(rec/'cross-warm-objects.json')
    assert r['candidate']['objectSha256']==objects()
    assert link()==c['linkSha'],'Cross-run relink differs'
    r.update({'linkSha':link(),'editorEvidenceSha':editor(24),'verified':True})
    write(rec/'cross-warm-manifest.json',r)
elif op=='changed':
    c=cold();r=report()
    assert r['toolKey']==c['candidate']['toolKey']
    assert r['misses']==[leaf] and r['hitCount']==len(r['objectSha256'])-1
    prior=c['candidate']['objectSha256'];now=r['objectSha256']
    assert set(now)==set(prior) and now[leaf]!=prior[leaf]
    assert all(now[m]==prior[m] for m in now if m!=leaf)
    # Fresh original strict command, exact leaf output path, independent
    # compiler invocation without candidate env/dependency bookkeeping.
    cc=root/'emsdk/upstream/emscripten/emcc'
    f=app/'generated'/(leaf+'.c');o=app/'obj'/(leaf+'.o')
    env={**os.environ,'EM_CONFIG':str(root/'emsdk/local-config.py'),'EMCC_CORES':'1'}
    subprocess.run([str(cc),'-I',str(root/'toolchain-wasm/include'),'-DLEAN_EMSCRIPTEN','-pthread',
       '-fwasm-exceptions','-fPIC','-O2','-c',str(f),'-o',str(o)],env=env,check=True,timeout=600)
    assert digest(o)==now[leaf],'Fresh strict changed object mismatch'
    assert objects()==now
    write(rec/'cross-changed-objects.json',{'candidate':r,'strictChangedParity':True,'closureSha':closureSha()})
elif op=='finish-changed':
    c=cold();r=load(rec/'cross-changed-objects.json')
    assert r['candidate']['objectSha256']==objects()
    assert link()['lean.wasm']!=c['linkSha']['lean.wasm']
    r.update({'linkSha':link(),'editorEvidenceSha':editor(36),'verified':True})
    write(rec/'cross-changed-manifest.json',r)
elif op in ['save-start','restore-start']:
    (rec/('cross-'+op+'.txt')).write_text(str(time.time_ns()))
elif op in ['save-end','restore-end']:
    start=int((rec/('cross-'+op.replace('-end','-start')+'.txt')).read_text())
    ms=(time.time_ns()-start)/1e6
    assert ms>=0
    path=rec/('cross-'+op.replace('-end','-timing')+'.json')
    key=os.environ['PROGRED_STUDY_CACHE_KEY']
    cache=app/'content-object-cache'
    n=sum(p.stat().st_size for p in cache.rglob('*') if p.is_file())
    write(path,{'actionWallMsIncludingStepOverhead':ms,'uncompressedCacheBytes':n,'key':key})
else:raise SystemExit('Unknown guard '+op)
