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
def provenance(p,path):
    assert digest(path)==p['provenanceManifestSha']
    v=load(path)
    assert v['toolKey']==p['toolKey'] and v['componentHashes']==p['componentHashes']
    return v
def report():
    p=load(rec/'ci-content-object-cache.json')
    assert p['verified'] and p['objectSha256']==objects()
    assert p['hitCount']+p['missCount']==len(p['objectSha256'])
    provenance(p,rec/'ci-content-object-provenance.json')
    return p
def mapdiff(a,b):
    return {'added':{k:b[k] for k in sorted(set(b)-set(a))},
            'removed':{k:a[k] for k in sorted(set(a)-set(b))},
            'changed':{k:[a[k],b[k]] for k in sorted(set(a)&set(b)) if a[k]!=b[k]}}
def provenance_diff(c,r):
    a=provenance(c['candidate'],rec/'cross-cold-input/cross-cold-provenance.json')
    b=provenance(r,rec/'ci-content-object-provenance.json')
    changed=sorted(k for k in set(a['componentHashes'])|set(b['componentHashes'])
                   if a['componentHashes'].get(k)!=b['componentHashes'].get(k))
    result={'changedComponents':changed,
            'componentHashes':mapdiff(a['componentHashes'],b['componentHashes']),
            'sdkFiles':mapdiff(a['sdkFiles'],b['sdkFiles']),
            'pythonFiles':mapdiff(a['pythonFiles'],b['pythonFiles']),
            'host':mapdiff(a['host'],b['host']),
            'envValueHashes':mapdiff(a['envValueHashes'],b['envValueHashes']),
            'platform':[a['platform'],b['platform']],'image':[a['image'],b['image']]}
    (rec/'cross-provenance-diff.json').write_text(json.dumps(result,indent=2))
    # Log summary only. Exact changed/added/removed paths and digests are
    # available in the evidence artifact, without raw environment values.
    print('Cross-run provenance delta:',json.dumps({'changedComponents':changed,
        'sdkCounts':{k:len(v) for k,v in result['sdkFiles'].items()},
        'pythonCounts':{k:len(v) for k,v in result['pythonFiles'].items()},
        'hostCounts':{k:len(v) for k,v in result['host'].items()},
        'platform':result['platform'],'image':result['image']}),flush=True)
    return changed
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
    (rec/'cross-cold-provenance.json').write_bytes((rec/'ci-content-object-provenance.json').read_bytes())
    write(rec/'cross-cold-objects.json',{'candidate':r,'strictParity':True,'closureSha':closureSha()})
elif op=='finish-cold':
    c=load(rec/'cross-cold-objects.json');assert c['candidate']['objectSha256']==objects()
    c.update({'linkSha':link(),'editorEvidenceSha':editor(24),'verified':True})
    write(rec/'cross-cold-manifest.json',c)
elif op=='warm':
    c=cold();r=report()
    assert c['verified'] and c['strictParity'] and c['closureSha']==closureSha()
    changed=provenance_diff(c,r)
    sameTool=r['toolKey']==c['candidate']['toolKey']
    assert sameTool==(not changed)
    if sameTool:
        assert r['missCount']==0 and r['hitCount']==len(c['candidate']['objectSha256'])
    else:
        # Legitimate invalidation is not unsafe reuse. Do not classify
        # this as an inconclusive success until fresh byte parity, link,
        # actual editor and the same-run changed-body guard all pass.
        assert r['hitCount']==0 and r['missCount']==len(c['candidate']['objectSha256'])
    assert r['objectSha256']==c['candidate']['objectSha256'], 'Warm object bytes differ from strict reference'
    (rec/'cross-warm-provenance.json').write_bytes((rec/'ci-content-object-provenance.json').read_bytes())
    write(rec/'cross-warm-objects.json',{'candidate':r,'strictParity':True,'closureSha':closureSha(),
        'crossRunHitVerified':sameTool,'changedProvenanceComponents':changed,
        'status':'exact-cross-run-hit-pending-editor' if sameTool else 'safe-miss-pending-editor-and-local-body-check'})
elif op=='finish-warm':
    c=cold();r=load(rec/'cross-warm-objects.json')
    assert r['candidate']['objectSha256']==objects()
    assert link()==c['linkSha'],'Cross-run relink differs'
    r.update({'linkSha':link(),'editorEvidenceSha':editor(24),'verified':True})
    write(rec/'cross-warm-manifest.json',r)
elif op=='changed':
    # Use this runner's verified warm baseline even when the cross-run
    # cache safely missed. Never force an object hit across provenance.
    warm=load(rec/'cross-warm-manifest.json');r=report()
    assert warm['verified'] and warm['strictParity']
    assert r['toolKey']==warm['candidate']['toolKey']
    assert r['misses']==[leaf] and r['hitCount']==len(r['objectSha256'])-1
    prior=warm['candidate']['objectSha256'];now=r['objectSha256']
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
    c=cold();warm=load(rec/'cross-warm-manifest.json');r=load(rec/'cross-changed-objects.json')
    assert warm['verified'] and warm['strictParity'] and r['strictChangedParity']
    assert r['candidate']['objectSha256']==objects()
    assert link()['lean.wasm']!=c['linkSha']['lean.wasm']
    hit=warm['crossRunHitVerified']
    r.update({'linkSha':link(),'editorEvidenceSha':editor(36),'verified':True,
        'crossRunHitVerified':hit,'freshObjectParity':True,'localBodyMissVerified':True,
        'changedProvenanceComponents':warm['changedProvenanceComponents'],
        'status':'verified-cross-run-hit' if hit else 'inconclusive-safe-miss-local-reuse-verified'})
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
