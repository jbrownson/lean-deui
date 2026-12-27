#!/usr/bin/env python3
"""Same-run exact AOT object cache study; not an action cache or proof cache."""
from pathlib import Path
from hashlib import sha256, file_digest
import json, os, re, shlex, shutil, subprocess, sys, tempfile, time, platform

root=Path(__file__).resolve().parent.parent
os.chdir(root)
project=root/'project'; app=root/'aot-spike'; src=app/'generated'; out=app/'obj'
study=root/'recovery/object-cache-study'; variant=root/'recovery/object-cache-variant'
study.mkdir(exist_ok=False)
cache=study/'cache';cache.mkdir()
depdir=study/'deps';depdir.mkdir()
sdk=root/'emsdk/upstream'; lean_inc=root/'toolchain-wasm/include'
cc=sdk/'emscripten/emcc'
env={**os.environ,'EM_CONFIG':str(root/'emsdk/local-config.py'),'EMCC_CORES':'1',
     'PYTHONDONTWRITEBYTECODE':'1','PYTHONPYCACHEPREFIX':str(study/'empty-pycache')}
flags=['-I',str(lean_inc),'-DLEAN_EMSCRIPTEN','-pthread','-fwasm-exceptions','-fPIC','-O2']
leaf='Progred.WasmExecutable'
closure=json.loads((project/'ci-closure.json').read_text())
modules=sorted(closure['modules'])
assert len(modules)==len(set(modules)) and leaf in modules
assert all(m and all(p.isidentifier() for p in m.split('.')) for m in modules)

def digest(p):
    with p.open('rb') as f:return file_digest(f,'sha256').hexdigest()
def key(v):return sha256(json.dumps(v,sort_keys=True,separators=(',',':')).encode()).hexdigest()
def pair(m):
    return src/(m+'.c'),project/'out'/Path(*m.split('.')).with_suffix('.olean')
def snapshot_objects():
    assert {p.stem for p in out.glob('*.o')}==set(modules)
    return {m:digest(out/(m+'.o')) for m in modules}
def clean_objects():
    for f in out.glob('*.o'):f.unlink()
    assert not list(out.glob('*.o'))
def actual_pair_hashes(m):return [digest(x) for x in pair(m)]

# Independent proof/C pairing verification against build32's own stamps and
# closure fingerprints. Object cache hits never manufacture or replace proofs.
pairs={}
for m in modules:
    stamp=json.loads((project/'build-stamps'/(m+'.json')).read_text())
    assert closure['fingerprints'][m]==key({'input':stamp['key'],'outputs':stamp['outputs']}),m
    for rel,h in stamp['outputs'].items():
        p=(root/rel).resolve()
        assert p.is_relative_to(root) and digest(p)==h,(m,rel)
    assert all(str(f.relative_to(root)) in stamp['outputs'] for f in pair(m)),m
    pairs[m]=actual_pair_hashes(m)
baseline=snapshot_objects()
original_app={name:digest(app/'app'/name) for name in ['lean.js','lean.wasm','exports.txt']}

# Conservative SDK input inventory, measured each phase. Include the full
# immutable SDK plus complete sysroot headers (including unused/new headers)
# and Lean headers. Mutable emcc cache archives/locks are not compile inputs.
# -MD audits actual consumed headers: any include not covered fails closed.
def inventory():
    entries={}
    cache_dir=sdk/'emscripten/cache'
    for base in [sdk,lean_inc,cache_dir/'sysroot/include']:
        assert base.is_dir(),base
        for directory,dirs,files in os.walk(base,followlinks=False):
            d=Path(directory)
            dirs.sort();files.sort()
            if base==sdk and d==cache_dir.parent:
                dirs[:]=[x for x in dirs if x!='cache']
            dirs[:]=[x for x in dirs if x!='__pycache__']
            for name in dirs:
                p=d/name
                if p.is_symlink():
                    target=p.resolve()
                    assert target.is_relative_to(sdk) or target.is_relative_to(lean_inc),('External directory symlink',str(p))
                    entries[str(p)]=['directory-symlink',str(target)]
            for name in files:
                if name.endswith('.pyc'):continue
                p=d/name
                if not p.is_file():raise RuntimeError('Nonregular tool input: '+str(p))
                target=p.resolve()
                if p.is_symlink() and not (target.is_relative_to(sdk) or target.is_relative_to(lean_inc)):
                    raise RuntimeError('External SDK symlink: '+str(p))
                entries[str(p)]=[digest(p),str(target)]
    # Host environment is fixed during this same-job pilot. No raw environment
    # values are persisted; these full digests intentionally prevent portable hits.
    host={}
    for cmd in ['python3','node']:
        path=Path(shutil.which(cmd,path=env['PATH'])).resolve()
        host[cmd]=[str(path),digest(path)]
    return entries,key({'inventory':entries,'config':digest(Path(env['EM_CONFIG'])),
        'script':digest(Path(__file__)),'root':str(root),'host':host,
        'platform':platform.uname()._asdict(),'envHash':key(env),'flags':flags})

def deps_for(depfile,f,covered):
    # CI paths contain no whitespace, make metacharacters, or colon. Refuse
    # unsupported spelling rather than silently weaken depfile parsing.
    s=depfile.read_text().replace('\\\n',' ')
    target,sep,raw=s.partition(':')
    assert sep and target.strip() and '$' not in raw and '#' not in raw
    result={}
    for word in shlex.split(raw):
        p=Path(word).resolve()
        assert p==f.resolve() or str(p) in covered,('Untracked C include',str(p))
        result[str(p)]=digest(p)
    assert str(f.resolve()) in result,('Missing source dep',str(f))
    return result

def read_hit(entry,k,covered,f):
    try:
        assert entry.is_dir() and not entry.is_symlink()
        meta=entry/'meta.json';obj=entry/'object.o'
        assert meta.is_file() and obj.is_file() and not meta.is_symlink() and not obj.is_symlink()
        record=json.loads(meta.read_text())
        assert record['key']==k and digest(obj)==record['objectSha']
        assert str(f.resolve()) in record['deps']
        for path,h in record['deps'].items():
            assert path==str(f.resolve()) or path in covered
            assert digest(Path(path))==h
        return obj
    except (AssertionError,OSError,ValueError,KeyError,TypeError):return None

metrics={}
def phase(name,expected_misses):
    start=time.monotonic()
    entries,toolkey=inventory()
    covered={value[1] for value in entries.values() if value[0]!='directory-symlink'}
    provenance=time.monotonic()-start
    misses=[];hits=[];keys={}
    for m in modules:
        f,olean=pair(m);assert actual_pair_hashes(m)==pairs[m],('Stale proof/C pair',m)
        obj=out/(m+'.o'); dep=depdir/(m+'.d')
        args=[str(cc),*flags,'-MD','-MF',str(dep),'-c',str(f),'-o',str(obj)]
        k=key({'schema':1,'module':m,'toolchain':toolkey,'args':args,'source':digest(f)})
        keys[m]=k;entry=cache/k
        hit=read_hit(entry,k,covered,f)
        if hit:
            shutil.copyfile(hit,obj) # do not hardlink cache and mutable output
            hits.append(m);continue
        misses.append(m)
        if entry.exists():
            assert not entry.is_symlink() and entry.is_dir()
            shutil.rmtree(entry)
        obj.unlink(missing_ok=True);dep.unlink(missing_ok=True)
        subprocess.run(args,env=env,check=True,timeout=600)
        assert obj.is_file() and obj.stat().st_size>0
        deps=deps_for(dep,f,covered)
        with tempfile.TemporaryDirectory(dir=cache) as temp:
            d=Path(temp)/'ready';d.mkdir()
            shutil.copyfile(obj,d/'object.o')
            (d/'meta.json').write_text(json.dumps({'key':k,'objectSha':digest(obj),'deps':deps},sort_keys=True))
            d.rename(entry) # publish only complete successful entry
    elapsed=time.monotonic()-start
    # Detect any unexpected compile-time change to the measured SDK/header
    # universe. This guard's own duration is reported separately, not hidden.
    check_start=time.monotonic();_,after=inventory();assert after==toolkey,'Compile inputs mutated'
    recheck=time.monotonic()-check_start
    assert misses==expected_misses,(name,misses,expected_misses)
    r={'seconds':elapsed,'provenanceSeconds':provenance,'recheckSeconds':recheck,
       'hitCount':len(hits),'missCount':len(misses),'misses':misses}
    metrics[name]=r
    print(name,json.dumps(r),flush=True)
    return keys,snapshot_objects()

def run(*args,extra_env=None):
    subprocess.run(list(args),env={**os.environ,**(extra_env or {})},check=True)
def relink(name):
    start=time.monotonic()
    log=study/(name+'.log')
    with log.open('w') as f:
        subprocess.run(['bash','recovery/link-aot-app.sh'],stdout=f,stderr=subprocess.STDOUT,check=True)
    metrics[name]={'seconds':time.monotonic()-start}
    print(log.read_text()[-8000:],flush=True)
    run(sys.executable,'recovery/check-link-symbols.py',str(log))
    return {n:digest(app/'app'/n) for n in original_app}

# Existing strict build is our independent byte reference. Recreate output
# from no cache, then from retained cache after deleting every object.
clean_objects();keys,h=phase('cold',modules);assert h==baseline
clean_objects();_,h=phase('warm',[]);assert h==baseline
assert relink('warmRelink')==original_app,'Nonidentical warm link'

# Cache corruption must recompile exactly the corrupt entry, never accept it.
bad=sorted(modules)[0]
p=cache/keys[bad]/'object.o'
b=bytearray(p.read_bytes());b[len(b)//2]^=1;p.write_bytes(b)
clean_objects();_,h=phase('corruptEntry',[bad]);assert h==baseline

# Use the two real independently checked C/proof variants. The second
# changes ONLY the function body (17 -> 29), keeping its ABI and theorem
# statement exactly the same. The actual editor entrypoint is a leaf.
subprocess.run(['sha256sum','-c','sha256.txt','--quiet'],cwd=variant,check=True)
f,olean=pair(leaf)
assert digest(variant/'original.lean')==digest(project/'Progred/WasmExecutable.lean')
for m in modules:
    if m==leaf:continue
    p=project/Path(*m.split('.')).with_suffix('.lean')
    imports=[d for line in p.read_text().splitlines() if (match:=re.match(r'^(?:(?:public|meta) )*import\s+(.+)',line)) for d in match.group(1).split()]
    assert leaf not in imports,('Nonleaf edit',m)
assert (variant/'17/edited.lean').read_text().replace(' := n + 17',' := n + 29',1)==(variant/'29/edited.lean').read_text()
# This script runs only in the dedicated disposable workflow, after the
# ordinary strict build/browser test. No runtime is published as app/release,
# nor are Lean proof stamps updated.
def install_variant(value):
    d=variant/str(value)
    assert 'does not depend on any axioms' in (d/'proof.log').read_text()
    shutil.copyfile(d/'edited.lean',project/'Progred/WasmExecutable.lean')
    shutil.copyfile(d/'generated'/(leaf+'.c'),f)
    olean.unlink()
    for old in list(olean.parent.glob(olean.name+'.*'))+list(olean.parent.glob(olean.with_suffix('.ir').name+'*')):
        old.unlink()
    for new in (d/'out/Progred').iterdir():
        assert new.name.startswith(('WasmExecutable.olean','WasmExecutable.ir'))
        shutil.copyfile(new,olean.parent/new.name)
    fresh=actual_pair_hashes(leaf)
    assert all(x!=y for x,y in zip(fresh,pairs[leaf]))
    pairs[leaf]=fresh
install_variant(17)
clean_objects();_,seed=phase('seedProbe',[leaf])
assert seed[leaf]!=baseline[leaf]
assert all(seed[m]==baseline[m] for m in modules if m!=leaf)
install_variant(29)
clean_objects();_,h=phase('oneLeafBodyChanged',[leaf])
assert h[leaf]!=seed[leaf]
assert all(h[m]==baseline[m] for m in modules if m!=leaf)
# Independent fresh compile of the changed leaf with original strict flags.
# -MD is bookkeeping only and its presence must not alter object bytes.
obj=out/(leaf+'.o')
subprocess.run([str(cc),*flags,'-c',str(f),'-o',str(obj)],env=env,check=True,timeout=600)
assert digest(obj)==h[leaf],'Changed object differs from independent compile'
changed_app=relink('changedRelink')
assert changed_app['lean.wasm']!=original_app['lean.wasm']
run(sys.executable,'browser-spike/prepare-manifests.py','--require-aot')
run(sys.executable,'browser-spike/pack.py','aot')
worker=root/'browser-spike/worker.js';s=worker.read_text()
anchor="ready=true;post('ready',{textBackend});"
assert s.count(anchor)==1
worker.write_text(s.replace(anchor,"if(Module._progred_object_cache_probe(7)!==36)throw Error('Stale edited AOT object');"+anchor,1))
run(sys.executable,'-u','browser-spike/run.py',extra_env={'WASM_PAGE':'editor.html?aot=1&text=browser&forward=1'})
assert json.loads((root/'browser-spike/editor-evidence.json').read_text())['verified']
shutil.copyfile(root/'browser-spike/editor-evidence.json',study/'editor-evidence.json')
metrics['verified']=True
metrics['objectBytes']=sum((out/(m+'.o')).stat().st_size for m in modules)
metrics['cacheBytes']=sum(p.stat().st_size for p in cache.rglob('*') if p.is_file())
(study/'result.json').write_text(json.dumps(metrics,indent=2))
print(json.dumps(metrics,indent=2))
