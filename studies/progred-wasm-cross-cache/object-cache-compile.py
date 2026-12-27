#!/usr/bin/env python3
"""Candidate exact cross-run AOT object cache (requires trusted CI restore/save).
Never replaces Lean's proof/C build. Validate in separate cross-job study first.
"""
from pathlib import Path
from hashlib import sha256, file_digest
import ast, json, os, re, shlex, shutil, subprocess, sys, tempfile, time, platform

root=Path(__file__).resolve().parent.parent
os.chdir(root)
project=root/'project'; app=root/'aot-spike'; src=app/'generated'; out=app/'obj'
if not __debug__:raise RuntimeError('Object-cache guards require Python assertions enabled')
work=app/'content-object-work'
cache=app/'content-object-cache'
out.mkdir(exist_ok=True)
assert not cache.is_symlink() and not work.is_symlink()
cache.mkdir(exist_ok=True)
if work.exists():shutil.rmtree(work)
work.mkdir()
depdir=work/'deps';depdir.mkdir()
for name in ['home','tmp','empty-pycache']:(work/name).mkdir()
sdk=root/'emsdk/upstream';lean_inc=root/'toolchain-wasm/include';cc=sdk/'emscripten/emcc'
config=root/'emsdk/local-config.py'
# Read only the known literal assignment; do not execute external config.
assignments={}
for statement in ast.parse(config.read_text()).body:
    assert isinstance(statement,ast.Assign) and len(statement.targets)==1 and isinstance(statement.targets[0],ast.Name)
    assignments[statement.targets[0].id]=ast.literal_eval(statement.value)
assert assignments['LLVM_ROOT']==str(sdk/'bin')
assert assignments['EMSCRIPTEN_ROOT']==str(sdk/'emscripten')
assert assignments['BINARYEN_ROOT']==str(sdk)
assert assignments['CACHE']==str(sdk/'emscripten/cache')
assert isinstance(assignments['NODE_JS'],list) and len(assignments['NODE_JS'])==1
node_path=Path(assignments['NODE_JS'][0]).resolve()
python_path=Path('/usr/bin/python3').resolve()
assert node_path.is_file() and python_path.is_file()
# No inherited CFLAGS, EMCC overrides, Python path, preload, compiler wrapper,
# CI run IDs or user config. Host image/path changes are cache misses.
env={'PATH':'/usr/bin:/bin:'+str(node_path.parent),'HOME':str(work/'home'),
     'TMPDIR':str(work/'tmp'),'LANG':'C','LC_ALL':'C','TZ':'UTC',
     'SOURCE_DATE_EPOCH':'0','EM_CONFIG':str(config),'EMCC_CORES':'1',
     'PYTHONNOUSERSITE':'1','PYTHONDONTWRITEBYTECODE':'1',
     'PYTHONPYCACHEPREFIX':str(work/'empty-pycache')}
image={k:os.environ.get(k) for k in ['ImageOS','ImageVersion','RUNNER_OS','RUNNER_ARCH']}
assert all(image.values()) and image['RUNNER_OS']=='Linux',('Unpinned runner image',image)
# Explicitly reject nondeterministic date/time macros (bookkeeping flags do
# not alter code). Verify output identity against original strict compiler.
flags=['-I',str(lean_inc),'-DLEAN_EMSCRIPTEN','-pthread','-fwasm-exceptions','-fPIC','-O2','-Werror=date-time']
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
    # Practical cross-run provenance; cache namespace also requires the
    # same GitHub image version. Hash host executables, ELF dependencies,
    # and system Python module search trees. No hostname/run-specific env.
    host={}
    executables=[python_path,node_path,sdk/'bin/clang',sdk/'bin/wasm-ld',sdk/'bin/llvm-ar',sdk/'bin/llvm-nm']
    for exe in sorted(set(p.resolve() for p in executables)):
        assert exe.is_file(),exe
        result=subprocess.run(['/usr/bin/ldd',str(exe)],env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        assert result.returncode==0 or 'not a dynamic executable' in result.stdout,(exe,result.stdout)
        assert 'not found' not in result.stdout,(exe,result.stdout)
        deps={}
        for line in result.stdout.splitlines():
            hit=re.search(r'=>\s+(/[^\s]+)\s+\(',line) or re.match(r'\s*(/[^\s]+)\s+\(',line)
            if hit:
                p=Path(hit.group(1)).resolve();deps[str(p)]=digest(p)
        host[str(exe)]={'sha':digest(exe),'linkedLibraries':deps}
    py_paths=json.loads(subprocess.check_output([str(python_path),'-c','import sys,json; print(json.dumps(sys.path))'],env=env,text=True))
    py_entries={}
    for name in sorted(set(py_paths)):
        if not name:continue
        p=Path(name).resolve()
        if p.is_file():py_entries[str(p)]=digest(p)
        if not p.is_dir():continue
        for directory,dirs,files in os.walk(p,followlinks=False):
            d=Path(directory);dirs[:]=sorted(x for x in dirs if x!='__pycache__')
            for filename in sorted(files):
                f=d/filename
                if filename.endswith('.pyc') or not f.is_file():continue
                py_entries[str(f)]=digest(f)
    uname=platform.uname()
    # Preserve exactly the existing key inputs. Expose diagnostic component
    # hashes and per-file identities separately; never use them to weaken it.
    full={'inventory':entries,'config':digest(config),
        'script':digest(Path(__file__)),'root':str(root),'host':host,'pythonTrees':py_entries,
        'image':image,'platform':[uname.system,uname.release,uname.version,uname.machine],
        'osRelease':digest(Path('/etc/os-release')),'env':env,'flags':flags}
    toolkey=key(full)
    details={'toolKey':toolkey,'componentHashes':{k:key(v) for k,v in full.items()},
        'sdkFiles':entries,'host':host,'pythonFiles':py_entries,'image':image,
        'platform':full['platform'],'configSha':full['config'],'scriptSha':full['script'],
        'osReleaseSha':full['osRelease'],'envValueHashes':{k:key(v) for k,v in env.items()}}
    # Environment values are never persisted. This explicit compile env is
    # already sanitized; diagnostics contain only per-variable hashes.
    return entries,toolkey,details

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
        assert 0<meta.stat().st_size<=2*1024*1024 and 0<obj.stat().st_size<=256*1024*1024
        record=json.loads(meta.read_text())
        assert record['key']==k and digest(obj)==record['objectSha']
        assert str(f.resolve()) in record['deps']
        for path,h in record['deps'].items():
            assert path==str(f.resolve()) or path in covered
            assert digest(Path(path))==h
        return obj
    except (AssertionError,OSError,ValueError,KeyError,TypeError,AttributeError):return None

def phase():
    start=time.monotonic()
    entries,toolkey,details=inventory()
    covered={value[1] for value in entries.values() if value[0]!='directory-symlink'}
    manifest=root/'recovery/ci-content-object-provenance.json'
    manifest.write_text(json.dumps(details,sort_keys=True,separators=(',',':')))
    provenance=time.monotonic()-start
    misses=[];hits=[];keys={}
    for m in modules:
        f,olean=pair(m);assert actual_pair_hashes(m)==pairs[m],('Stale proof/C pair',m)
        obj=out/(m+'.o'); dep=depdir/(m+'.d')
        args=[str(cc),*flags,'-MD','-MF',str(dep),'-c',str(f),'-o',str(obj)]
        k=key({'schema':2,'module':m,'toolchain':toolkey,'args':args,'source':digest(f)})
        keys[m]=k;entry=cache/k
        hit=read_hit(entry,k,covered,f)
        if hit:
            shutil.copyfile(hit,obj) # do not hardlink cache and mutable output
            hits.append(m);continue
        misses.append(m)
        if entry.exists() or entry.is_symlink():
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
    check_start=time.monotonic();_,after,afterDetails=inventory()
    if after!=toolkey:
        (root/'recovery/ci-content-object-provenance-after.json').write_text(
            json.dumps(afterDetails,sort_keys=True,separators=(',',':')))
        raise RuntimeError('Compile inputs mutated')
    recheck=time.monotonic()-check_start
    r={'seconds':elapsed,'provenanceSeconds':provenance,'recheckSeconds':recheck,
       'hitCount':len(hits),'missCount':len(misses),'misses':misses,'toolKey':toolkey,
       'componentHashes':details['componentHashes'],'provenanceManifestSha':digest(manifest)}
    return r,keys,snapshot_objects()

clean_objects()
report,keys,objects=phase()
# Bound archive to currently verified closure, never let per-run history
# accumulate on a public branch. No cache entry is linked directly.
keep=set(keys.values())
for p in cache.iterdir():
    if p.name not in keep:
        if p.is_symlink() or not p.is_dir():p.unlink()
        else:shutil.rmtree(p)
size=sum(p.stat().st_size for p in cache.rglob('*') if p.is_file())
report.update({'verified':True,'image':image,'objectSha256':objects,'cacheBytes':size,
               'cacheEligible':size<=512*1024*1024})
(root/'recovery/ci-content-object-cache.json').write_text(json.dumps(report,indent=2))
print(json.dumps(report,indent=2),flush=True)
