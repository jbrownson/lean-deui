#!/usr/bin/env python3
"""Compile pinned 32-bit Lean DAG with content-verified incremental cache."""
from pathlib import Path
import os,re,subprocess,argparse,time,concurrent.futures,hashlib,json
base=Path(__file__).resolve().parent;root=base/'project'
out=root/'out';logs=root/'logs';stamps=root/'build-stamps'
for d in (out,logs,stamps):d.mkdir(exist_ok=True)
parser=argparse.ArgumentParser();parser.add_argument('target',nargs='+')
parser.add_argument('-j',type=int,default=1);parser.add_argument('--emit-c',action='store_true')
args=parser.parse_args()
if args.j<1:parser.error('-j must be positive')
def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def key(data):
    return hashlib.sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest()
manifest=base/'toolchain32/ci-file-sha256.txt'
compiler=key({'artifact':'9b215f3dd820b83909ab5a27472cffb08be137a06848575bbba2bfd59b701ff2',
    'lean':digest(base/'toolchain32/bin/lean'),'wrapper':digest(base/'lean32'),
    'manifest':digest(manifest) if manifest.exists() else None,
    'build_script':digest(Path(__file__)),'emit_c':args.emit_c})
src={};deps={}
for f in root.rglob('*.lean'):
    if 'out' in f.parts:continue
    m='.'.join(f.relative_to(root).with_suffix('').parts);src[m]=f
    deps[m]=[d for l in f.read_text().splitlines() if (a:=re.match(r'^(?:(?:public|meta) )*import\s+(.+)',l)) for d in a.group(1).split()]
need=set()
def collect(m):
    if m not in src or m in need:return
    need.add(m)
    for d in deps[m]:collect(d)
for m in args.target:
    if m not in src:parser.error(f'unknown project module: {m}')
    collect(m)
done=set();failed=set();running={};fingerprints={}
def path(m):return out.joinpath(*m.split('.')).with_suffix('.olean')
def cpath(m):return base/'aot-spike/generated'/(m+'.c')
def stamp(m):return stamps/(m+'.json')
def external_inputs(m):
    # The current Embedded leaf modules use include_str; hashing Lean source
    # alone would miss changes to the actual bundled GID documents.
    result={}
    for name in re.findall(r'\binclude_str\s+"([^"\r\n]+)"',src[m].read_text()):
        p=(src[m].parent/name).resolve()
        if not p.is_relative_to(root.resolve()) or not p.is_file():
            raise RuntimeError(f'Invalid include_str input {name} in {m}')
        result[str(p.relative_to(root.resolve()))]=digest(p)
    return result
def required(m):return [path(m)]+([cpath(m)] if args.emit_c else [])
def outputs(m):
    o=path(m)
    sidecars=list(o.parent.glob(o.name+'.*'))
    sidecars += list(o.parent.glob(o.with_suffix('.ir').name+'*'))
    return sorted(set(required(m)+[s for s in sidecars if s.is_file()]))
def expected(m):
    return key({'compiler':compiler,'module':m,'source':digest(src[m]),'external_inputs':external_inputs(m),'deps':{d:fingerprints[d] for d in deps[m] if d in need}})
def output_hashes(m):return {str(p.relative_to(base)):digest(p) for p in outputs(m)}
def fingerprint(m,k):return key({'input':k,'outputs':output_hashes(m)})
def cached(m,k):
    try:
        old=json.loads(stamp(m).read_text())
        return all(p.exists() for p in required(m)) and old.get('key')==k and old.get('outputs')==output_hashes(m)
    except (OSError,ValueError):return False
def build(m,k):
    o=path(m);o.parent.mkdir(parents=True,exist_ok=True)
    log=logs/(m+'.log');env={**os.environ,'LEAN_PATH':str(out)}
    c=cpath(m);c.parent.mkdir(parents=True,exist_ok=True)
    stamp(m).unlink(missing_ok=True)
    for p in outputs(m):p.unlink(missing_ok=True)
    start=time.monotonic();command=[str(base/'lean32'),'-j','1','-o',str(o)]
    if args.emit_c:command+=['-c',str(c)]
    command+=[str(src[m].relative_to(root))]
    try:
        with log.open('w') as f:
            r=subprocess.run(command,cwd=root,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=1800)
        ok=r.returncode==0 and all(p.exists() for p in required(m))
        if re.search(r'warning:.*declaration uses .sorry.',log.read_text(),re.I):ok=False
    except (subprocess.TimeoutExpired,OSError):ok=False
    if ok:
        temp=stamp(m).with_suffix('.tmp')
        temp.write_text(json.dumps({'key':k,'outputs':output_hashes(m)},sort_keys=True));temp.replace(stamp(m))
    else:
        if log.exists():print(log.read_text()[-4000:],flush=True)
        for p in outputs(m):p.unlink(missing_ok=True)
    return ok,time.monotonic()-start,k
closure=root/'ci-closure.json'
closure.unlink(missing_ok=True)
with concurrent.futures.ThreadPoolExecutor(max_workers=args.j) as ex:
    while len(done|failed)<len(need):
        progress=False
        for m in sorted(need-done-failed-set(running)):
            if set(deps[m])&failed:
                failed.add(m);print('BLOCKED',m,flush=True);progress=True
            elif (set(deps[m])&need)<=done and len(running)<args.j:
                k=expected(m)
                if cached(m,k):
                    done.add(m);fingerprints[m]=fingerprint(m,k);print('CACHED',m,flush=True);progress=True
                    continue
                print('START',m,flush=True);running[m]=ex.submit(build,m,k);progress=True
        if progress and len(running)<args.j:continue
        if running:
            fs,_=concurrent.futures.wait(running.values(),return_when=concurrent.futures.FIRST_COMPLETED)
            for m in list(running):
                if running[m] not in fs:continue
                ok,sec,k=running.pop(m).result();(done if ok else failed).add(m)
                if ok:fingerprints[m]=fingerprint(m,k)
                print('OK' if ok else 'FAIL',m,f'{sec:.1f}s',flush=True)
        elif not progress:
            print('dependency deadlock',need-done-failed,flush=True);break
print(f'build summary {len(done)} succeeded, {len(failed)} failed, {len(need)} total',flush=True)
for m in failed:print('failed',m)
if args.emit_c and not failed and len(done)==len(need):
    closure.write_text(json.dumps({'targets':args.target,'modules':sorted(need),'fingerprints':fingerprints},indent=2))
raise SystemExit(bool(failed) or len(done)<len(need))
