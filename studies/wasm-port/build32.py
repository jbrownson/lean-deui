#!/usr/bin/env python3
from pathlib import Path
import os,re,subprocess,argparse,time,concurrent.futures
base=Path(__file__).resolve().parent;root=base/'project';out=root/'out';logs=root/'logs';out.mkdir(exist_ok=True);logs.mkdir(exist_ok=True)
parser=argparse.ArgumentParser();parser.add_argument('target',nargs='+');parser.add_argument('-j',type=int,default=1);parser.add_argument('--emit-c',action='store_true');args=parser.parse_args()
src={};deps={}
for f in root.rglob('*.lean'):
 if 'out' in f.parts:continue
 m='.'.join(f.relative_to(root).with_suffix('').parts);src[m]=f;deps[m]=[d for l in f.read_text().splitlines() if (a:=re.match(r'^(?:public |meta )?import\s+(.+)',l)) for d in a.group(1).split()]
need=set()
def collect(m):
 if m not in src or m in need:return
 need.add(m)
 for d in deps[m]:collect(d)
for m in args.target:collect(m)
done=set();failed=set();running={}
def path(m):return out.joinpath(*m.split('.')).with_suffix('.olean')
def build(m):
 o=path(m);o.parent.mkdir(parents=True,exist_ok=True);log=logs/(m+'.log');env=os.environ.copy();env['LEAN_PATH']=str(out);start=time.monotonic();c=base/'aot-spike/generated'/(m+'.c');c.parent.mkdir(parents=True,exist_ok=True)
 command=[str(base/'lean32'),'-j','1','-o',str(o)]
 if args.emit_c:command+=['-c',str(c)]
 command+=[str(src[m].relative_to(root))]
 try:
  with log.open('w') as f:r=subprocess.run(command,cwd=root,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=1200)
  ok=r.returncode==0 and o.exists()
 except subprocess.TimeoutExpired:ok=False
 if not ok:print(log.read_text()[-4000:],flush=True)
 return ok,time.monotonic()-start
with concurrent.futures.ThreadPoolExecutor(max_workers=args.j) as ex:
 while len(done|failed)<len(need):
  before=len(done|failed)
  for m in sorted(need-done-failed-set(running)):
   if set(deps[m])&failed:failed.add(m);print('BLOCKED',m,flush=True)
   elif (set(deps[m])&need)<=done and len(running)<args.j:
    o=path(m);c=base/'aot-spike/generated'/(m+'.c')
    if o.exists() and o.stat().st_mtime>=max([src[m].stat().st_mtime]+[path(d).stat().st_mtime for d in deps[m] if d in done]) and (not args.emit_c or c.exists() and c.stat().st_mtime>=src[m].stat().st_mtime):
     done.add(m);print('CACHED',m,flush=True);continue
    print('START',m,flush=True);running[m]=ex.submit(build,m)
  if running:
   fs,_=concurrent.futures.wait(running.values(),return_when=concurrent.futures.FIRST_COMPLETED)
   for m in list(running):
    if running[m] in fs:
     ok,secs=running.pop(m).result();(done if ok else failed).add(m);print('OK' if ok else 'FAIL',m,f'{secs:.1f}s',flush=True)
  elif len(done|failed)<len(need) and len(done|failed)==before:print('dependency deadlock',need-done-failed,flush=True);break
print(f'build summary {len(done)} succeeded, {len(failed)} failed, {len(need)} total',flush=True)
for m in failed:print('failed',m)
raise SystemExit(bool(failed) or len(done)<len(need))
