#!/usr/bin/env python3
from pathlib import Path
import os,time,subprocess,sys,json
p=Path(__file__).resolve().parent;root=p.parent
src=p/'generated';out=p/'obj';logs=p/'object-logs'
out.mkdir(exist_ok=True);logs.mkdir(exist_ok=True)
env=os.environ.copy();env['EM_CONFIG']=str(root/'emsdk/local-config.py');env['EMCC_CORES']='1'
cc=root/'emsdk/upstream/emscripten/emcc'
watch='--watch' in sys.argv
strict='--strict' in sys.argv
def compile_one(module):
    f=src/(module+'.c');o=out/(module+'.o')
    olean=root/'project/out'/Path(*module.split('.')).with_suffix('.olean')
    if not f.is_file() or not olean.is_file():
        raise SystemExit('Missing C/olean pair: '+module)
    if not strict and o.exists() and o.stat().st_mtime>=f.stat().st_mtime:return False
    o.unlink(missing_ok=True);start=time.monotonic()
    with (logs/(module+'.log')).open('w') as l:
        r=subprocess.run([str(cc),'-I',str(root/'toolchain-wasm/include'),'-DLEAN_EMSCRIPTEN','-pthread','-fwasm-exceptions','-fPIC','-O2','-c',str(f),'-o',str(o)],env=env,stdout=l,stderr=subprocess.STDOUT,timeout=600)
    print('OK' if r.returncode==0 else 'FAIL',module,round(time.monotonic()-start,1),flush=True)
    if r.returncode:sys.exit(r.returncode)
    return True
if strict:
    closure=json.loads((root/'project/ci-closure.json').read_text())
    selected=set(closure['modules'])
    if 'Progred.WasmExecutable' not in selected:raise SystemExit('Missing editor entrypoint in closure')
    for stale in out.glob('*.o'):
        if stale.stem not in selected:stale.unlink()
    for module in sorted(selected):compile_one(module)
    if {o.stem for o in out.glob('*.o')} != selected:raise SystemExit('Object set differs from verified closure')
    print('Verified exact object closure:',len(selected),flush=True)
    sys.exit(0)
while True:
    count=0;done=set()
    for log in sorted(root.glob('build-recovered*.log'),key=lambda f:f.stat().st_mtime,reverse=True)[:1]:
        for line in log.read_text().splitlines():
            if line.startswith(('OK ','CACHED ')):done.add(line.split()[1])
    for f in sorted(src.glob('*.c')):
        module=f.stem
        if watch and module not in done:continue
        if not (root/'project/out'/Path(*module.split('.')).with_suffix('.olean')).exists():continue
        count+=int(compile_one(module))
    if not watch or (out/'Progred.WasmExecutable.o').exists():break
    if count==0:time.sleep(3)
