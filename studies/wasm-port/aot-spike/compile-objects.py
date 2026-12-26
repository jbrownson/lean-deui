#!/usr/bin/env python3
from pathlib import Path
import os,time,subprocess,sys
p=Path(__file__).resolve().parent;root=p.parent
src=p/'generated';out=p/'obj';logs=p/'object-logs'
out.mkdir(exist_ok=True);logs.mkdir(exist_ok=True)
env=os.environ.copy();env['EM_CONFIG']=str(root/'emsdk/local-config.py');env['EMCC_CORES']='1'
cc=root/'emsdk/upstream/emscripten/emcc'
watch='--watch' in sys.argv
while True:
 count=0
 # Only consume producer-confirmed complete C/olean pair, not a file being written.
 done=set()
 for log in sorted(root.glob('build-recovered*.log'),key=lambda p:p.stat().st_mtime,reverse=True)[:1]:
  for line in log.read_text().splitlines():
   if line.startswith(('OK ','CACHED ')):done.add(line.split()[1])
 for f in sorted(src.glob('*.c')):
  module=f.stem;o=out/(module+'.o')
  if watch and module not in done:continue
  olean=root/'project/out'/Path(*module.split('.')).with_suffix('.olean')
  if not olean.exists():continue # producer still running
  if o.exists() and o.stat().st_mtime>=f.stat().st_mtime:continue
  start=time.monotonic()
  with (logs/(module+'.log')).open('w') as l:
   r=subprocess.run([str(cc),'-I',str(root/'toolchain-wasm/include'),'-DLEAN_EMSCRIPTEN','-pthread','-fwasm-exceptions','-fPIC','-O2','-c',str(f),'-o',str(o)],env=env,stdout=l,stderr=subprocess.STDOUT,timeout=300)
  print('OK' if r.returncode==0 else 'FAIL',module,round(time.monotonic()-start,1),flush=True)
  if r.returncode:sys.exit(r.returncode)
  count+=1
 if not watch or (out/'Progred.WasmExecutable.o').exists():
  break
 if count==0:time.sleep(3)
