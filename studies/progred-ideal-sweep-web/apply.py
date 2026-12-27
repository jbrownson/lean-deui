#!/usr/bin/env python3
"""Opt-in raw actual editor study, only after verified native ideal promotion.
No root-native edits; explicitly pin disposable checkout HEAD. Do NOT apply
together with the analytic overlay until the separate raw gate is verified."""
import hashlib,json,pathlib,shutil,subprocess,sys
study=pathlib.Path(__file__).resolve().parent
mode=sys.argv[1];root=pathlib.Path(sys.argv[2]).resolve();repo=root.parent.parent
source_pin=sys.argv[3]
assert root==repo/"studies/wasm-port" and len(source_pin)==40
def git(*args):
    return subprocess.check_output(["git","-C",str(repo),*args])
assert git("rev-parse","HEAD").decode().strip()==source_pin
def replace(path,old,new):
    s=path.read_text()
    assert s.count(old)==1,(path,old)
    path.write_text(s.replace(old,new,1))
def blob_bytes(b):
    return hashlib.sha1(f"blob {len(b)}\0".encode()+b).hexdigest()
def blob(path):
    return blob_bytes(path.read_bytes())
def source(rev,path,sha):
    data=git("show",rev+":"+path)
    assert blob_bytes(data)==sha,(rev,path)
    return data
if mode=="lean":
    p=root/"project/Progred"
    assert (root/"project/wasm-profile").read_text().strip()=="current"
    assert (root/"project/wasm-text-backend").read_text().strip()=="browser"
    assert blob(p/"IdealField.lean")=="acfd31bd1d9680da7b0ce58ac2c72f8699f96c3b"
    assert blob(p/"IdealSweep.lean")=="c58ea125d0d14fab2e6cca4ba6cd17636657a192"
    for name in ("IdealBrowser.lean","IdealWebChecks.lean"):
        assert not (p/name).exists()
        shutil.copyfile(study/name,p/name)
    fixture=source(source_pin,"examples/fidget-cube-ideal.gid","cca11a80e02183f8cd15cf5439d2849c3630b4ed")
    assert len(fixture)==59797
    examples=root/"project/examples"
    (examples/"fidget-cube-ideal.gid").write_bytes(fixture)
    before=b"ideal_sweep_preview_resolution: {isa: u64, bytes: 0x6000000000000000}"
    after=b"ideal_sweep_preview_resolution: {isa: u64, bytes: 0xa000000000000000}"
    assert fixture.count(before)==1
    (examples/"fidget-cube-ideal-160.gid").write_bytes(fixture.replace(before,after,1))
    f=p/"Outside.lean"
    replace(f,"import Progred.IdealField\n","import Progred.IdealField\nimport Progred.IdealBrowser\n")
    replace(f,"IdealField.fulfillProgressive request p","IdealBrowser.fulfillProgressive request p")
    f=p/"WasmSession.lean"
    replace(f,"import Progred.Outside\n","import Progred.Outside\nimport Progred.IdealBrowser\nimport Progred.IdealWebChecks\n")
    replace(f,'private def frame (w : Boxed.Window) (busy : Bool) (packet : Json) : Json := Json.mkObj\n  [("packet", packet),',
              'private def frame (w : Boxed.Window) (busy : Bool) (packet : Json) (idealSweep : Json) : Json := Json.mkObj\n  [("idealSweep",idealSweep),("packet", packet),')
    replace(f,'  IO.println "WASM DEBUG parse begin"','  if let some old ← session.get then\n    old.async.generation.atomically (modify (·+1))\n  IO.println "WASM DEBUG parse begin"')
    replace(f,"emit (frame w (← a.busy) packet)","emit (frame w (← a.busy) packet (← IdealBrowser.take (← a.generation.atomically get)))")
    replace(f,"emit (frame w (← s.async.busy) patch)","emit (frame w (← s.async.busy) patch (← IdealBrowser.take (← s.async.generation.atomically get)))")
    replace(f,'  else if op == "checkProgressiveReference" then',
              '  else if op == "checkIdealReference" then\n    let payload := ((j.getObjVal? "payload").bind Json.getBool?).toOption.getD false\n    emit (← IdealWebChecks.reference s.runtime s.window.m.doc payload)\n  else if op == "checkProgressiveReference" then')
elif mode=="host":
    shutil.copyfile(study/"ideal-ingest.c",root/"aot-spike/ideal-ingest.c")
    f=root/"recovery/link-aot-app.sh"
    # Distinct first heredoc; later direct wasmBinary glue-contract guard unchanged.
    old="python3 - <<'PY'\nfrom pathlib import Path\nimport subprocess,os\n"
    replace(f,old,'''grep -n 'progred_ideal_take_payload' aot-spike/generated/Progred.IdealBrowser.c
grep -F 'progred_ideal_take_payload(lean_object*);' aot-spike/generated/Progred.IdealBrowser.c
grep -F 'progred_ideal_accept(lean_object*, lean_object*);' aot-spike/generated/Progred.IdealBrowser.c
"$cc" -I "$PWD/toolchain-wasm/include" -DLEAN_EMSCRIPTEN -pthread -fwasm-exceptions -O2 -c aot-spike/ideal-ingest.c -o aot-spike/ideal-ingest.o
'''+old)
    replace(f,"ex.update(['_progred_release_result'","ex.update(['_progred_ideal_copy','_progred_ideal_ingest','_progred_ideal_configure','_progred_ideal_take_payload','_progred_ideal_accept','_progred_release_result'")
    replace(f,"aot-spike/save-stub.o aot-spike/fixed-shell/shell.o","aot-spike/save-stub.o aot-spike/ideal-ingest.o aot-spike/fixed-shell/shell.o")
    f=root/"browser-spike/editor.mjs"
    replace(f,"const sourceReader=domainFixtures&&qp.get('sourceReader')==='1';",
              "const sourceReader=domainFixtures&&qp.get('sourceReader')==='1';\nconst idealStudy=forward&&aot&&qp.get('ideal')==='1';\nconst idealEvents=[];")
    replace(f,"const allowed=forward?['odd-squares','fidget-cube',",
              "const allowed=forward?['odd-squares','fidget-cube',...(idealStudy?['fidget-cube-ideal','fidget-cube-ideal-160']:[]),")
    replace(f,"const fixtureTitles={'odd-squares':'Odd squares',",
              "const fixtureTitles={'fidget-cube-ideal':'Ideal sweep 96','fidget-cube-ideal-160':'Ideal sweep 160','odd-squares':'Odd squares',")
    replace(f,"+(aot?'&aot=1':'')+'&text='+textBackend);",
              "+(aot?'&aot=1':'')+'&text='+textBackend+(idealStudy?'&ideal=1&idealDelay='+encodeURIComponent(qp.get('idealDelay')||'0'):''));")
    replace(f,"case 'error':error(m.data);break;",
              "case 'idealReady':\n  idealEvents.push(m.event);if(idealEvents.length>64)idealEvents.shift();\n  if(ready&&frame?.busy&&!m.event.stale)void send().catch(error);\n  break;\ncase 'error':error(m.data);break;")
    replace(f,"if(docName==='fidget-cube')await send(E.resize(1440,1800));",
              "if(docName==='fidget-cube-ideal'||docName==='fidget-cube-ideal-160')await send(E.resize(1440,2400));\n  else if(docName==='fidget-cube')await send(E.resize(1440,1800));")
    with f.open("a") as w:w.write("\n"+(study/"probe.mjs").read_text()+"\n")
    f=root/"browser-spike/run.py"
    replace(f,"cad=slug=='fidget-cube'","ideal=slug in ('fidget-cube-ideal','fidget-cube-ideal-160')\ncad=slug=='fidget-cube' or ideal")
    replace(f,"prefix='editor-stock-production' if stock_production else",
              "ideal_tag='corrupt' if parse_qs(urlsplit(target).query).get('expectIdealFallback')==['1'] else 'stale' if parse_qs(urlsplit(target).query).get('idealDelay')==['1'] else 'audit'\nprefix='editor-ideal-'+slug+'-'+ideal_tag if ideal else 'editor-stock-production' if stock_production else")
    replace(f,"viewport={'width':1440,'height':1900} if cad or domain else",
              "viewport={'width':1440,'height':2550} if ideal else {'width':1440,'height':1900} if cad or domain else")
elif mode=="assets":
    kernel=source("4d62c0a9edb17eb30c3af712b672e0b625ef86ef","studies/progred-field-wasm-kernel/kernel.cjs","4dc37c2b158eea1f1f0840e099f54d9c9baf1ce7")
    sweep=source("b2d57a231374e3ef46d95fdec2f590a9498fc3c4","studies/progred-swept-bvh/sweep-core.js","91dea7c2e3d455f77fdb8ea4a6a0dcb33c03e8ef")
    marker=b'module.exports={bits,f64,Fallback,parseFIELD1,emitWasm,emitJS,PAGES,D};'
    assert kernel.count(marker)==1 and kernel.rstrip().endswith(marker)
    worker=kernel.replace(marker,b'',1)+b'\n'+sweep+b'\n'+(study/"worker-tail.mjs").read_bytes()
    assert 0<len(worker)<=1000000
    dest=root/"browser-spike/ideal-assets";dest.mkdir(exist_ok=True)
    (dest/"ideal-worker.mjs").write_bytes(worker)
    entry={"path":"/browser-spike/ideal-assets/ideal-worker.mjs","bytes":len(worker),"sha256":hashlib.sha256(worker).hexdigest()}
    (dest/"manifest.json").write_text(json.dumps(entry,sort_keys=True,indent=2)+"\n")
    f=root/"browser-spike/worker.js"
    replace(f,"self.Module={","const IDEAL_ASSET="+json.dumps(entry,separators=(",",":"))+";\n"+(study/"owner.js").read_text()+"\nself.Module={")
    replace(f,"if(aot){const fn=m.op==='start'?Module._progred_start:Module._progred_step;check(fn(mk(m.arg)));}",
              """if(aot){
   if(m.op==='start'){
     if(typeof Module._progred_ideal_configure!=='function'||typeof Module._progred_ideal_copy!=='function'||typeof Module._progred_ideal_ingest!=='function')throw Error('SWEEP1 externs unavailable');
     check(Module._progred_ideal_configure(idealEnabled?1:0),'ideal configuration');
   }
   const fn=m.op==='start'?Module._progred_start:Module._progred_step;check(fn(mk(m.arg)));
  }""")
    replace(f,"  post('result',{id:m.id,success:true,ms:performance.now()-start,...capture});",
              "  for(const p of capture.packets){if(p.idealSweep){idealOwner.frame(p.idealSweep);p.idealSweep.request=null;}}\n  post('result',{id:m.id,success:true,ms:performance.now()-start,...capture});")
    print(json.dumps(entry,sort_keys=True))
else:raise ValueError(mode)
