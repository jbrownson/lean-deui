#!/usr/bin/env python3
import hashlib,json,pathlib,shutil,sys
study=pathlib.Path(__file__).resolve().parent
mode=sys.argv[1];root=pathlib.Path(sys.argv[2]).resolve()
def replace(path,old,new):
    s=path.read_text()
    if s.count(old)!=1:raise SystemExit(f"Unexpected source {path}: {old!r}")
    path.write_text(s.replace(old,new,1))
def blob(path):
    b=path.read_bytes()
    return hashlib.sha1(f"blob {len(b)}\0".encode()+b).hexdigest()
if mode=="lean":
    p=root/"project/Progred"
    assert (root/"project/wasm-profile").read_text().strip()=="current"
    assert (root/"project/wasm-text-backend").read_text().strip()=="browser"
    for name in ("BrowserField.lean","WasmFidgetChecks.lean"):shutil.copyfile(study/name,p/name)
    f=p/"NativeField.lean"
    replace(f,"import Progred.ProgressiveRaster\n","import Progred.ProgressiveRaster\nimport Progred.BrowserField\n")
    replace(f,"""def fulfillProgressiveWith (render : Renderer) (r : Prelude.AnalyticFieldRequest)
    (p : Progress) : IO (Option (List Graphic)) := do""","""def fulfillProgressiveWith (render : Renderer) (r : Prelude.AnalyticFieldRequest)
    (p : Progress) (backendLabel : List Graphic := []) : IO (Option (List Graphic)) := do""")
    replace(f,"    if ← p.isCurrent then return some gs else return none",
              "    if ← p.isCurrent then return some (gs ++ backendLabel) else return none")
    replace(f,"  fulfillProgressiveWith renderNative r p",
              """  fulfillProgressiveWith (BrowserField.render p.generation p.isCurrent r.size r.material) r p
    [.label (8*16) (345*16) "Fidget · browser Wasm" 12 0xd4e6f0]""")
    f=p/"WasmSession.lean"
    replace(f,"import Progred.Outside\n","import Progred.Outside\nimport Progred.BrowserField\nimport Progred.WasmFidgetChecks\n")
    replace(f,'private def frame (w : Boxed.Window) (busy : Bool) (packet : Json) : Json := Json.mkObj\n  [("packet", packet),',
              'private def frame (w : Boxed.Window) (busy : Bool) (packet : Json) (field : Json) : Json := Json.mkObj\n  [("field",field),("packet", packet),')
    replace(f,'  IO.println "WASM DEBUG parse begin"', '''  if let some old ← session.get then
    old.async.generation.atomically (modify (·+1))
  IO.println "WASM DEBUG parse begin"''')
    replace(f,"emit (frame w (← a.busy) packet)","emit (frame w (← a.busy) packet (← BrowserField.take (← a.generation.atomically get)))")
    replace(f,"emit (frame w (← s.async.busy) patch)","emit (frame w (← s.async.busy) patch (← BrowserField.take (← s.async.generation.atomically get)))")
    replace(f,'  else if op == "checkProgressiveReference" then',
              '  else if op == "checkFidgetRequest" then\n    emit (← WasmFidgetChecks.inspect s.runtime s.window.m.doc)\n  else if op == "checkProgressiveReference" then')
elif mode=="host":
    shutil.copyfile(study/"ingest.c",root/"aot-spike/fidget-ingest.c")
    f=root/"recovery/link-aot-app.sh"
    # C accepted IO world argument ABI confirmed by generated C on actual run.
    # Fail rather than linking an ambiguous ABI if exported name absent.
    replace(f,"python3 - <<'PY'\n",'''grep -n 'progred_fidget_accept' aot-spike/generated/Progred.BrowserField.c
grep -F 'progred_fidget_accept(lean_object*, lean_object*);' aot-spike/generated/Progred.BrowserField.c
grep -n 'progred_fidget_configure' aot-spike/generated/Progred.BrowserField.c
"$cc" -I "$PWD/toolchain-wasm/include" -DLEAN_EMSCRIPTEN -pthread -fwasm-exceptions -O2 -c aot-spike/fidget-ingest.c -o aot-spike/fidget-ingest.o
python3 - <<'PY'
''')
    replace(f,"ex.update(['_progred_release_result'", "ex.update(['_progred_fidget_ingest','_progred_fidget_configure','_progred_fidget_accept','_progred_release_result'")
    replace(f,"aot-spike/save-stub.o aot-spike/fixed-shell/shell.o",
              "aot-spike/save-stub.o aot-spike/fidget-ingest.o aot-spike/fixed-shell/shell.o")
    f=root/"browser-spike/editor.mjs"
    replace(f,"const sourceReader=domainFixtures&&qp.get('sourceReader')==='1';",
              """const sourceReader=domainFixtures&&qp.get('sourceReader')==='1';
const fidgetStudy=forward&&aot&&qp.get('fidget')==='1';
const fidgetEvents=[];""")
    replace(f,"const allowed=forward?['odd-squares','fidget-cube',",
              "const allowed=forward?['odd-squares','fidget-cube',...(fidgetStudy?['woven-orb']:[]),")
    replace(f,"const fixtureTitles={'odd-squares':'Odd squares',",
              "const fixtureTitles={'woven-orb':'Woven orb','odd-squares':'Odd squares',")
    replace(f,"+(aot?'&aot=1':'')+'&text='+textBackend);",
              "+(aot?'&aot=1':'')+'&text='+textBackend+(fidgetStudy?'&fidget=1&fidgetVerify='+encodeURIComponent(qp.get('fidgetVerify')||'0')+'&fidgetDelay='+encodeURIComponent(qp.get('fidgetDelay')||'0'):''));")
    replace(f,"case 'error':error(m.data);break;",
              """case 'fieldReady':
  fidgetEvents.push(m.event);if(fidgetEvents.length>64)fidgetEvents.shift();
  if(ready&&frame?.busy&&!m.event.stale)void send().catch(error);
  break;
case 'error':error(m.data);break;""")
    replace(f,"  draw(cv,held,textBackend);frame=r;",
              """  draw(cv,held,textBackend);frame=r;
  if(fidgetStudy&&images().some(i=>i.cols===512&&i.rows===512))timing.firstFidgetPaintMs??=performance.now()-started;""")
    with f.open("a") as w:w.write("\n"+(study/"probe.mjs").read_text()+"\n")
    f=root/"browser-spike/run.py"
    replace(f,"prefix='editor-progressive' if progressive else",
              """fidget=parse_qs(urlsplit(target).query).get('fidget')==['1']
fidget_tag='fallback' if parse_qs(urlsplit(target).query).get('expectFallback')==['1'] else 'stale' if parse_qs(urlsplit(target).query).get('fidgetDelay',['0'])[0]!='0' else 'audit' if parse_qs(urlsplit(target).query).get('fidgetVerify')==['1'] else 'perf'
prefix='editor-fidget-'+slug+'-'+fidget_tag if fidget else 'editor-progressive' if progressive else""")
    replace(f,"if text_backend=='browser' and not cad and not domain:assert r['browserText']['verified'],r",
              "if text_backend=='browser' and not cad and not domain and not fidget:assert r['browserText']['verified'],r")
elif mode=="rust":
    bridge=root/"native/fidget-bridge"
    assert blob(bridge/"Cargo.lock")=="382e164d2a6f318ad9c8112593c869d9a07dda08"
    assert blob(bridge/"Cargo.toml")=="da23979b2686a3752f347888fbc54ed8098fea86"
    shutil.copyfile(study/"browser_preview.rs",bridge/"src/browser_preview.rs")
    with (bridge/"Cargo.toml").open("a") as w:w.write('\n[target.\'cfg(target_arch = "wasm32")\'.dependencies]\nwasm-bindgen = "=0.2.131"\n')
    old='name = "geometry-spike"\nversion = "0.1.0"\ndependencies = [\n "fidget-core",\n "fidget-raster",\n "nalgebra",\n]'
    replace(bridge/"Cargo.lock",old,old[:-1]+' "wasm-bindgen",\n]')
    f=bridge/"src/lib.rs"
    replace(f,"        let img=match voxel::render(bound,&config,&EvalConfig::default()){Some(i)=>i,None=>return -2};",
              "        let eval=EvalConfig{threads:None,..EvalConfig::default()};\n        let img=match voxel::render(bound,&config,&eval){Some(i)=>i,None=>return -2};")
    with f.open("a") as w:w.write('\n#[cfg(target_arch="wasm32")]\nmod browser_preview;\n')
elif mode=="assets":
    pkg=pathlib.Path(sys.argv[3]).resolve()
    dest=root/"browser-spike/fidget-assets";dest.mkdir(exist_ok=True)
    for name in ("geometry_spike.js","geometry_spike_bg.wasm"):
        shutil.copyfile(pkg/name,dest/name)
    shutil.copyfile(study/"fidget-worker.mjs",dest/"fidget-worker.mjs")
    # No unverified snippet modules or network imports. wasm-bindgen output
    # expected standalone module and explicit raw Wasm init.
    assert not (pkg/"snippets").exists(), "Wasm glue has additional import assets"
    def entry(name):
        b=(dest/name).read_bytes()
        return {"path":"/browser-spike/fidget-assets/"+name,"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest()}
    m={"format":1,"backend":"Fidget0.5.1/serial-Wasm","source":"434ed95392d424e78f3434c80c2785277b564865",
       "worker":entry("fidget-worker.mjs"),"glue":entry("geometry_spike.js"),"wasm":entry("geometry_spike_bg.wasm")}
    assert m["worker"]["bytes"]<=1000000 and m["glue"]["bytes"]<=2000000 and m["wasm"]["bytes"]<=16000000
    (dest/"manifest.json").write_text(json.dumps(m,sort_keys=True,indent=2)+"\n")
    f=root/"browser-spike/worker.js"
    replace(f,"self.Module={","const FIELD_ASSETS="+json.dumps(m,separators=(",",":"))+";\n"+(study/"owner.js").read_text()+"\nself.Module={")
    replace(f,"if(aot){const fn=m.op==='start'?Module._progred_start:Module._progred_step;check(fn(mk(m.arg)));}",
              """if(aot){
   if(m.op==='start'){
     if(typeof Module._progred_fidget_configure!=='function'||typeof Module._progred_fidget_ingest!=='function')throw Error('Study browser Fidget externs unavailable');
     check(Module._progred_fidget_configure(fidgetEnabled?1:0),'analytic configuration');
   }
   const fn=m.op==='start'?Module._progred_start:Module._progred_step;check(fn(mk(m.arg)));
  }""")
    replace(f,"  post('result',{id:m.id,success:true,ms:performance.now()-start,...capture});",
              """  for(const p of capture.packets){if(p.field){fieldOwner.frame(p.field);p.field.request=null;}}
  post('result',{id:m.id,success:true,ms:performance.now()-start,...capture});""")
    print(json.dumps(m,sort_keys=True))
else:raise SystemExit("unknown mode")
