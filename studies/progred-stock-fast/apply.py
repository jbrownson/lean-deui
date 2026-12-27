#!/usr/bin/env python3
import hashlib, pathlib, shutil, sys
mode,directory=sys.argv[1:]
root=pathlib.Path(directory).resolve()
here=pathlib.Path(__file__).resolve().parent
prior=here.parent/"progred-stock-profile/StockBench.lean"
b=prior.read_bytes()
assert hashlib.sha1(f"blob {len(b)}\0".encode()+b).hexdigest()=="02e0837ff92b20d0a9b6166403fd78f6a305c3fe"
def replace(path,old,new):
    s=path.read_text()
    assert s.count(old)==1,(str(path),old)
    path.write_text(s.replace(old,new,1))
if mode=="native":
    assert (root/"lakefile.lean").exists()
    for name in ("StockBench.lean","StockFast.lean"):
        assert not (root/"Progred"/name).exists()
    shutil.copyfile(prior,root/"Progred/StockBench.lean")
    shutil.copyfile(here/"StockFast.lean",root/"Progred/StockFast.lean")
    shutil.copyfile(here/"StockFastMain.lean",root/"Spike/StockFastMain.lean")
    with (root/"lakefile.lean").open("a") as f:
        f.write("\nlean_exe stock_fast where\n  root := `Spike.StockFastMain\n  supportInterpreter := true\n")
elif mode=="wasm":
    assert (root/"project/wasm-profile").read_text().strip()=="current"
    assert (root/"project/wasm-text-backend").read_text().strip()=="browser"
    p=root/"project/Progred"
    assert not (p/"StockFast.lean").exists()
    shutil.copyfile(prior,p/"StockBench.lean")
    shutil.copyfile(here/"StockFast.lean",p/"StockFast.lean")
    f=p/"WasmSession.lean"
    replace(f,"import Progred.WasmForwardChecks\n","import Progred.WasmForwardChecks\nimport Progred.StockFast\n")
    replace(f,'  else if op == "checkProgressiveReference" then',
              '  else if op == "benchStockFast" then\n    emit (← StockFast.run s.runtime s.window.m.doc)\n  else if op == "checkProgressiveReference" then')
    # Test-only expensive diagnostic call, not an interactive production timing.
    f=root/"browser-spike/editor.mjs"
    with f.open("a") as w:
        w.write("""\nif(qp.get('stockFast')==='1'&&docName==='fidget-cube'){
  window.editor.probe=async()=>{
    const r=await send([],'benchStockFast');
    r.textBackend=textBackend;return r;
  };
}\n""")
    f=root/"browser-spike/run.py"
    replace(f,"prefix='editor-progressive' if progressive else",
              "stock_fast=parse_qs(urlsplit(target).query).get('stockFast')==['1']\nprefix='stock-fast' if stock_fast else 'editor-progressive' if progressive else")
else:raise ValueError(mode)
