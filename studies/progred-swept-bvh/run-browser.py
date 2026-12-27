#!/usr/bin/env python3
"""Actual Chromium Worker + exact Node comparison. No editor integration."""
from http.server import SimpleHTTPRequestHandler,ThreadingHTTPServer
from pathlib import Path
from threading import Thread
from playwright.sync_api import sync_playwright
import hashlib,json,os,shutil,struct,sys,zlib

root=Path(sys.argv[1]).resolve()
study=Path(__file__).resolve().parent
report=json.loads((root/'verified.json').read_text())
assert report['verified']
browser_dir=root/'browser';browser_dir.mkdir(exist_ok=False)
for name in ['sweep-core.js','worker.js']:shutil.copyfile(study/name,browser_dir/name)
(browser_dir/'index.html').write_text('<!doctype html><meta charset="utf-8"><title>Implicit sweep Worker study</title>')
class H(SimpleHTTPRequestHandler):
    def __init__(self,*a,**kw):super().__init__(*a,directory=str(root),**kw)
    def end_headers(self):
        self.send_header('Content-Security-Policy',"default-src 'self'; script-src 'self' 'wasm-unsafe-eval'; worker-src 'self'; connect-src 'self'")
        super().end_headers()
    def log_message(self,*a):pass
server=ThreadingHTTPServer(('127.0.0.1',0),H)
Thread(target=server.serve_forever,daemon=True).start()
origin=f'http://127.0.0.1:{server.server_port}'
results=[]
try:
    with sync_playwright() as p:
        b=p.chromium.launch(headless=True,args=['--no-sandbox','--disable-dev-shm-usage'])
        try:
            page=b.new_page();errors=[];requests=[]
            page.on('pageerror',lambda e:errors.append(str(e)))
            page.on('request',lambda r:requests.append(r.url))
            page.goto(origin+'/browser/index.html')
            info=page.evaluate("""async()=>{
              const w=window.studyWorker=new Worker('worker.js');
              window.studyRPC=(q,transfers=[])=>new Promise((resolve,reject)=>{
                w.onmessage=({data:r})=>{if(r.id!==q.id||!r.ok)reject(Error(r.error||'bad worker response'));else resolve(r)};
                w.onerror=e=>reject(Error(e.message));
                w.postMessage(q,transfers);
              });
              return (await window.studyRPC({id:'self-test',op:'self-test'})).selfTest;
            }""")
            assert info['verified']
            for idx,name in enumerate(['default','density10','depth16','default']):
                item=next(x for x in report['cases'] if x['name']==name)
                undo=idx==3
                result=page.evaluate("""async({name,id,resolutions,repeats})=>{
                  let t=performance.now();
                  const url='/'+name+'/',[meta,wasm,sweeps,colorRaw]=await Promise.all([
                    fetch(url+'meta.json').then(x=>x.json()),fetch(url+'base.wasm').then(x=>x.arrayBuffer()),
                    fetch(url+'sweeps.bin').then(x=>x.arrayBuffer()),fetch(url+'color.bin').then(x=>x.arrayBuffer())]);
                  const d=new DataView(colorRaw),color=[0,8,16].map(i=>d.getFloat64(i,true)),fetchMs=performance.now()-t;
                  const inputBytes=wasm.byteLength+sweeps.byteLength;
                  t=performance.now();const r=await window.studyRPC({id,op:'render',wasm,sweeps,rowCounts:meta.rowCounts,
                    sizeBits:meta.sizeBits,color,resolutions,repeats},[wasm,sweeps]);
                  const roundTripMs=performance.now()-t;
                  for(const f of r.frames){
                    const bytes=new Uint8Array(f.rgba);if(bytes.length!==f.resolution*f.resolution*4)throw Error('bad raster transfer');
                    f.rgbaSha=Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',bytes)),x=>x.toString(16).padStart(2,'0')).join('');
                    delete f.rgba;
                  }
                  return {...r,fetchMs,roundTripMs,inputBytes};
                }""",{'name':name,'id':str(idx),'resolutions':[96] if undo else [96,160],
                      'repeats':1 if undo else 3})
                for f in result['frames']:
                    expected=next(x for x in item['levels'] if x['resolution']==f['resolution'])
                    assert f['rgbaSha']==expected['rgbaSha'] and f['hits']==expected['hits'],(name,f)
                if undo:
                    assert result['setup']['rowMisses']==0 and result['setup']['rowHits']==item['setup']['rows']
                result['case']=name;result['undo']=undo;results.append(result)
                print(name,json.dumps(result),flush=True)
            assert not errors,errors
            assert all(u.startswith(origin+'/') for u in requests),requests
            version=b.version
        finally:b.close()
finally:server.shutdown();server.server_close()
# Exact data-only PNG encoding: no image model, no changed geometry or filtering.
def png(width,height,rgba):
    assert len(rgba)==width*height*4
    def chunk(tag,data):
        return struct.pack('>I',len(data))+tag+data+struct.pack('>I',zlib.crc32(tag+data)&0xffffffff)
    raw=b''.join(b'\0'+rgba[y*width*4:(y+1)*width*4] for y in range(height))
    return b'\x89PNG\r\n\x1a\n'+chunk(b'IHDR',struct.pack('>2I5B',width,height,8,6,0,0,0))+chunk(b'IDAT',zlib.compress(raw))+chunk(b'IEND',b'')
for item in report['cases']:
    folder=root/item['name']
    for level in item['levels']:
        res=level['resolution'];raw=(folder/f'image-{res}.rgba').read_bytes()
        assert hashlib.sha256(raw).hexdigest()==level['rgbaSha']
        (folder/f'image-{res}.png').write_bytes(png(res,res,raw))
out={'verified':True,'chromium':version,'selfTest':info,'cases':results,'sameOrigin':True}
(root/'browser-verified.json').write_text(json.dumps(out,indent=2))
print(json.dumps(out,indent=2))
