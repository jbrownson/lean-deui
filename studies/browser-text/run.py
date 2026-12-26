#!/usr/bin/env python3
"""Actual DOM Canvas vs OffscreenCanvas via Wasm imports on three threads."""
from http.server import SimpleHTTPRequestHandler,ThreadingHTTPServer
from threading import Thread
from pathlib import Path
import hashlib,json,shutil
from playwright.sync_api import sync_playwright

here=Path(__file__).resolve().parent;root=here.parent.parent
out=here/'out';ev=here/'evidence';ev.mkdir(exist_ok=True)
fonts=[]
for name in ('NotoSans-Regular.ttf','NotoSansMono-Regular.ttf'):
    src=root/'assets'/name;dst=out/name;shutil.copyfile(src,dst);b=dst.read_bytes()
    fonts.append({'url':'/'+name,'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()})
(out/'fonts.json').write_text(json.dumps(fonts))
shutil.copyfile(here/'host.js',out/'host.js')
(out/'index.html').write_text('<!doctype html><meta charset="utf-8"><title>Browser text probe</title><canvas id="ink" width="1200" height="200"></canvas><script src="/core.js"></script>')
class H(SimpleHTTPRequestHandler):
    def __init__(self,*a,**kw):super().__init__(*a,directory=str(out),**kw)
    def end_headers(self):
        self.send_header('Cross-Origin-Opener-Policy','same-origin')
        self.send_header('Cross-Origin-Embedder-Policy','require-corp')
        self.send_header('Cross-Origin-Resource-Policy','same-origin')
        super().end_headers()
    def log_message(self,*a):print('HTTP',self.path,flush=True)
s=ThreadingHTTPServer(('127.0.0.1',0),H);Thread(target=s.serve_forever,daemon=True).start()
samples=["","AV","office ffi","e\u0301","é","👩‍💻","🇺🇸","a\r\nb","lambda λ → ∀ ℕ ≤ ∑",
    "words, spaces\u00a0and wrap","中文漢字かな","ภาษาไทย","עברית العربية","a verylongunbrokenword","⟨ x, y ⟩"]
sizes=[15,25,96]
WORKER=r"""async path=>await new Promise(resolve=>{
 const trace=[],name='progred-browser-text-'+crypto.randomUUID(),bc=new BroadcastChannel(name);
 bc.onmessage=e=>{trace.push(e.data);console.log('BOOTTRACE',JSON.stringify(e.data));};
 const u=new URL(path,location.href);u.searchParams.set('trace',name);
 const w=new Worker(u),timer=setTimeout(()=>finish({ok:false,error:'timeout'}),60000);let answered=false;
 function finish(r){
  if(answered)return;answered=true;clearTimeout(timer);
  setTimeout(()=>{w.terminate();bc.close();resolve({...r,trace});},100);
 }
 w.onmessage=e=>finish(e.data);w.onerror=e=>finish({ok:false,error:e.message});
})"""
PAGE=r"""async ({samples,sizes,fonts})=>{
 const T=ProgredBrowserText,started=performance.now();
 await T.loadFonts(fonts);
 const canvas=document.querySelector('#ink'),c=canvas.getContext('2d');
 const rows=[];
 for(let id=0;id<samples.length;id++){
  const s=samples[id],b=[0,1,2].map(k=>T.breaks(k,s));rows.push({id,breaks:b});
  for(const font of [0,1])for(const size of sizes){
   const width=T.width(font,size,s),m=T.metrics(font,size),carets=T.carets(font,size,s);
   T.style(c,font,size);
   const direct=c.measureText(s),fm=c.measureText('Hg');
   if(Math.round(direct.width)!==width||Math.ceil(fm.fontBoundingBoxAscent+fm.fontBoundingBoxDescent)!==m.height||Math.ceil(fm.fontBoundingBoxAscent)!==m.rise)
    throw Error('DOM Canvas vs worker-style metrics disagreement '+id+'/'+font+'/'+size);
   rows.push({id,font,size,width,height:m.height,rise:m.rise,carets});
  }
 }
 const text='AV office e\u0301 λ → ∀ ℕ',x=30,y=110,size=64;
 T.style(c,0,size);const m=c.measureText(text);c.fillStyle='#000';c.fillText(text,x,y);
 const pixels=c.getImageData(0,0,canvas.width,canvas.height).data;
 let l=canvas.width,r=-1,t=canvas.height,b=-1;
 for(let yy=0;yy<canvas.height;yy++)for(let xx=0;xx<canvas.width;xx++)if(pixels[(yy*canvas.width+xx)*4+3]>10){l=Math.min(l,xx);r=Math.max(r,xx);t=Math.min(t,yy);b=Math.max(b,yy);}
 const predicted=[x-m.actualBoundingBoxLeft,x+m.actualBoundingBoxRight,y-m.actualBoundingBoxAscent,y+m.actualBoundingBoxDescent];
 const actual=[l,r+1,t,b+1];
 if(r<0||b<0||actual.some((v,i)=>Math.abs(v-predicted[i])>3))throw Error('Measured vs actual Canvas ink bounds '+JSON.stringify({actual,predicted}));
 const wrapText='one office\nsupercalifragilistic 👩‍💻 e\u0301 word',budget=102;
 const wrapped=T.wrapReference(0,25,wrapText,budget),stops=T.breaks(0,wrapText);let at=0;
 if(wrapped.join('')!==wrapText||!wrapped.some(s=>s.endsWith('\n')))throw Error('Wrapping lost text or hard newline');
 for(const line of wrapped){
  at+=Array.from(line).length;
  if(!stops.includes(at))throw Error('Wrap split grapheme');
  const visible=line.replace(/[\r\n\u0085\u2028\u2029]+$/u,'');
  if(T.width(0,25,visible)>budget&&T.breaks(0,visible).length>2)throw Error('Overwide grapheme fallback '+line);
 }
 const kerning={run:T.width(0,96,'AV'),sum:T.width(0,96,'A')+T.width(0,96,'V')};
 if(!(kerning.run<kerning.sum))throw Error('Kerning absent');
 const av=T.carets(0,96,'AV'),a=T.width(0,96,'A'),v=kerning.run-T.width(0,96,'V');
 if(av[1]<Math.min(a,v)-1||av[1]>Math.max(a,v)+1)throw Error('Kerning caret outside contextual bounds');
 const ligature={run:T.width(0,96,'ffi'),separate:[...'ffi'].reduce((sum,ch)=>sum+T.width(0,96,ch),0),carets:T.carets(0,96,'ffi')};
 if(ligature.run>ligature.separate||ligature.carets.length!==4)throw Error('Unexpected ligature metrics');
 const perfText=('office AV λ e\u0301 ').repeat(30),cold=performance.now();T.carets(0,25,perfText);const coldMs=performance.now()-cold;
 const warm=performance.now();for(let i=0;i<1000;i++)T.carets(0,25,perfText);const warmMs=performance.now()-warm;
 return {rows,predicted,actual,wrapped,kerning,ligature,coldCaretMs:coldMs,warm1000CaretMs:warmMs,pageMs:performance.now()-started};
}"""
def validate_rows(rows):
    breaks={r['id']:r['breaks'] for r in rows if 'breaks' in r}
    assert len(breaks)==len(samples)
    for i,expect in [(3,[0,2]),(4,[0,1]),(5,[0,3]),(6,[0,2]),(7,[0,1,3,4])]:
        assert breaks[i][0]==expect,(i,breaks[i])
    assert 3 in breaks[7][2],'missing mandatory CRLF boundary'
    for i,bs in breaks.items():
        assert bs[0][0]==0 and bs[0][-1]==len(samples[i])
        assert bs[0]==sorted(set(bs[0])) and bs[2]==sorted(set(bs[2]))
        assert all(x in bs[0] for x in bs[1]+bs[2]),(i,bs)
    for r in rows:
        if 'carets' not in r:continue
        c=r['carets'];n=len(samples[r['id']]);stops=breaks[r['id']][0]
        assert len(c)==n+1 and c[0]==0 and c[-1]==r['width'] and c==sorted(c)
        assert 0<=r['rise']<=r['height'] and r['height']>0
        for a,b in zip(stops,stops[1:]):
            assert all(c[i]==c[a] for i in range(a+1,b)),(r,a,b)
        for i in stops:
            chosen=min(stops,key=lambda j:abs(c[j]-c[i]))
            assert chosen in stops and c[chosen]==c[i]
    assert len(rows)==len(samples)*(1+2*len(sizes))

try:
 with sync_playwright() as pw:
    browser=pw.chromium.launch(headless=True,args=['--no-sandbox','--disable-dev-shm-usage'])
    page=browser.new_page();errors=[]
    page.on('pageerror',lambda e:(errors.append(str(e)),print('PAGE ERROR',str(e),flush=True)))
    page.on('console',lambda m:print('CONSOLE',m.type,m.text[:1600],flush=True))
    page.on('worker',lambda w:print('WORKER',w.url,flush=True))
    page.goto(f'http://127.0.0.1:{s.server_port}/')
    assert page.evaluate('crossOriginIsolated && typeof SharedArrayBuffer==="function"')
    workers={}
    # First permit the host Worker to service errors while real pthreads run.
    # Then separately run the original blocking-join model in a fresh engine,
    # with fresh font sets/caches. Reject unless both independently pass.
    for mode in ('poll','blocking'):
        print('PROBE MODE',mode,flush=True)
        worker=page.evaluate(WORKER,'/host.js?mode='+mode)
        (ev/('worker-'+mode+'.json')).write_text(json.dumps(worker,ensure_ascii=False,indent=2))
        if mode=='poll':(ev/'worker.json').write_text(json.dumps(worker,ensure_ascii=False,indent=2))
        if not worker.get('ok') or worker.get('code')!=0:
            print('PROBE FAILURE',json.dumps(worker,ensure_ascii=False),flush=True)
            raise RuntimeError(mode+' browser probe failed; see phase trace')
        workers[mode]=worker
    page_result=page.evaluate(PAGE,{'samples':samples,'sizes':sizes,'fonts':fonts})
    (ev/'page.json').write_text(json.dumps(page_result,ensure_ascii=False,indent=2))
    page.screenshot(path=str(ev/'ink.png'))
    validate_rows(page_result['rows'])
    for mode,worker in workers.items():
        groups=[[] for _ in range(3)];headers=[]
        for line in worker['lines']:
            r=json.loads(line);thread=r.pop('thread');assert thread in range(3)
            if 'fonts' in r:headers.append((thread,r))
            else:groups[thread].append(r)
        assert len(headers)==3
        for thread,h in headers:assert h['fonts']==1 and h['role']==(thread!=0) and h['kern']<h['unKern']
        for group in groups:
            validate_rows(group)
            assert group==page_result['rows'],mode+' DOM Canvas vs real Wasm thread measurement mismatch'
        traces=worker['trace']
        pthread_ids={x['id'] for x in traces if x['scope']=='pthread' and x['phase']=='fonts-ready'}
        assert len(pthread_ids)==2,(mode,pthread_ids,traces)
        assert all(any(x['id']==i and x['phase']=='glue-import-complete' and x['details']['handlerChanged'] for x in traces) for i in pthread_ids)
        assert all(any(x['id']==i and x['phase']=='c-phase' and x['details']['phase']==12 for x in traces) for i in pthread_ids)
    bad=page.evaluate(WORKER,'/host.js?bad=1')
    (ev/'worker-bad-font.json').write_text(json.dumps(bad,ensure_ascii=False,indent=2))
    assert not bad.get('ok') and 'Font SHA-256 mismatch' in bad.get('error',''),bad
    assert not errors,errors
    summary={'verified':True,'threadCount':3,'actualPthreads':2,'fontsPerThread':2,'samples':len(samples),
      'shapesPerThread':len(samples)*2*len(sizes),'exactSameBrowserMetrics':True,'badFontRejected':True,
      'modesVerified':list(workers),'workerTimings':{mode:{'bootMs':r['bootMs'],'measurementMs':r['probeMs']} for mode,r in workers.items()},
      'pageMs':page_result['pageMs'],'coldCaretMs':page_result['coldCaretMs'],'warm1000CaretMs':page_result['warm1000CaretMs'],
      'kerning':page_result['kerning'],'ligature':page_result['ligature'],
      'rtlVisualCaretMapping':'not claimed','lineBreaks':'conservative word/grapheme strategy'}
    (ev/'result.json').write_text(json.dumps(summary,indent=2));print(json.dumps(summary,indent=2))
    browser.close()
finally:s.shutdown();s.server_close()
