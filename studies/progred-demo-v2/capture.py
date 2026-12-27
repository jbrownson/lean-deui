import asyncio,base64,functools,hashlib, http.server, json, math, os, re, threading, time
from pathlib import Path
from playwright.async_api import async_playwright
ROOT=Path(os.getenv('PROGRED_RELEASE','capture-work/release')).resolve()
OUT=Path(os.getenv('PROGRED_CAPTURE','capture-work/video')).resolve()
OUT.mkdir(exist_ok=True)
class Server(http.server.SimpleHTTPRequestHandler):
    def end_headers(self):
        self.send_header('Cross-Origin-Opener-Policy','same-origin')
        self.send_header('Cross-Origin-Embedder-Policy','require-corp')
        self.send_header('Cross-Origin-Resource-Policy','same-origin')
        super().end_headers()
    def log_message(self,*args):pass
server=http.server.ThreadingHTTPServer(('127.0.0.1',0),functools.partial(Server,directory=str(ROOT)))
threading.Thread(target=server.serve_forever,daemon=True).start()
BASE=f'http://127.0.0.1:{server.server_port}/wasm-v1/browser-spike/editor.html'
OBS=r'''(() => {
 window.__texts=[];window.__fills=[];window.__strokes=[];window.__frames=[];window.__rasters=[];window.__rasterRefs=[];
 const p=CanvasRenderingContext2D.prototype, is=c=>c.canvas.id==='cv';
 function pt(c,x,y){let t=c.getTransform();return {x:t.a*x+t.c*y+t.e,y:t.b*x+t.d*y+t.f}}
 const rect=p.fillRect;p.fillRect=function(x,y,w,h){if(is(this)&&x===0&&y===0&&w===this.canvas.width&&h===this.canvas.height){window.__texts=[];window.__fills=[];window.__strokes=[];window.__rasters=[];window.__rasterRefs=[];}return rect.apply(this,arguments)};
 const text=p.fillText;p.fillText=function(s,x,y){if(is(this)){let a=pt(this,x,y);window.__texts.push({text:String(s),x:a.x,y:a.y,size:Number((String(this.font).match(/([\d.]+)px/)||[0,13])[1]),font:this.font});}return text.apply(this,arguments)};
 const begin=p.beginPath;p.beginPath=function(){this.__pts=[];return begin.apply(this,arguments)};
 for(const k of ['moveTo','lineTo']){const fn=p[k];p[k]=function(x,y){if(is(this)&&this.__pts)this.__pts.push(pt(this,x,y));return fn.apply(this,arguments)}}
 const fill=p.fill;p.fill=function(){if(is(this)&&this.__pts?.length){const q=this.__pts;window.__fills.push({color:String(this.fillStyle),bounds:[Math.min(...q.map(p=>p.x)),Math.min(...q.map(p=>p.y)),Math.max(...q.map(p=>p.x)),Math.max(...q.map(p=>p.y))]});}return fill.apply(this,arguments)};
 const stroke=p.stroke;p.stroke=function(){if(is(this)&&this.__pts?.length){window.__strokes.push({color:String(this.strokeStyle),points:this.__pts.slice()});}return stroke.apply(this,arguments)};
 const image=p.drawImage;p.drawImage=function(source,x,y,w,h){if(is(this)){let a=pt(this,x,y);window.__rasters.push({x:a.x,y:a.y,w,h,columns:source.width,rows:source.height});window.__rasterRefs.push(source)}return image.apply(this,arguments)};
 const W=window.Worker;
 window.Worker=new Proxy(W,{construct(target,args){const w=Reflect.construct(target,args);w.addEventListener('message',e=>{const m=e.data;if(m?.type==='result'&&m.packets){const r=m.packets.at(-1);if(r?.packet){window.__frames.push({at:performance.now(),busy:r.busy,dirty:r.dirty,slim:r.slim,progressive:r.progressive||[]});if(window.__frames.length>2000)window.__frames.shift()}}});return w}});
})();'''
def digest(data): return hashlib.sha256(data).hexdigest()
class Recorder:
    def __init__(self,page,name): self.page=page;self.name=name;self.dir=OUT/name;self.dir.mkdir(exist_ok=True);self.frames=[];self.cdp=None;self.t=0;self.active=False;self.marks=[]
    async def start(self):
        self.cdp=await self.page.context.new_cdp_session(self.page)
        self.t=time.monotonic();self.active=True
        self.cdp.on('Page.screencastFrame',self.on_frame)
        await self.cdp.send('Page.startScreencast',dict(format='jpeg',quality=88,maxWidth=1600,maxHeight=1000,everyNthFrame=2))
        await asyncio.sleep(.4)
    def on_frame(self,event):
        asyncio.create_task(self.ack(event['sessionId']))
        if not self.active:return
        path=self.dir/f'{len(self.frames):05d}.jpg';path.write_bytes(base64.b64decode(event['data']))
        self.frames.append({'path':path.name,'t':round(time.monotonic()-self.t,4)})
    async def ack(self,session):
        try: await self.cdp.send('Page.screencastFrameAck',{'sessionId':session})
        except Exception: pass
    async def mark(self,name):
        self.marks.append({'name':name,'t':round(time.monotonic()-self.t,4)})
        await self.page.screenshot(path=str(self.dir/(name+'.png')))
        snap=await self.page.screenshot(type='jpeg',quality=88)
        path=self.dir/f'{len(self.frames):05d}.jpg';path.write_bytes(snap)
        self.frames.append({'path':path.name,'t':round(time.monotonic()-self.t,4)})
    async def stop(self):
        await asyncio.sleep(.6);self.active=False;end=time.monotonic()-self.t
        await self.cdp.send('Page.stopScreencast');await self.cdp.detach()
        (self.dir/'recording.json').write_text(json.dumps({'name':self.name,'frames':self.frames,'marks':self.marks,'duration':end},indent=2))
        print('REC',self.name,len(self.frames),round(end,2),flush=True)
async def observed(p): return await p.evaluate("window.__texts.filter(t=>t.x>=0&&t.y>=0&&t.x<document.querySelector('#cv').width&&t.y<document.querySelector('#cv').height)")
async def ready(p,timeout=180000):
    await p.wait_for_function("document.querySelector('#status')?.dataset.state==='ready' && ['Ready','Modified'].includes(document.querySelector('#status')?.textContent) && window.__texts?.length>3",timeout=timeout)
async def open_doc(ctx,slug):
    p=await ctx.new_page();await p.add_init_script(OBS)
    p.on('pageerror',lambda x:print('PAGEERR',slug,str(x)[:400],flush=True))
    p.on('console',lambda x:print('CONSOLEERR',slug,x.text[:300],flush=True) if x.type=='error' else None)
    t=time.monotonic();print('OPEN',slug,flush=True)
    await p.goto(BASE+'#'+slug,wait_until='domcontentloaded',timeout=120000)
    await ready(p,300000);print('READY',slug,round(time.monotonic()-t,2),flush=True)
    return p
async def device_click(p,x,y):
    b=await p.locator('#cv').bounding_box();size=await p.locator('#cv').evaluate('(c)=>({w:c.width,h:c.height})')
    cx=b['x']+x*b['width']/size['w'];cy=b['y']+y*b['height']/size['h']
    await p.mouse.move(cx,cy);await asyncio.sleep(.16);await p.mouse.click(cx,cy)
async def hit(p,t):
    await device_click(p,t['x']+3,t['y']-t['size']/2)
async def key(p,k): await p.locator('#cv').focus();await p.keyboard.press(k);await asyncio.sleep(.18)
async def snapshot(p,name):
    await p.screenshot(path=str(OUT/(name+'.png')))
    (OUT/(name+'.json')).write_text(json.dumps(await p.evaluate('({texts:window.__texts,fills:window.__fills,rasters:window.__rasters,frames:window.__frames.slice(-10)})'),indent=2))
async def export(p,tag,lean=False):
    async with p.expect_download(timeout=120000) as dl:
        await p.locator('#export-lean' if lean else '#export').click()
    d=await dl.value;path=OUT/(tag+('.lean' if lean else '.gid'));await d.save_as(path);return path.read_bytes()
async def literal(p,label,value):
    ts=await observed(p)
    lab=next(x for x in ts if x['text']==label)
    xs=[x for x in ts if x['text']==str(value) and x['x']>=lab['x'] and abs(x['y']-lab['y'])<2]
    if not xs:raise RuntimeError((label,value,lab,ts))
    return min(xs,key=lambda x:x['x'])
async def edit(p,t,new):
    await hit(p,t);await key(p,'Control+a');await p.keyboard.type(str(new),delay=70);await key(p,'Enter')
def req(ok,msg):
    if not ok: raise RuntimeError(msg)
async def scene_text(p): return re.sub(r'\s+',' ',' '.join(t['text'] for t in await observed(p)))
async def wait_text(p,substring,timeout=120000):
    await p.wait_for_function("(t)=>window.__texts?.map(x=>x.text).join(' ').replace(/\\s+/g,' ').includes(t)",arg=substring,timeout=timeout)
async def wait_until(p,pred,timeout=120000):
    end=time.monotonic()+timeout/1000
    while time.monotonic()<end:
        if await pred():return
        await asyncio.sleep(.1)
    raise RuntimeError('Timed out waiting for actual scene state')
async def restore(p,initial,tag,max_undo=4):
    for i in range(max_undo+1):
        current=await export(p,tag+str(i))
        if current==initial:return i
        await key(p,'Control+z');await asyncio.sleep(.5);await ready(p)
    raise RuntimeError('Undo failed exact GID parity')
async def raster_sigs(p):
    refs=await p.evaluate("""() => window.__rasterRefs.map(c=>({w:c.width,h:c.height,
        bytes:Array.from(c.getContext('2d').getImageData(0,0,c.width,c.height).data)}))""")
    return [(r['w'],r['h'],digest(bytes(r['bytes']))) for r in refs]
def norm_color(s):
    s=s.lower()
    if s.startswith('#'):return s[:7]
    n=re.findall(r'\d+',s)
    return '#'+''.join(f'{int(x):02x}' for x in n[:3]) if len(n)>=3 else s
async def tiles(p):
    a=await p.evaluate('window.__fills')
    out=[]
    for f in a:
        x,y,x2,y2=f['bounds'];c=norm_color(f['color'])
        if c in ('#355762','#e3e9e8','#ffffff') and abs(x2-x-30)<.1 and abs(y2-y-30)<.1:out.append((x,y,x2,y2,c))
    return sorted(out,key=lambda f:(f[1],f[0]))
async def edges(p):
    a=await p.evaluate('window.__strokes')
    return [[(q['x'],q['y']) for q in f['points']] for f in a if norm_color(f['color'])=='#ad6445' and len(f['points'])==2 and abs(f['points'][0]['x']-f['points'][1]['x'])>100]

async def odd(p):
    initial=await export(p,'odd-before')
    req('165' in await scene_text(p),'Odd initial evaluation missing')
    picker_ok=False
    # Actual type-aware reference edit. This optional clip is kept only
    # if both type heading and exact restoration are verified.
    rp=Recorder(p,'picker')
    await rp.start()
    try:
        ts=await observed(p)
        refs=[t for t in ts if t['text'].strip()=='square']
        req(len(refs)>=2,'No distinct square reference')
        ref=max(refs,key=lambda t:t['y'])
        await hit(p,ref);await key(p,'Backspace');await key(p,'Enter')
        await wait_text(p,'Expected',20000)
        await wait_text(p,'Nat → Nat',10000)
        req('square' in await scene_text(p),'Type picker missing square')
        await rp.mark('type-picker')
        await asyncio.sleep(1)
        await key(p,'ArrowDown');await key(p,'Enter');await ready(p)
        req((await export(p,'picker-restored'))==initial,'Picker did not restore original reference')
        await rp.mark('restored')
        picker_ok=True
    except Exception as e:
        print('OPTIONAL PICKER not verified',str(e)[:300],flush=True)
        await key(p,'Escape')
        await ready(p)
        await restore(p,initial,'picker-recover-')
    finally:await rp.stop()
    r=Recorder(p,'odd');await r.start();await r.mark('before')
    t=next(t for t in await observed(p) if t['text']=='10')
    await edit(p,t,14);await wait_text(p,'455');await ready(p)
    changed=await export(p,'odd-edited');req(changed!=initial and b'0x0e00000000000000' in changed,'Actual odd edit absent')
    await r.mark('edited');await asyncio.sleep(1.2)
    await key(p,'Control+z');await wait_text(p,'165');await ready(p)
    req(await export(p,'odd-undo')==initial,'Odd undo mismatch')
    await r.mark('undo');await r.stop()
    return {'pickerVerified':picker_ok,'before':165,'after':455,'undoExact':True,'initialSha256':digest(initial),'changedSha256':digest(changed)}

async def evidence(p):
    initial=await export(p,'evidence-before')
    before=await edges(p);req(len(before)==1,'Initial actual challenge edge absent')
    r=Recorder(p,'evidence');await r.start();await r.mark('before')
    ts=await observed(p);refs=[t for t in ts if t['text'].strip()=='E3' and any(h['text'].strip()=='Challenges' and h['x']<t['x'] and abs(h['y']-t['y'])<2 for h in ts)]
    req(len(refs)==1,'Unique E3 challenge reference absent')
    await hit(p,refs[0]);await key(p,'Backspace')
    async def noedge():return not await edges(p)
    await wait_until(p,noedge);await ready(p)
    await r.mark('removed');await asyncio.sleep(.7)
    await p.keyboard.type('E4',delay=90);await key(p,'Enter')
    async def changed_edge():
        a=await edges(p);return len(a)==1 and a!=before
    await wait_until(p,changed_edge);await ready(p)
    after=await edges(p);changed=await export(p,'evidence-edited')
    req(changed!=initial,'Evidence graph unchanged')
    await r.mark('rerouted');await asyncio.sleep(1.1)
    await r.stop()
    await restore(p,initial,'evidence-undo')
    return {'edgeBefore':before,'edgeAfter':after,'initialSha256':digest(initial),'changedSha256':digest(changed),'undoExact':True}

async def nonogram(p):
    initial=await export(p,'nonogram-before')
    before=await tiles(p);req(len(before)==49 and before[0][4]=='#355762','Actual 7x7 board absent')
    r=Recorder(p,'nonogram');await r.start();await r.mark('before')
    x,y,x2,y2,_=before[0];await device_click(p,(x+x2)/2,(y+y2)/2);await wait_text(p,'Contradictions: 1');await ready(p)
    after=await tiles(p);req(len(after)==49 and after[0][4]=='#e3e9e8' and after[1:]==before[1:],'Actual A1 choice parity')
    changed=await export(p,'nonogram-edited');req(changed!=initial,'Choice did not edit GID')
    await r.mark('choice');await asyncio.sleep(.6)
    await key(p,'Control+z');await wait_text(p,'Contradictions: 0');await ready(p)
    req(await export(p,'nonogram-undo')==initial,'Nonogram undo mismatch')
    await r.mark('undo')
    await key(p,'Control+2')
    async def plain():return len(await tiles(p))==0 and (await p.evaluate('window.__frames.at(-1)?.slim')) is False
    await wait_until(p,plain);await ready(p)
    req(await export(p,'nonogram-plain')==initial,'Plain changed GID')
    await r.mark('plain');await asyncio.sleep(1.3)
    await key(p,'Control+8')
    async def slim():return len(await tiles(p))==49 and (await p.evaluate('window.__frames.at(-1)?.slim')) is True
    await wait_until(p,slim);await ready(p);req(await tiles(p)==before,'Slim board not restored')
    req(await export(p,'nonogram-slim')==initial,'Slim changed GID')
    await r.mark('slim');await r.stop()
    return {'cells':49,'sameGidPlainSlim':True,'choiceUndoExact':True,'initialSha256':digest(initial),'choiceSha256':digest(changed)}

async def source_reader(p):
    initial=await export(p,'source-before')
    r=Recorder(p,'source');await r.start();await r.mark('before')
    async def disclosure(glyph):
        ts=await observed(p);heading=next(x for x in ts if x['text'].strip()=='Module imports')
        title=min((t for t in ts if t['text'].strip()=='Syntax tree / editable source' and t['y']>heading['y']),key=lambda t:t['y'])
        arrow=max((t for t in ts if t['text'].strip()==glyph and abs(t['y']-title['y'])<2 and t['x']<title['x']),key=lambda t:t['x'])
        await hit(p,arrow);await ready(p)
    await disclosure('▸');await wait_text(p,'Lean.Parser.Module.header');await r.mark('syntax');await asyncio.sleep(.8)
    await disclosure('▾')
    await p.wait_for_function("!window.__texts.some(t=>t.text.includes('Lean.Parser.Module.header'))")
    await r.mark('refolded')
    ts=await observed(p);refs=[t for t in ts if t['text'].strip()=='abbrev Rows' and any(h['text'].strip()=='Uses at import:' and h['x']<t['x'] and abs(h['y']-t['y'])<2 for h in ts)]
    req(bool(refs),'Actual stored Rows reference absent')
    before_focus=await scene_text(p)
    await hit(p,refs[0]);await key(p,'Control+g');await ready(p)
    await wait_text(p,'Rows');req(await scene_text(p)!=before_focus,'Reference navigation did not change scene');await r.mark('focused');await asyncio.sleep(1)
    await key(p,'Control+[');await ready(p)
    req(await export(p,'source-restored')==initial,'Source browsing mutated GID')
    actual=await export(p,'source-export',lean=True)
    expected=Path(os.getenv('PROGRED_EVIDENCE','capture-work/evidence'))/'static-evidence/editor-editor-source-export.lean'
    req(expected.is_file() and expected.read_bytes()==actual,'Source export differs from verified evidence')
    req(await p.locator('#source-note').is_visible(),'Source reader warning absent')
    await r.mark('exported');await r.stop()
    return {'browsingOnly':True,'proofChecked':False,'exactGid':True,'exportBytes':len(actual),'exportSha256':digest(actual)}

async def cad(p):
    initial=await export(p,'cad-before');before=await raster_sigs(p)
    req(any(x[0:2]==(96,96) for x in before),'Actual stock/analytic raster absent')
    r=Recorder(p,'cad');await r.start();await r.mark('before')
    t=await literal(p,'size · mm',30);await p.evaluate('window.__frames=[]');start=time.monotonic();await edit(p,t,36)
    partial=None
    end=time.monotonic()+90
    while time.monotonic()<end:
        frames=await p.evaluate('window.__frames')
        for f in reversed(frames):
            if f['progressive'] and f['busy']:
                partial=f['progressive'][0];break
        if partial and 'Progressive' in await scene_text(p):
            await r.mark('progressive');break
        status=await p.locator('#status').inner_text()
        if status=='Modified':break
        await asyncio.sleep(.07)
    req(partial is not None,'No actual progressive frame observed')
    await ready(p,180000);await literal(p,'size · mm',36);settled=time.monotonic()-start
    after=await raster_sigs(p);changed=await export(p,'cad-edited')
    req(changed!=initial and after!=before and len(after)==len(before),'CAD actual raster did not change')
    await r.mark('edited');await asyncio.sleep(.8)
    # Move the actual viewport down to the sampled path view.
    b=await p.locator('#cv').bounding_box();await p.mouse.move(b['x']+300,b['y']+b['height']*.7);await p.mouse.wheel(0,620);await asyncio.sleep(.7)
    await r.mark('paths');await r.stop()
    await key(p,'Control+z');await ready(p,180000);req(await export(p,'cad-undo')==initial,'CAD undo mismatch')
    return {'initialRasterSha256':before,'editedRasterSha256':after,'undoExact':True,'partialObserved':partial,'editToSettledSeconds':round(settled,3)}

async def slicing(p):
    initial=await export(p,'slice-before');before=await raster_sigs(p)
    req(any(x[:2]==(80,80) for x in before),'Actual ideal deposit raster absent')
    match=re.search(r'2 contours · (\d+) hatch paths',await scene_text(p));req(bool(match),'Initial hatch count absent')
    count0=int(match.group(1))
    r=Recorder(p,'slice');await r.start();await r.mark('before')
    t=await literal(p,'hatch spacing · mm',1.2);await edit(p,t,2.4);await ready(p)
    await literal(p,'hatch spacing · mm',2.4)
    after=await raster_sigs(p);match=re.search(r'2 contours · (\d+) hatch paths',await scene_text(p));req(bool(match),'Edited hatch count absent')
    count1=int(match.group(1));req(count1<count0 and after!=before,'Actual hatch strategy did not change')
    changed=await export(p,'slice-edited');req(changed!=initial,'Slice edit did not change GID')
    await r.mark('edited');await asyncio.sleep(1);await r.stop()
    await key(p,'Control+z');await ready(p);req(await export(p,'slice-undo')==initial,'Slice undo mismatch')
    return {'hatchBefore':count0,'hatchAfter':count1,'initialRasterSha256':before,'editedRasterSha256':after,'undoExact':True}

async def main():
    actions={'odd-squares':odd,'evidence':evidence,'nonogram':nonogram,'editor-source':source_reader,'fidget-cube':cad,'programmable-slice':slicing}
    results={}
    async with async_playwright() as pw:
        browser=await pw.chromium.launch(headless=True,args=['--no-sandbox','--disable-dev-shm-usage','--disable-background-timer-throttling'])
        ctx=await browser.new_context(viewport={'width':1600,'height':1000},device_scale_factor=1,accept_downloads=True)
        for slug,action in actions.items():
            p=await open_doc(ctx,slug)
            await snapshot(p,slug+'-initial')
            results[slug]=await action(p)
            print('VERIFIED',slug,json.dumps(results[slug]),flush=True)
            (OUT/'capture-evidence.json').write_text(json.dumps(results,indent=2))
            await p.close()
        await browser.close()
    results['verified']=True
    (OUT/'capture-evidence.json').write_text(json.dumps(results,indent=2))
if __name__=='__main__':asyncio.run(main())
