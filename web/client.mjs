import * as E from './events.mjs';
import {draw,applyPacket} from './scene.mjs';
const cv=document.querySelector('#display'),ime=document.querySelector('#ime'),stage=document.querySelector('#stage'),status=document.querySelector('#status'),overlay=document.querySelector('#overlay');
let session,held,queued=[],busy=false,active=false,scheduled=false,pollTimer=null,lastClick=null,heldButtons=new Map(),composing=false,focusOn=false;
const post=async(path,body)=>{const res=await fetch(path,{method:'POST',headers:{'content-type':'application/json'},body:JSON.stringify(body)});if(!res.ok)throw Error(await res.text());return res.json();};
function handle(r){if(r.error)throw Error(r.error);if(r.packet)held=applyPacket(held,r.packet);busy=!!r.busy;draw(cv,held);status.textContent=r.quit?'Closed':busy?'Evaluating…':r.dirty?'Modified':'Ready';cv.style.cursor=r.scrubbing?'ew-resize':'default';if(r.inputAt){const rect=cv.getBoundingClientRect();ime.style.left=(r.inputAt[0]*rect.width/cv.width)+'px';ime.style.top=(r.inputAt[1]*rect.height/cv.height)+'px';}if(r.quit){session=null;overlay.hidden=false;overlay.textContent='Editor closed. Reload to start a new session.';}}
function fail(e){console.error(e);session=null;overlay.hidden=false;overlay.textContent='Editor bridge disconnected: '+e.message;status.textContent='Disconnected';}
function schedule(){if(active||scheduled||!session)return;scheduled=true;requestAnimationFrame(()=>{scheduled=false;pump();});}
function queue(words){queued.push(...words);schedule();}
async function pump(){if(active||!session)return;if(pollTimer){clearTimeout(pollTimer);pollTimer=null;}active=true;const words=queued.splice(0);try{handle(await post('/api/events',{session,words}));}catch(e){fail(e);}finally{active=false;if(queued.length)schedule();else if(session&&busy)pollTimer=setTimeout(pump,40);}}
function measure(){const r=stage.getBoundingClientRect(),d=devicePixelRatio||1,w=Math.max(1,Math.round(r.width*d)),h=Math.max(1,Math.round(r.height*d));if(cv.width!==w||cv.height!==h){cv.width=w;cv.height=h;draw(cv,held);}return {w,h,d};}
let oldSize=null;function resized(){let {w,h,d}=measure();if(!oldSize||d!==oldSize.d)queue(E.density(d));if(!oldSize||w!==oldSize.w||h!==oldSize.h)queue(E.resize(w,h));oldSize={w,h,d};}
function pos(e){const r=cv.getBoundingClientRect();return[(e.clientX-r.left)*cv.width/r.width,(e.clientY-r.top)*cv.height/r.height];}
function focusInput(){if(document.activeElement!==ime)ime.focus({preventScroll:true});}
cv.addEventListener('pointerdown',e=>{e.preventDefault();focusInput();const [x,y]=pos(e),now=performance.now(),count=lastClick&&e.button===lastClick.button&&now-lastClick.time<450&&Math.hypot(x-lastClick.x,y-lastClick.y)<8*(devicePixelRatio||1)?lastClick.count+1:1;lastClick={x,y,time:now,count,button:e.button};heldButtons.set(e.button,count);try{cv.setPointerCapture(e.pointerId);}catch{}queue(E.press(x,y,e.button,true,count,E.mods(e)));});
cv.addEventListener('pointermove',e=>{const samples=e.getCoalescedEvents?.()||[];for(const sample of samples.length?samples:[e])queue(E.move(...pos(sample)));});
cv.addEventListener('pointerup',e=>{queue(E.press(...pos(e),e.button,false,heldButtons.get(e.button)||1,E.mods(e)));heldButtons.delete(e.button);});
cv.addEventListener('pointercancel',()=>{heldButtons.clear();queue(E.event(8,0));if(focusOn)queue(E.event(8,1));});
cv.addEventListener('pointerleave',()=>queue(E.event(7)));
cv.addEventListener('contextmenu',e=>e.preventDefault());
cv.addEventListener('wheel',e=>{e.preventDefault();const unit=e.deltaMode===1?16:e.deltaMode===2?stage.clientHeight:1;queue(E.wheel(...pos(e),-e.deltaX*unit/40,-e.deltaY*unit/40));},{passive:false});
ime.addEventListener('focus',()=>{focusOn=true;queue(E.event(8,1));});
ime.addEventListener('blur',()=>{focusOn=false;heldButtons.clear();queue(E.event(8,0));});
window.addEventListener('blur',()=>{heldButtons.clear();queue(E.event(8,0));});
ime.addEventListener('keydown',e=>{
  if(e.isComposing||e.key==='Process')return;
  const code=E.keyCode(e);if(!code)return;
  const shortcut=e.ctrlKey||e.metaKey||e.altKey;queue(E.key(code,true,E.mods(e)));
  if(shortcut||Array.from(e.key).length!==1&&e.key!=='Dead')e.preventDefault();
});
ime.addEventListener('keyup',e=>{const code=E.keyCode(e);if(code)queue(E.key(code,false,E.mods(e)));});
ime.addEventListener('compositionstart',()=>{composing=true;});
ime.addEventListener('compositionupdate',e=>queue(E.preedit(e.data||'',Array.from(e.data||'').length,0)));
ime.addEventListener('compositionend',e=>{composing=false;queue(E.preedit(''));if(e.data)queue(E.text(e.data));ime.value='';});
ime.addEventListener('beforeinput',e=>{if(composing||e.isComposing)return;if(e.inputType==='insertText'&&e.data){e.preventDefault();queue(E.text(e.data));}else if(e.inputType==='insertFromPaste'){e.preventDefault();/* Native session clipboard is used by Ctrl/Cmd+V. */}});
ime.addEventListener('input',()=>{if(!composing)ime.value='';});
new ResizeObserver(resized).observe(stage);
document.querySelector('#download').addEventListener('click',async()=>{if(!session)return;try{const r=await post('/api/export',{session});const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([r.document],{type:'text/plain'}));a.download=r.filename||'untitled.gid';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),2000);}catch(e){fail(e);}});
try{
  await document.fonts.load('16px "Deui Sans"');await document.fonts.load('16px "Deui Mono"');
  const r=await post('/api/start',{});session=r.session;handle(r);overlay.hidden=true;document.querySelector('#download').disabled=false;oldSize=null;resized();focusInput();schedule();
}catch(e){fail(e);}
window.addEventListener('pagehide',()=>{if(session)navigator.sendBeacon('/api/close',new Blob([JSON.stringify({session})],{type:'application/json'}));});
