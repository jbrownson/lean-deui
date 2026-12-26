import * as E from './events.mjs';
import {draw,applyPacket} from './scene.mjs';
const cv=document.querySelector('#display'),ime=document.querySelector('#ime'),stage=document.querySelector('#stage'),status=document.querySelector('#status'),overlay=document.querySelector('#overlay');
let session,held,queued=[],busy=false,active=false,scheduled=false,pollTimer=null,lastClick=null,heldButtons=new Map(),composing=false,focusOn=false;
const title=document.querySelector('#overlay-title'),detail=document.querySelector('#overlay-detail'),retry=document.querySelector('#retry'),download=document.querySelector('#download');
let transport=null,closing=false,dirty=false,pumping=null;
function displayOverlay(heading,message,canRetry=false){title.textContent=heading;detail.textContent=message;retry.hidden=!canRetry;overlay.hidden=false;}
function setStatus(text,state='ready'){status.textContent=text;status.dataset.state=state;}
function handle(r){if(r.error)throw Error(r.error);if(r.packet)held=applyPacket(held,r.packet);busy=!!r.busy;dirty=!!r.dirty;draw(cv,held);setStatus(r.quit?'Closed':busy?'Evaluating…':dirty?'Modified':'Ready',busy?'busy':'ready');cv.style.cursor=r.scrubbing?'ew-resize':'default';if(r.inputAt){const rect=cv.getBoundingClientRect();ime.style.left=(r.inputAt[0]*rect.width/cv.width)+'px';ime.style.top=(r.inputAt[1]*rect.height/cv.height)+'px';}if(r.quit){session=null;download.disabled=true;displayOverlay('Editor closed','Reopen the document to start a new session.',true);}}
function fail(e){console.error(e);session=null;download.disabled=true;displayOverlay('Editor disconnected',e.message,true);setStatus('Disconnected','error');try{transport?.closeBeacon();}catch{}}
function schedule(){if(active||scheduled||closing||!session)return;scheduled=true;requestAnimationFrame(()=>{scheduled=false;pump();});}
function queue(words){if(!session||closing)return;queued.push(...words);schedule();}
function pump(){
 if(active||closing||!session)return pumping;
 if(pollTimer){clearTimeout(pollTimer);pollTimer=null;}
 active=true;const words=queued.splice(0);
 pumping=(async()=>{try{handle(await transport.events(words));}catch(e){fail(e);}finally{active=false;if(!closing){if(queued.length)schedule();else if(session&&busy)pollTimer=setTimeout(pump,40);}}})();
 return pumping;
}
function measure(){const r=stage.getBoundingClientRect(),d=devicePixelRatio||1,w=Math.max(1,Math.round(r.width*d)),h=Math.max(1,Math.round(r.height*d));if(cv.width!==w||cv.height!==h){cv.width=w;cv.height=h;draw(cv,held);}return {w,h,d};}
let oldSize=null;function resized(){if(!session||closing||!stage.clientWidth||!stage.clientHeight)return;let {w,h,d}=measure();if(!oldSize||d!==oldSize.d)queue(E.density(d));if(!oldSize||w!==oldSize.w||h!==oldSize.h)queue(E.resize(w,h));oldSize={w,h,d};}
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
download.addEventListener('click',async()=>{
 if(!session||closing)return;
 try{
  if(pumping)await pumping;
  if(queued.length)await pump();
  if(!session)return;
  const r=await transport.export();const a=document.createElement('a');
  a.href=URL.createObjectURL(new Blob([r.document],{type:'text/plain'}));a.download=r.filename||'untitled.gid';a.click();
  setTimeout(()=>URL.revokeObjectURL(a.href),2000);
 }catch(e){fail(e);}
});
export function hasChanges(){return dirty;}
export async function closeEditor(){
 closing=true;
 if(pollTimer){clearTimeout(pollTimer);pollTimer=null;}
 if(pumping)await pumping;
 queued=[];session=null;download.disabled=true;
 try{await transport?.close();}catch(e){console.warn('closing session',e);}
 transport=null;held=null;active=false;busy=false;dirty=false;heldButtons.clear();lastClick=null;oldSize=null;closing=false;
}
export async function openEditor(nextTransport,slug){
 displayOverlay('Starting editor','Opening the actual structured document and its projections.');
 setStatus('Starting…','busy');download.disabled=true;transport=nextTransport;
 try{
  await document.fonts.load('16px "Deui Sans"');await document.fonts.load('16px "Deui Mono"');
  const r=await transport.start(slug);session=r.session||true;handle(r);
  if(session){overlay.hidden=true;download.disabled=false;oldSize=null;resized();schedule();}
 }catch(e){fail(e);}
}
export function isOpen(){return !!session;}
export function closeBeacon(){transport?.closeBeacon();}
