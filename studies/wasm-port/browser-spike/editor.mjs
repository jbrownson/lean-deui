import {applyPacket,draw} from './scene.mjs';import * as E from './events.mjs';import './text-assets.js';
const cv=document.querySelector('#cv'),status=document.querySelector('#status'),overlay=document.querySelector('#overlay'),qp=new URLSearchParams(location.search),aot=qp.has('aot');
const forward=qp.get('forward')==='1';
const fixedCapture=qp.get('capture')==='1'; // explicit raw CI capture only
const textBackend=qp.get('text')==='browser'?'browser':'fallback';
const domainFixtures=forward&&textBackend==='browser'&&qp.get('domains')==='1';
const sourceReader=domainFixtures&&qp.get('sourceReader')==='1';
const allowed=forward?['odd-squares','fidget-cube',...(domainFixtures?['nonogram','evidence','programmable-slice']:[]),...(sourceReader?['editor-source']:[])]:['odd-squares'];
const fixtureTitles={'odd-squares':'Odd squares','fidget-cube':'CNC fidget cube',nonogram:'Logic notebook',evidence:'Evidence brief','programmable-slice':'Programmable slice','editor-source':'Lean source reader'};
const docName=allowed.includes(qp.get('document'))?qp.get('document'):'odd-squares';
const documentSelect=document.querySelector('#document');
if(documentSelect){documentSelect.hidden=!forward;documentSelect.replaceChildren(...allowed.map(id=>{const option=document.createElement('option');option.value=id;option.textContent=fixtureTitles[id];return option;}));documentSelect.value=docName;documentSelect.onchange=()=>{qp.set('document',documentSelect.value);location.search=qp.toString();};}
const started=performance.now(),timing={};const worker=new Worker('/browser-spike/worker.js?assetBase='+encodeURIComponent(qp.get('assetBase')||(aot?'/aot-spike/app':'/aot-spike/fixed-shell'))+'&bundle='+encodeURIComponent((aot?'/browser-spike/library-aot.tar.gz':'/browser-spike/library-editor.tar.gz'))+(aot?'&aot=1':'')+'&text='+textBackend);
const header='module\npublic meta import HostBootstrap\n';let held=null,frame=null,seq=0,ready=false,active=null,chain=Promise.resolve();
const stage=document.querySelector('#stage'),ime=document.querySelector('#keyboard-input'),typeButton=document.querySelector('#type');
if(fixedCapture)document.body.classList.add('capture');
if(docName==='editor-source')document.body.classList.add('source-reader');
window.editor={get timing(){return {...timing}},get ready(){return ready},get held(){return held},get frame(){return frame},get failed(){return window.failure||null}};
function setStatus(text,state='ready'){if(status.textContent!==text)status.textContent=text;status.dataset.state=state;}
function updateControls(){
 const disabled=!ready||!!window.failure||!!frame?.quit;
 for(const id of ['export','export-lean','type']){const el=document.getElementById(id);if(el)el.disabled=disabled;}
}
const error=e=>{window.failure=String(e);setStatus('Failed','error');overlay.hidden=false;overlay.textContent=String(e);updateControls();console.error(e)};
worker.onerror=e=>error(e.message);
worker.onmessage=({data:m})=>{switch(m.type){
case 'ready':if(m.textBackend!==textBackend){error('Worker text backend mismatch');worker.terminate();break;}document.querySelector('header em').textContent=textBackend==='browser'?'experimental Wasm · browser-native text':'experimental Wasm · unshaped text metrics';timing.runtimeReadyMs=performance.now()-started;boot();break;
case 'progress':
 // Debug lines can follow a completed Lean packet. They are diagnostic
 // output, never the user-visible state of the editor.
 if(!ready&&!window.failure){
  const msg=String(m.data||'');
  if(/^Loaded \d+ files/.test(msg)){setStatus('Loading libraries…','busy');overlay.textContent='Loading Lean libraries…';}
  else if(/\d+ \/ \d+ MiB/.test(msg)){setStatus('Downloading…','busy');overlay.textContent='Downloading the Lean runtime and libraries…';}
 }
 break;
case 'result':if(active){const a=active;active=null;const errs=(m.diagnostics||[]).filter(d=>d.severity==='error');if(!m.success||errs.length){a.reject(Error(JSON.stringify(errs.length?errs:m)));break;}let result=m.packets?.at(-1);for(const d of m.diagnostics||[]){const v=d.data||'',i=v.indexOf('@@PROGRED@@');if(i>=0)try{result=JSON.parse(v.slice(i+11).trim())}catch(e){}}if(!result)a.reject(Error('No Lean editor packet: '+JSON.stringify(m).slice(0,1500)));else a.resolve(result)}break;
case 'error':error(m.data);break;
}};
function call(op,arg){return new Promise((resolve,reject)=>{if(active)return reject(Error('overlapping calls'));active={resolve,reject};worker.postMessage({id:++seq,op,arg,code:header+`#eval ProgredHost.${op} ${JSON.stringify(arg)}`,path:'wasm-editor.lean'});});}
function updateStatus(){
 if(window.failure)return;
 if(!ready||!frame){setStatus('Starting…','busy');return;}
 if(frame.quit){setStatus('Closed');overlay.hidden=false;overlay.textContent='Editor closed. Reload or choose another example to open a new session.';updateControls();return;}
 overlay.hidden=true;
 if(!viewportReady)setStatus('Resizing…','busy');
 else if(frame.busy)setStatus('Evaluating…','busy');
 else setStatus(frame.dirty?'Modified':'Ready');
 updateControls();
}
let progressObserver=null;
function accept(r){
 if(r.packet){
  held=applyPacket(held,r.packet);
  if(cv.width!==r.width||cv.height!==r.height){
   cv.width=r.width;cv.height=r.height;
   if(fixedCapture)cv.style.width='min(100vw,'+r.width+'px)';
  }
  draw(cv,held,textBackend);frame=r;
  if(progressObserver)progressObserver(r);
  if(!r.busy&&viewportReady)timing.firstSettledMs??=performance.now()-started;
  updateStatus();
  // A frame can change chrome state (Evaluating/Modified/Ready), or
  // coincide with a browser keyboard/layout change. Never leave the
  // scene on stale bounds while waiting for a ResizeObserver delivery.
  if(!fixedCapture&&viewportApplied&&!sameViewport(measureViewport(),viewportApplied))queueViewport();
 }
 return r;
}
async function boot(){try{
 const response=await fetch('/project/examples/'+docName+'.gid');
 if(!response.ok)throw Error('Example load failed: '+response.status);
 const src=await response.text();
 if(textBackend==='browser'){
  const assets=await ProgredTextAssets.raw(qp.get('assetBase')||'/aot-spike/app');
  await import(assets.core);await ProgredBrowserText.loadFonts(assets.fonts);
 }else await document.fonts.ready;
 setStatus('Opening…','busy');overlay.textContent='Opening the structured document…';
 accept(await call('start',src));timing.firstFrameMs=performance.now()-started;
 await startViewport();
 ready=true;if(frame&&!frame.busy&&viewportReady)timing.firstSettledMs??=performance.now()-started;
 updateStatus();cv.focus({preventScroll:true});setEditorFocus(true);setTimeout(poll,150)
}catch(e){error(e)}}
function send(words=[],op='events',extra={}){const p=chain.then(()=>call('step',JSON.stringify({op,words,...extra})).then(accept));chain=p.catch(error);return p}
async function poll(){if(!ready||window.failure)return;if(frame?.busy)await send().catch(error);setTimeout(poll,150)}
// One physical pixel grid per returned Lean window; CSS only determines
// the available logical viewport. Density is quantized to the wire's 480
// units and capped at 2x / ~8 MP to bound frame memory on very large screens.
let viewportReady=false,viewportTarget=null,viewportApplied=null,viewportTask=null,viewportRAF=null,viewportObserver=null,dprWatch=null;
function measureViewport(){
 const r=stage.getBoundingClientRect();
 if(r.width<=0||r.height<=0)return null;
 const raw=window.devicePixelRatio||1;
 const d=Math.max(1/480,Math.round(Math.min(raw,2,Math.sqrt(8000000/(r.width*r.height)))*480)/480);
 return {w:Math.max(1,Math.round(r.width*d)),h:Math.max(1,Math.round(r.height*d)),d};
}
function sameViewport(a,b){return !!a&&!!b&&a.w===b.w&&a.h===b.h&&a.d===b.d;}
function markViewport(usable){
 viewportReady=usable;
 stage.dataset.resizing=String(!usable);
 updateStatus();
}
function refreshViewport(){
 if(fixedCapture||window.failure||frame?.quit)return Promise.resolve();
 const next=measureViewport();
 if(!next)return viewportTask||Promise.resolve();
 viewportTarget=next;
 if(viewportTask)return viewportTask;
 // A new viewport is not a license to send coordinates against the old
 // scene. End an in-flight gesture in order, then resize.
 if(!sameViewport(viewportTarget,viewportApplied)){
  if(ready&&viewportReady){flushMotion();if(pointerId!==null)interruptPointer();}
  markViewport(false);
 }
 viewportTask=(async()=>{
  for(;;){
   const wanted=viewportTarget;
   if(!sameViewport(wanted,viewportApplied)){
    const words=[];
    if(!viewportApplied||wanted.d!==viewportApplied.d)words.push(...E.density(wanted.d));
    if(!viewportApplied||wanted.w!==viewportApplied.w||wanted.h!==viewportApplied.h)words.push(...E.resize(wanted.w,wanted.h));
    const r=await send(words);
    if(r.width!==wanted.w||r.height!==wanted.h)throw Error('Editor returned unexpected viewport bounds');
    if(r.densityPixels!=null&&r.densityPer!=null&&r.densityPixels/r.densityPer!==wanted.d)throw Error('Editor returned unexpected viewport density');
    viewportApplied=wanted;
   }
   // Reconcile the actual stage after the result's DOM updates, even if
   // ResizeObserver coalesced or delayed an intermediate notification.
   const current=measureViewport();
   if(current&&!sameViewport(current,viewportApplied)){
    viewportTarget=current;markViewport(false);continue;
   }
   markViewport(true);
   // Updating Ready/Modified must not silently invalidate the frame.
   // A fixed-width status slot avoids feedback through header wrapping.
   const settled=measureViewport();
   if(!settled||sameViewport(settled,viewportApplied))break;
   viewportTarget=settled;markViewport(false);
  }
  if(frame&&!frame.busy)timing.firstSettledMs??=performance.now()-started;
 })().finally(()=>{viewportTask=null;if(viewportReady&&!sameViewport(measureViewport(),viewportApplied))queueViewport();});
 return viewportTask;
}
function queueViewport(){
 if(fixedCapture||window.failure||frame?.quit)return;
 // Track the latest actual bounds synchronously, including changes
 // during an outstanding worker resize. Never let an existing RAF mask
 // a newer measurement or permit coordinate input against stale bounds.
 const next=measureViewport();
 if(!next)return;
 viewportTarget=next;
 if(!sameViewport(next,viewportApplied)&&viewportReady){
  if(ready){flushMotion();if(pointerId!==null)interruptPointer();}
  markViewport(false);
 }
 if(viewportTask||viewportRAF!==null)return;
 if(sameViewport(next,viewportApplied)&&viewportReady)return;
 viewportRAF=requestAnimationFrame(()=>{viewportRAF=null;refreshViewport().catch(error);});
}
function watchDpr(){
 dprWatch?.removeEventListener('change',watchDpr);
 dprWatch=matchMedia('(resolution: '+(window.devicePixelRatio||1)+'dppx)');
 dprWatch.addEventListener('change',watchDpr,{once:true});queueViewport();
}
async function startViewport(){
 if(fixedCapture){
  if(docName==='fidget-cube')await send(E.resize(1440,1800));
  else if(docName==='programmable-slice')await send(E.resize(1440,1500));
  else if(docName==='nonogram'||docName==='evidence')await send(E.resize(1440,1200));
  else if(docName==='editor-source')await send(E.resize(1440,1500));
  markViewport(true);return;
 }
 viewportObserver=new ResizeObserver(queueViewport);viewportObserver.observe(stage);
 window.addEventListener('resize',queueViewport);
 window.visualViewport?.addEventListener('resize',queueViewport);
 watchDpr();await refreshViewport();
}
function coordinateReady(){
 if(!ready||window.failure||frame?.quit)return false;
 if(fixedCapture)return true;
 const now=measureViewport();
 if(!sameViewport(now,viewportApplied)){queueViewport();return false;}
 return viewportReady&&!viewportTask;
}
function point(e){const r=cv.getBoundingClientRect();return[(e.clientX-r.left)*cv.width/r.width,(e.clientY-r.top)*cv.height/r.height]}
// Preserve every delivered motion sample: Scrub.travel depends on the path,
// not only its endpoint. Batch at paint cadence and maintain event order.
let motionWords=[],motionRAF=null,motionJob=null,pointerId=null,lastClick=null,editorFocused=false;
const heldButtons=new Map();
function scheduleMotion(){
 if(motionRAF!==null||motionJob||!motionWords.length||!ready||window.failure)return;
 motionRAF=requestAnimationFrame(()=>{motionRAF=null;flushMotion();});
}
function flushMotion(){
 if(motionRAF!==null){cancelAnimationFrame(motionRAF);motionRAF=null;}
 if(!motionWords.length||!ready||window.failure)return;
 const words=motionWords;motionWords=[];
 const job=send(words);motionJob=job;
 const settle=()=>{if(motionJob===job){motionJob=null;scheduleMotion();}};
 job.then(settle,settle);
}
function addMotion(e){
 const samples=e.getCoalescedEvents?.()||[];
 for(const sample of samples.length?samples:[e]){
  if(pointerId===sample.pointerId&&lastClick&&Math.hypot(sample.clientX-lastClick.x,sample.clientY-lastClick.y)>=8)lastClick=null;
  motionWords.push(...E.move(...point(sample)));
  if(motionWords.length>=24000)flushMotion();
 }
 scheduleMotion();
}
function cancelPointer(){
 const id=pointerId;pointerId=null;heldButtons.clear();lastClick=null;
 if(id!==null&&cv.hasPointerCapture(id))try{cv.releasePointerCapture(id)}catch{}
}
function setEditorFocus(focused){
 if(!ready||editorFocused===focused)return;
 flushMotion();editorFocused=focused;
 if(!focused)cancelPointer();
 send(E.event(8,+focused));
}
function interruptPointer(){
 if(!ready)return;
 flushMotion();cancelPointer();send(E.event(8,0));editorFocused=false;
 if((document.activeElement===cv||document.activeElement===ime)&&document.hasFocus())setEditorFocus(true);
}
function pressButton(e){
 const now=performance.now(),count=lastClick&&e.button===lastClick.button&&now-lastClick.time<450&&Math.hypot(e.clientX-lastClick.x,e.clientY-lastClick.y)<8?lastClick.count+1:1;
 lastClick={x:e.clientX,y:e.clientY,button:e.button,time:now,count};
 heldButtons.set(e.button,count);
 send(E.press(...point(e),e.button,true,count,E.mods(e)));
}
function releaseButton(e,button){
 const count=heldButtons.get(button);
 if(count===undefined)return;
 send(E.press(...point(e),button,false,count,E.mods(e)));
 heldButtons.delete(button);
}
cv.addEventListener('pointerdown',e=>{
 if(!coordinateReady()||(!e.isPrimary&&pointerId!==e.pointerId)||(pointerId!==null&&pointerId!==e.pointerId))return;
 e.preventDefault();flushMotion();if(document.activeElement!==ime)cv.focus({preventScroll:true});setEditorFocus(true);
 pointerId=e.pointerId;try{cv.setPointerCapture(pointerId)}catch{}
 pressButton(e);
});
cv.addEventListener('pointermove',e=>{
 if(!coordinateReady()||(!e.isPrimary&&pointerId!==e.pointerId)||(pointerId!==null&&pointerId!==e.pointerId))return;
 addMotion(e);
 // Pointer Events represent additional mouse buttons as pointermove
 // (only the first down and last up are pointerdown/pointerup).
 if(pointerId===e.pointerId&&e.pointerType==='mouse'&&e.button>=0){
  const mask=[1,4,2,8,16][e.button];
  if(mask&&Boolean(e.buttons&mask)!==heldButtons.has(e.button)){
   flushMotion();
   if(e.buttons&mask)pressButton(e);else releaseButton(e,e.button);
  }
 }
});
cv.addEventListener('pointerup',e=>{
 if(!coordinateReady()||pointerId!==e.pointerId)return;
 e.preventDefault();flushMotion();
 releaseButton(e,e.button);
 // The final pointerup means no active buttons remain. Recover if the
 // browser omitted an intermediate chord transition.
 if(!e.buttons)for(const button of heldButtons.keys())releaseButton(e,button);
 if(!heldButtons.size){
  pointerId=null;
  if(cv.hasPointerCapture(e.pointerId))try{cv.releasePointerCapture(e.pointerId)}catch{}
  const r=cv.getBoundingClientRect();
  if(e.clientX<r.left||e.clientX>=r.right||e.clientY<r.top||e.clientY>=r.bottom)send(E.event(7));
 }
});
cv.addEventListener('pointercancel',e=>{if(pointerId===e.pointerId)interruptPointer();});
cv.addEventListener('lostpointercapture',e=>{if(pointerId===e.pointerId)interruptPointer();});
cv.addEventListener('pointerleave',e=>{
 if(ready&&e.isPrimary&&pointerId===null){flushMotion();send(E.event(7));}
});
cv.addEventListener('focus',()=>setEditorFocus(true));
cv.addEventListener('blur',e=>{if(e.relatedTarget!==ime)setEditorFocus(false);});
window.addEventListener('blur',()=>setEditorFocus(false));
window.addEventListener('focus',()=>{if(document.activeElement===cv||document.activeElement===ime)setEditorFocus(true);});
cv.addEventListener('contextmenu',e=>e.preventDefault());
cv.addEventListener('wheel',e=>{
 if(!ready)return;e.preventDefault();if(!coordinateReady())return;flushMotion();
 // The core wheel amount is in units of 40 logical pixels.
 const unit=e.deltaMode===1?16:e.deltaMode===2?cv.clientHeight:1;
 send(E.wheel(...point(e),-e.deltaX*unit/40,-e.deltaY*unit/40));
},{passive:false});
cv.addEventListener('keydown',e=>{if(!ready||e.isComposing)return;flushMotion();if(textBackend==='browser'&&(e.ctrlKey||e.metaKey)&&e.key.toLowerCase()==='v')return;const k=E.keyCode(e);if(k){e.preventDefault();const words=[...E.key(k,true,E.mods(e))];if(Array.from(e.key).length===1&&!e.ctrlKey&&!e.metaKey&&!e.altKey)words.push(...E.text(e.key));send(words)}});
cv.addEventListener('paste',e=>{if(!ready||textBackend!=='browser'||!e.clipboardData)return;e.preventDefault();flushMotion();send([...E.key(118,true,2),...E.key(118,false,2)],'pasteText',{text:e.clipboardData.getData('text/plain')});});cv.addEventListener('keyup',e=>{if(ready&&E.keyCode(e)){flushMotion();send(E.key(E.keyCode(e),false,E.mods(e)))}});
// Explicit native keyboard entry for touch/narrow clients. The DOM
// textarea is only an input transport; Lean owns selection and stored text.
if(ime&&typeButton){
 let composing=false;
 const keyPair=k=>[...E.key(k,true,0),...E.key(k,false,0)];
 const clear=()=>{ime.value='';};
 typeButton.onclick=()=>{if(ready&&!window.failure){ime.focus({preventScroll:true});}};
 ime.addEventListener('focus',()=>setEditorFocus(true));
 ime.addEventListener('blur',e=>{composing=false;clear();if(e.relatedTarget!==cv)setEditorFocus(false);});
 ime.addEventListener('keydown',e=>{
  if(!ready||e.isComposing||e.key==='Process')return;
  flushMotion();
  if(textBackend==='browser'&&(e.ctrlKey||e.metaKey)&&e.key.toLowerCase()==='v')return;
  const k=E.keyCode(e);if(!k)return;
  const printable=Array.from(e.key).length===1&&!e.ctrlKey&&!e.metaKey&&!e.altKey;
  if(!printable&&e.key!=='Dead')e.preventDefault();
  send(E.key(k,true,E.mods(e)));
 });
 ime.addEventListener('keyup',e=>{const k=E.keyCode(e);if(ready&&k){flushMotion();send(E.key(k,false,E.mods(e)));}});
 ime.addEventListener('compositionstart',()=>{composing=true;});
 ime.addEventListener('compositionupdate',e=>{if(ready){flushMotion();send(E.preedit(e.data||'',Array.from(e.data||'').length,0));}});
 ime.addEventListener('compositionend',e=>{composing=false;if(ready){flushMotion();send([...E.preedit(''),...E.text(e.data||'')]);}clear();});
 ime.addEventListener('beforeinput',e=>{
  if(!ready||composing||e.isComposing)return;
  flushMotion();
  if(e.inputType==='insertFromPaste'||e.inputType==='insertFromComposition'){if(e.cancelable)e.preventDefault();return;}
  if(e.inputType==='insertText'&&e.data&&e.cancelable){e.preventDefault();send(E.text(e.data));clear();}
  else if(e.inputType==='deleteContentBackward'||e.inputType==='deleteContentForward'||e.inputType==='insertLineBreak'||e.inputType==='insertParagraph'){
   if(e.cancelable)e.preventDefault();
   send(keyPair(e.inputType==='deleteContentBackward'?127:e.inputType==='deleteContentForward'?63272:13));clear();
  }
 });
 ime.addEventListener('input',e=>{
  if(!ready||composing||e.isComposing)return;
  if(!['insertFromComposition','insertCompositionText','insertFromPaste'].includes(e.inputType)&&ime.value){flushMotion();send(E.text(ime.value));}
  clear();
 });
 ime.addEventListener('paste',e=>{
  if(!ready||textBackend!=='browser'||!e.clipboardData)return;
  e.preventDefault();flushMotion();send([...E.key(118,true,2),...E.key(118,false,2)],'pasteText',{text:e.clipboardData.getData('text/plain')});clear();
 });
}
document.querySelector('#export').onclick=async()=>{if(!ready)return;flushMotion();const r=await send([],'export'),a=document.createElement('a');a.href=URL.createObjectURL(new Blob([r.document]));a.download=docName+'.gid';a.click();URL.revokeObjectURL(a.href)};
const leanExport=document.querySelector('#export-lean'),sourceNote=document.querySelector('#source-note');
if(sourceNote)sourceNote.hidden=docName!=='editor-source';
if(leanExport){
 leanExport.hidden=docName!=='editor-source';
 leanExport.onclick=async()=>{
  if(!ready||docName!=='editor-source')return;
  flushMotion();
  const r=await send([],'exportLeanSource'),h=r.bytesHex;
  if(typeof h!=='string'||h.length!==r.byteCount*2||!/^[0-9a-f]*$/.test(h))throw Error('Invalid source byte export');
  const bytes=new Uint8Array(r.byteCount);for(let i=0;i<bytes.length;i++)bytes[i]=parseInt(h.slice(i*2,i*2+2),16);
  const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([bytes],{type:'application/octet-stream'}));
  a.download=r.file.split('/').at(-1)||'source.lean';a.click();URL.revokeObjectURL(a.href);
 };
}
function texts(s,x=0,y=0,out=[]){if(s[0]==='group'||s[0]==='clip')for(const c of s[3])texts(c,x+s[1],y+s[2],out);else if(s[0]==='shape'&&s[1][0]==='text'){const t=s[1];out.push({text:t[6],x:x+t[1],y:y+t[2],size:t[4],font:t[3]})}return out}
window.editor.texts=()=>held?texts(held.scene):[];window.editor.send=send;
window.editor.waitReady=async()=>{for(let i=0;i<(docName==='fidget-cube'||docName==='programmable-slice'||docName==='editor-source'?4500:1800);i++){if(window.failure)throw Error(window.failure);if(ready&&!frame?.busy){timing.firstSettledMs??=performance.now()-started;return;}await new Promise(r=>setTimeout(r,200))}throw Error('editor not ready')};
window.editor.probe=async()=>{
 await window.editor.waitReady();
 const initial=await send([],'export'),before=window.editor.texts(),t=before.find(t=>t.text==='10');
 if(!t)throw Error('literal absent');
 const x=t.x+3,y=t.y-t.size/2,editBegin=performance.now();
 await send([...E.press(x,y,0,true),...E.press(x,y,0,false)]);
 await send([...E.key(97,true,2),...E.key(97,false,2),...E.text('14'),...E.key(13,true,0),...E.key(13,false,0)]);
 await window.editor.waitReady();
 timing.editAndEvalMs=performance.now()-editBegin;
 const after=window.editor.texts(),changed=await send([],'export');
 if(window.editor.harnessPause){window.editor.testStage='after-edit';await new Promise(r=>window.editor.resumeProbe=r);}
 const undoBegin=performance.now();
 await send([...E.key(122,true,2),...E.key(122,false,2)]);
 await window.editor.waitReady();
 timing.undoAndEvalMs=performance.now()-undoBegin;
 const undo=window.editor.texts(),restored=await send([],'export');
 return {timing:window.editor.timing,before:before.map(t=>t.text),after:after.map(t=>t.text),undo:undo.map(t=>t.text),
 initial:initial.document,changed:changed.document,restored:restored.document,dirtyAfter:changed.dirty,dirtyUndo:restored.dirty,
 verified:before.some(t=>t.text.includes('165'))&&after.some(t=>t.text.includes('455'))&&undo.some(t=>t.text.includes('165'))&&changed.document.includes('0x0e00000000000000')&&changed.document!==initial.document&&restored.document===initial.document&&changed.dirty&&!restored.dirty&&(!forward||(frame.slim&&before.some(t=>t.text.trim()==='|>')))};
};


// The current CNC fixture is verified through the actual projected edit
// and typed notebook functions. No second geometry model lives in JS.
const mathProbe=window.editor.probe;
function allShapes(s,x=0,y=0,out=[]){
 if(s[0]==='group'||s[0]==='clip')for(const c of s[3])allShapes(c,x+s[1],y+s[2],out);
 else if(s[0]==='shape')out.push({shape:s[1],x,y});
 return out;
}
function images(){return held?allShapes(held.scene).filter(({shape})=>shape[0]==='raster').map(({shape:s})=>({cols:s[5],rows:s[6],hex:s[7]})):[]}
function sameImage(a,b){return a&&b&&a.cols===b.cols&&a.rows===b.rows&&a.hex===b.hex;}
async function imageEvidence(xs){
 return Promise.all(xs.map(async ({cols,rows,hex})=>{
  const digest=await crypto.subtle.digest('SHA-256',new TextEncoder().encode(hex));
  return {cols,rows,hash:Array.from(new Uint8Array(digest),x=>x.toString(16).padStart(2,'0')).join('')};
 }));
}
function requireCheck(ok,message){if(!ok)throw Error(message);}
function literal(label,value){
 const ts=window.editor.texts(),name=ts.find(t=>t.text===label&&t.y<frame.height);
 requireCheck(name,'label absent: '+label);
 const t=ts.filter(t=>t.text===String(value)&&t.x>=name.x&&Math.abs(t.y-name.y)<2).sort((a,b)=>a.x-b.x)[0];
 requireCheck(t,'numeric literal absent for '+label+': '+value);return t;
}
function paths(n){return window.editor.texts().some(t=>t.text.includes(n+' diagonal passes'));}
async function cncProbe(){
 requireCheck(forward,'CNC verification needs current Wasm profile');
 await window.editor.waitReady();
 requireCheck(frame.slim,'actual CAD view must be Slim');
 const initial=await send([],'export'),before=images();
 requireCheck(before.some(i=>i.cols===96&&i.rows===96),'actual 96×96 stock or fallback image missing');
 requireCheck(before.some(i=>i.cols===36&&i.rows===36),'actual 36×36 top stock image missing');
 requireCheck(window.editor.texts().some(t=>t.text.includes('Pure Lean fallback')),'pure reference backend label missing');
 requireCheck(paths(18),'default 18 diagonal passes not drawn');
 const initialCnc=await send([],'checkCncFixture');
 requireCheck(initialCnc.verified&&initialCnc.paths===18&&initialCnc.pointsPerPass===73,'default typed CNC geometry/program check failed');
 const t=literal('knurl density',5),x=t.x+3,y=t.y-t.size/2,editBegin=performance.now();
 await send([...E.press(x,y,0,true),...E.press(x,y,0,false)]);
 await send([...E.key(97,true,2),...E.key(97,false,2),...E.text('8'),...E.key(13,true,0),...E.key(13,false,0)]);
 await window.editor.waitReady();timing.cncEditAndEvalMs=performance.now()-editBegin;
 literal('knurl density',8);requireCheck(paths(30),'30 actual diagonal passes not drawn');
 const changed=await send([],'export'),dense=images();
 requireCheck(changed.dirty&&changed.document!==initial.document,'CNC edit did not change canonical GID');
 requireCheck(dense.length===before.length&&before.some((im,i)=>!sameImage(im,dense[i])),'actual image bytes did not change');
 requireCheck(before.some(im=>im.cols===96&&im.rows===96&&dense.some(other=>sameImage(im,other))),'independent analytic field image unexpectedly changed');
 const editedCnc=await send([],'checkCncFixture');
 requireCheck(editedCnc.verified&&editedCnc.paths===30&&editedCnc.pointsPerPass===73,'edited typed CNC geometry/program check failed');
 if(window.editor.harnessPause){window.editor.testStage='after-edit';await new Promise(r=>window.editor.resumeProbe=r);}
 const undoBegin=performance.now();
 await send([...E.key(122,true,2),...E.key(122,false,2)]);
 await window.editor.waitReady();timing.cncUndoAndEvalMs=performance.now()-undoBegin;
 literal('knurl density',5);requireCheck(paths(18),'undo did not restore actual 18 passes');
 const restored=await send([],'export'),undo=images();
 requireCheck(!restored.dirty&&restored.document===initial.document,'undo failed exact canonical CNC GID');
 requireCheck(undo.length===before.length&&undo.every((im,i)=>sameImage(im,before[i])),'undo failed exact raster bytes');
 return {verified:true,timing:window.editor.timing,backend:'pure Lean reference fallback',
  initialCnc,editedCnc,initial:initial.document,changed:changed.document,restored:restored.document,
  initialImages:await imageEvidence(before),editedImages:await imageEvidence(dense),undoImages:await imageEvidence(undo),
  dirtyAfter:changed.dirty,dirtyUndo:restored.dirty};
}
async function browserTextProbe(){
 await window.editor.waitReady();
 const checks=await send([],'checkBrowserText');requireCheck(checks.verified,'actual Lean text extern checks failed');
 const initial=await send([],'export'),original='Sum of odd squares',mixed='Aé👩‍💻Z';
 const visible=text=>window.editor.texts().find(t=>t.text===text);
 const heading=visible(original);requireCheck(heading,'editable prose title absent');
 const hit=(t,x)=>send([...E.press(x,t.y-t.size/2,0,true),...E.press(x,t.y-t.size/2,0,false)]);
 const key=(k,mods=0)=>send([...E.key(k,true,mods),...E.key(k,false,mods)]);
 await hit(heading,heading.x+3);await key(97,2); // select actual text field
 const data=new DataTransfer();data.setData('text/plain',mixed);
 cv.dispatchEvent(new ClipboardEvent('paste',{clipboardData:data,bubbles:true,cancelable:true}));
 await chain;await window.editor.waitReady();
 let t=visible(mixed);requireCheck(t,'Unicode clipboard edit was not drawn');
 const pasted=await send([],'export');requireCheck(pasted.dirty&&pasted.document!==initial.document,'Unicode paste did not change GID');
 if(window.editor.harnessPause){window.editor.testStage='browser-text';await new Promise(r=>window.editor.resumeProbe=r);}
 // Actual Canvas metrics → pointer event → Lean's nearest grapheme stop.
 const cs=ProgredBrowserText.carets(t.font==='mono'?1:0,t.size,mixed);
 await hit(t,t.x+cs[3]);await key(63272);await window.editor.waitReady();
 requireCheck(visible('AéZ'),'delete split or missed emoji grapheme');
 await key(127);await window.editor.waitReady();
 requireCheck(visible('AZ'),'backspace split combining grapheme');
 await send(E.text('é'));await window.editor.waitReady();
 requireCheck(visible('AéZ'),'direct scalar event did not edit field');
 await key(127);await window.editor.waitReady();requireCheck(visible('AZ'),'direct scalar backspace failed');
 await key(13,1);await window.editor.waitReady();
 const a=visible('A'),z=visible('Z');requireCheck(a&&z&&z.y>a.y,'hard newline did not create actual Lean text rows');
 if(window.editor.harnessPause){window.editor.testStage='browser-newline';await new Promise(r=>window.editor.resumeProbe=r);}
 let restored=await send([],'export'),undos=0;
 while(restored.document!==initial.document&&undos<8){
  await key(122,2);await window.editor.waitReady();restored=await send([],'export');undos++;
 }
 requireCheck(restored.document===initial.document&&!restored.dirty&&visible(original),'Unicode edit undo did not restore canonical GID');
 return {verified:true,leanChecks:checks,pasteChanged:true,graphemeDelete:true,graphemeBackspace:true,directScalarEvent:true,hardNewline:true,undos};
}
// Optional CI domains. The host consumes the existing Lean scene and sends
// genuine pointer/key events; every semantic check inspects the live GID
// through actual authored Skinny functions compiled in the Lean runtime.
const domainKey=(k,mods=0)=>send([...E.key(k,true,mods),...E.key(k,false,mods)]);
const domainClick=(x,y)=>send([...E.press(x,y,0,true),...E.press(x,y,0,false)]);
async function pauseDomain(stage){if(window.editor.harnessPause){window.editor.testStage=stage;await new Promise(r=>window.editor.resumeProbe=r);}}
function sceneSay(s){return window.editor.texts().map(t=>t.text).join(' ').replace(/\s+/g,' ').includes(s);}
function boxOfPath(s,x,y){
 const xs=[],ys=[];
 for(const seg of s){for(let i=1;i<seg.length;i+=2){xs.push(seg[i]+x);ys.push(seg[i+1]+y);}}
 if(!xs.length)return null;
 return [Math.min(...xs),Math.min(...ys),Math.max(...xs),Math.max(...ys)];
}
function tiles(){
 const colors=new Set([0x355762,0xe3e9e8,0xffffff]);
 return allShapes(held.scene).filter(({shape})=>shape[0]==='fill'&&colors.has(shape[2])).map(({shape,x,y})=>{
  const b=boxOfPath(shape[1],x,y);return b&&{color:shape[2],bounds:b};
 }).filter(t=>t&&t.bounds[2]-t.bounds[0]===30&&t.bounds[3]-t.bounds[1]===30)
 .sort((a,b)=>a.bounds[1]-b.bounds[1]||a.bounds[0]-b.bounds[0]);
}
function board(){
 const t=tiles();requireCheck(t.length===49,'actual 7×7 tile shapes missing: '+t.length);
 for(let r=0;r<7;r++)for(let c=0;c<7;c++){
  const b=t[r*7+c].bounds;
  requireCheck(b[0]===t[0].bounds[0]+33*c&&b[1]===t[0].bounds[1]+33*r,'tile geometry is not contiguous 7×7 board');
 }
 return t;
}
async function exactUndo(initial,max=4){
 let restored=await send([],'export'),undos=0;
 while(restored.document!==initial.document&&undos<max){await domainKey(122,2);await window.editor.waitReady();restored=await send([],'export');undos++;}
 requireCheck(restored.document===initial.document&&!restored.dirty,'domain undo did not restore exact clean GID');
 return {restored,undos};
}
async function nonogramProbe(){
 await window.editor.waitReady();requireCheck(frame.slim,'nonogram not in Slim');
 const initial=await send([],'export'),before=board(),check=await send([],'checkNonogramFixture');
 requireCheck(check.verified&&check.a1===1&&check.complete===1&&check.contradictions===0,'default nonogram constraints');
 requireCheck(sceneSay('Complete lines: 1 / 14')&&sceneSay('Contradictions: 0'),'initial constraint captions missing');
 requireCheck(before[0].color===0x355762,'A1 is not filled in actual scene');
 const b=before[0].bounds;requireCheck(b[0]>=0&&b[1]>=0&&b[2]<frame.width&&b[3]<frame.height,'A1 is outside visible canvas');
 const t=performance.now();await domainClick((b[0]+b[2])/2,(b[1]+b[3])/2);await window.editor.waitReady();timing.domainEditMs=performance.now()-t;
 const changed=await send([],'export'),after=board(),edited=await send([],'checkNonogramFixture');
 requireCheck(changed.dirty&&changed.document!==initial.document&&edited.verified&&edited.a1===2&&edited.complete===0&&edited.contradictions===1,'graphic choice did not edit actual A1 and constraints');
 requireCheck(after[0].color===0xe3e9e8&&after.slice(1).every((v,i)=>v.color===before[i+1].color),'unexpected tile colors after A1 choice');
 requireCheck(sceneSay('Complete lines: 0 / 14')&&sceneSay('Contradictions: 1'),'edited constraint captions missing');
 await pauseDomain('after-edit');
 const {restored,undos}=await exactUndo(initial),recheck=await send([],'checkNonogramFixture'),undo=board();
 requireCheck(undos===1&&JSON.stringify(recheck)===JSON.stringify(check)&&undo.every((v,i)=>v.color===before[i].color),'choice undo mismatch');
 // Exercise alternate projection without mutating graph. A raw/Plain
 // form has no computed board; Slim restores it.
 await domainKey(50,2);await window.editor.waitReady();
 requireCheck(!frame.slim&&tiles().length===0,'Plain did not remove graphical board');
 const plain=await send([],'export');requireCheck(plain.document===initial.document&&!plain.dirty,'projection switch changed graph');
 await pauseDomain('domain-plain');
 await domainKey(56,2);await window.editor.waitReady();
 requireCheck(frame.slim&&board().every((v,i)=>v.color===before[i].color),'Slim did not restore projected board');
 const final=await send([],'export');requireCheck(final.document===initial.document&&!final.dirty,'restored projection changed graph');
 return {verified:true,domain:'nonogram',timing:window.editor.timing,initial:initial.document,changed:changed.document,restored:restored.document,dirtyAfter:changed.dirty,dirtyUndo:restored.dirty,initialCheck:check,editedCheck:edited,undoCheck:recheck,undos,alternateProjectionVerified:true};
}
function challengeEdges(){
 return allShapes(held.scene).filter(({shape})=>shape[0]==='stroke'&&shape[3]===0xad6445).map(({shape})=>{
  const p=shape[1];if(p.length!==2||p[0][0]!=='M'||p[1][0]!=='L')return null;
  return [p[1][1]-p[0][1],p[1][2]-p[0][2]];
 }).filter(v=>v&&Math.abs(v[0])>100);
}
async function evidenceProbe(){
 await window.editor.waitReady();requireCheck(frame.slim,'evidence not in Slim');
 const initial=await send([],'export'),check=await send([],'checkEvidenceFixture'),edges=challengeEdges();
 const E3='0f3e056a6dded301a73477238feb8d44',E4='c95d68f3c3a1cde6ada19c0548aa6bd1';
 const initialLinks=[1,1,0,0,0,1,2,0,0,0,1,1],editedLinks=[1,1,0,0,0,1,0,2,0,0,1,1];
 requireCheck(check.verified&&check.supports===5&&check.challenges===1&&check.unresolved===0&&check.challengeIds.join('')===E3&&JSON.stringify(check.relationships)===JSON.stringify(initialLinks)&&edges.length===1,'default authored relationships or rendered challenge edge');
 const ts=window.editor.texts(),refs=ts.filter(t=>t.text.trim()==='E3'&&ts.some(h=>h.text.trim()==='Challenges'&&h.x<t.x&&Math.abs(t.y-h.y)<2));
 requireCheck(refs.length===1,'unique actual E3 challenge reference absent');
 const r=refs[0],start=performance.now();await domainClick(r.x+3,r.y-r.size/2);await domainKey(127);await window.editor.waitReady();
 const removed=await send([],'checkEvidenceFixture');requireCheck(removed.verified&&removed.supports===5&&removed.challenges===0&&removed.unresolved===0&&removed.challengeIds.length===0&&challengeEdges().length===0,'actual deletion did not remove challenge relation');
 await pauseDomain('domain-delete');
 await send([...E.text('E4'),...E.key(13,true,0),...E.key(13,false,0)]);await window.editor.waitReady();timing.domainEditMs=performance.now()-start;
 const changed=await send([],'export'),edited=await send([],'checkEvidenceFixture'),newEdges=challengeEdges();
 requireCheck(changed.dirty&&changed.document!==initial.document&&edited.verified&&edited.challengeIds.join('')===E4&&JSON.stringify(edited.relationships)===JSON.stringify(editedLinks)&&edited.supports===5&&edited.challenges===1&&edited.unresolved===0,'real E4 reference replacement not reflected in graph');
 requireCheck(newEdges.length===1&&JSON.stringify(newEdges)!==JSON.stringify(edges),'actual rendered challenge edge did not move');
 await pauseDomain('after-edit');
 const {restored,undos}=await exactUndo(initial),recheck=await send([],'checkEvidenceFixture');
 requireCheck(JSON.stringify(recheck)===JSON.stringify(check)&&JSON.stringify(challengeEdges())===JSON.stringify(edges),'identity/edge undo mismatch');
 return {verified:true,domain:'evidence',timing:window.editor.timing,initial:initial.document,changed:changed.document,restored:restored.document,dirtyAfter:changed.dirty,dirtyUndo:restored.dirty,initialCheck:check,removedCheck:removed,editedCheck:edited,undoCheck:recheck,initialEdges:edges,editedEdges:newEdges,undos};
}
async function sliceProbe(){
 await window.editor.waitReady();requireCheck(frame.slim,'slice not in Slim');
 const initial=await send([],'export'),check=await send([],'checkSliceFixture'),before=images();
 requireCheck(check.verified&&check.defaultSpacing&&before.some(i=>i.cols===80&&i.rows===80),'default typed layer or deposit image absent');
 requireCheck(sceneSay('2 contours · '+check.hatch+' hatch paths'),'actual selected layer hatch label missing');
 const t=literal('hatch spacing · mm',1.2),start=performance.now();
 await domainClick(t.x+3,t.y-t.size/2);
 await send([...E.key(97,true,2),...E.key(97,false,2),...E.text('2.4'),...E.key(13,true,0),...E.key(13,false,0)]);
 await window.editor.waitReady();timing.domainEditMs=performance.now()-start;
 literal('hatch spacing · mm',2.4);
 const changed=await send([],'export'),edited=await send([],'checkSliceFixture'),after=images();
 requireCheck(changed.dirty&&changed.document!==initial.document&&edited.verified&&edited.wideSpacing&&edited.hatch<check.hatch,'actual authored hatch spacing edit did not reduce paths');
 requireCheck(sceneSay('2 contours · '+edited.hatch+' hatch paths'),'edited hatch label missing');
 requireCheck(after.length===before.length&&before.some((im,i)=>im.cols===80&&im.rows===80&&!sameImage(im,after[i])),'actual ideal-deposit raster did not change');
 await pauseDomain('after-edit');
 const {restored,undos}=await exactUndo(initial),recheck=await send([],'checkSliceFixture'),undo=images();
 requireCheck(JSON.stringify(recheck)===JSON.stringify(check)&&undo.length===before.length&&undo.every((im,i)=>sameImage(im,before[i])),'typed slice or raster undo mismatch');
 return {verified:true,domain:'programmable-slice',timing:window.editor.timing,initial:initial.document,changed:changed.document,restored:restored.document,dirtyAfter:changed.dirty,dirtyUndo:restored.dirty,initialCheck:check,editedCheck:edited,undoCheck:recheck,initialImages:await imageEvidence(before),editedImages:await imageEvidence(after),undoImages:await imageEvidence(undo),undos};
}
async function sourceProbe(){
 await window.editor.waitReady();requireCheck(frame.slim,'source snapshot not in Slim');
 const initial=await send([],'export'),check=await send([],'checkSourceFixture');
 requireCheck(check.verified&&check.initialFoldCount===25&&check.closedCount===25&&check.firstClosed&&check.theoremPartitions===4&&check.proofClosedCount===0&&!check.firstProofClosed&&!check.proofChecked,'actual native initial source folds, theorem partitions or imported data invalid');
 const visible=()=>window.editor.texts().filter(t=>t.x>=0&&t.y>=0&&t.x<frame.width&&t.y<frame.height);
 const firstHeading=visible().find(t=>t.text.trim()==='Module imports');requireCheck(firstHeading,'module imports heading absent');
 requireCheck(visible().some(t=>t.font==='mono'&&t.text==='import')&&visible().some(t=>t.font==='mono'&&t.text==='Progred.CAD'),'monospaced actual source projection absent');
 requireCheck(!visible().some(t=>t.text.includes('Lean.Parser.Module.header')),'syntax tree should start folded');
 // Actual laid-out source tokens and caption, not a DOM or heading-name match.
 // The proof body is a subordinate presentation region, not a proof-check status.
 function theoremHierarchy(open=true){
  const ts=visible(),name=ts.find(t=>t.font==='mono'&&t.text.trim()==='mapPaths_rows');
  requireCheck(name,'actual mapPaths_rows statement token absent');
  const keyword=ts.find(t=>t.font==='mono'&&t.text.trim()==='theorem'&&Math.abs(t.y-name.y)<2&&t.x<name.x);
  requireCheck(keyword,'native theorem statement keyword absent');
  const nextY=Math.min(...ts.filter(t=>t.font==='mono'&&t.text.trim()==='theorem'&&t.y>name.y+2).map(t=>t.y));
  const caption=ts.filter(t=>t.font==='sans'&&t.text.trim()==='Proof body'&&t.y>name.y&&t.y<nextY).sort((a,b)=>a.y-b.y)[0];
  requireCheck(caption&&caption.x>keyword.x,'actual subordinate proof-body caption absent or not indented');
  const binder=ts.filter(t=>t.font==='mono'&&t.text.trim()==='rows'&&t.y>name.y&&t.y<caption.y).sort((a,b)=>a.y-b.y)[0];
  const conclusion=binder&&ts.find(t=>t.font==='mono'&&t.text.trim()===':'&&t.y>binder.y&&t.y<caption.y);
  requireCheck(binder&&conclusion&&binder.x>keyword.x&&conclusion.x>keyword.x,'ordered binder/conclusion hierarchy not actually laid out');
  const arrow=ts.filter(t=>t.text.trim()===(open?'▾':'▸')&&Math.abs(t.y-caption.y)<2&&t.x<caption.x).sort((a,b)=>b.x-a.x)[0];
  requireCheck(arrow,'real proof disclosure control absent');
  const assignment=ts.filter(t=>t.font==='mono'&&t.text.trim()===':='&&t.y>caption.y&&t.y<nextY).sort((a,b)=>a.y-b.y)[0];
  requireCheck(open?assignment&&assignment.x>keyword.x:!assignment,'actual proof body did not follow disclosure');
  return {verified:true,name:'mapPaths_rows',statementY:name.y,binderY:binder.y,conclusionY:conclusion.y,captionY:caption.y,proofY:assignment?.y??null,indent:caption.x-keyword.x,arrowX:arrow.x,arrowY:arrow.y,arrowSize:arrow.size,open};
 }
 const initialHierarchy=theoremHierarchy();
 const firstSection=()=>visible().filter(t=>t.text.trim()==='Syntax tree / editable source'&&t.y>firstHeading.y).sort((a,b)=>a.y-b.y)[0];
 async function disclosure(glyph){
  const title=firstSection();requireCheck(title,'first syntax disclosure title absent');
  const arrows=visible().filter(t=>t.text.trim()===glyph&&Math.abs(t.y-title.y)<2&&t.x<title.x).sort((a,b)=>b.x-a.x);
  requireCheck(arrows.length>0,'actual source disclosure glyph absent: '+glyph);
  const a=arrows[0];await domainClick(a.x+3,a.y-a.size/2);await window.editor.waitReady();
 }
 const sameBytes=r=>r.verified&&r.bytesHex===check.bytesHex&&r.blocks===check.blocks&&r.theoremPartitions===check.theoremPartitions&&r.importReferences===check.importReferences&&!r.proofChecked;
 // Proof controls use the actual owner's occurrence, not a cosmetic DOM toggle.
 await domainClick(initialHierarchy.arrowX+3,initialHierarchy.arrowY-initialHierarchy.arrowSize/2);await window.editor.waitReady();
 const proofClosed=await send([],'checkSourceFixture');
 requireCheck(sameBytes(proofClosed)&&proofClosed.proofClosedCount===1&&proofClosed.firstProofClosed&&proofClosed.firstProofSelected,'real proof disclosure did not fold/select the theorem owner');
 const collapsedHierarchy=theoremHierarchy(false);
 await pauseDomain('proof-collapsed');
 await domainKey(122,2);await window.editor.waitReady();
 const noUndo=await send([],'checkSourceFixture'),afterFoldUndo=await send([],'export');
 requireCheck(sameBytes(noUndo)&&noUndo.firstProofClosed&&afterFoldUndo.document===initial.document&&!afterFoldUndo.dirty,'a reading fold consumed document undo or changed bytes');
 await domainKey(63233,2);await window.editor.waitReady();
 const keyOpen=await send([],'checkSourceFixture');
 requireCheck(sameBytes(keyOpen)&&keyOpen.proofClosedCount===0&&!keyOpen.firstProofClosed,'Ctrl-Down did not reopen actual proof');
 theoremHierarchy();
 await domainKey(63232,2);await window.editor.waitReady();
 const keyClosed=await send([],'checkSourceFixture');
 requireCheck(sameBytes(keyClosed)&&keyClosed.proofClosedCount===1&&keyClosed.firstProofClosed,'Ctrl-Up did not fold actual proof');
 const closedAgain=theoremHierarchy(false);
 await domainClick(closedAgain.arrowX+3,closedAgain.arrowY-closedAgain.arrowSize/2);await window.editor.waitReady();
 const pointerOpen=await send([],'checkSourceFixture');
 requireCheck(sameBytes(pointerOpen)&&pointerOpen.proofClosedCount===0&&!pointerOpen.firstProofClosed,'pointer did not reopen actual proof');
 theoremHierarchy();
 await disclosure('▸');
 const opened=await send([],'checkSourceFixture');
 requireCheck(sameBytes(opened)&&!opened.firstClosed&&opened.closedCount===24,'real disclosure did not expand actual syntax or changed bytes');
 requireCheck(visible().some(t=>t.text.includes('Lean.Parser.Module.header')),'expanded parsed header node not drawn');
 await pauseDomain('source-expanded');
 await disclosure('▾');
 const refold=await send([],'checkSourceFixture');
 requireCheck(sameBytes(refold)&&refold.firstClosed&&refold.closedCount===25,'native syntax did not refold');
 const refoldedHierarchy=theoremHierarchy();
 // Actual stored same-module import link, not matching source tokens.
 const ts=visible(),refs=ts.filter(t=>t.text.trim()==='abbrev Rows'&&ts.some(h=>h.text.trim()==='Uses at import:'&&h.x<t.x&&Math.abs(h.y-t.y)<2));
 requireCheck(refs.length>0,'visible import-time Rows reference absent');
 const r=refs[0],rowsId='9f322d32f814e98249d2a9c8fbc132ee';
 await domainClick(r.x+3,r.y-r.size/2);await window.editor.waitReady();
 const selected=await send([],'checkSourceFixture');
 requireCheck(sameBytes(selected)&&selected.selectedCell===rowsId,'actual reference was not selected by identity');
 await domainKey(103,2);await window.editor.waitReady();
 const focused=await send([],'checkSourceFixture');
 requireCheck(sameBytes(focused)&&focused.focusCell===rowsId&&focused.trailCount>selected.trailCount,'Ctrl+G did not navigate to imported definition');
 requireCheck(visible().some(t=>t.font==='mono'&&t.text==='Rows'),'focused real source not drawn');
 await pauseDomain('source-focused');
 await domainKey(91,2);await window.editor.waitReady();
 const back=await send([],'checkSourceFixture'),restored=await send([],'export');
 requireCheck(sameBytes(back)&&back.proofClosedCount===0&&back.focusCell===selected.focusCell&&back.selectedCell===selected.selectedCell&&back.trailCount===selected.trailCount,'Go Back did not restore selection');
 requireCheck(restored.document===initial.document&&!initial.dirty&&!restored.dirty,'browsing altered canonical source graph');
 return {verified:true,domain:'editor-source',browsingOnly:true,timing:window.editor.timing,initial:initial.document,restored:restored.document,dirtyAfter:false,dirtyUndo:restored.dirty,sourceHex:check.bytesHex,sourceBytes:check.byteCount,sourceBlocks:check.blocks,theoremPartitions:check.theoremPartitions,referenceBlocks:check.referenceBlocks,importReferences:check.importReferences,proofChecked:false,theoremHierarchy:{...initialHierarchy,refolded:refoldedHierarchy.verified,disclosureVerified:collapsedHierarchy.verified&&closedAgain.verified&&!collapsedHierarchy.open&&!closedAgain.open},expanded:!opened.firstClosed,refolded:refold.firstClosed,navigatedCell:focused.focusCell,backSelection:back.selectedCell};
}
// Exercise actual owner/worker scene frames and structured input, not a
// synchronous numerical diagnostic. The reference check runs only settled.
async function progressiveProbe(){
 await window.editor.waitReady();
 const events=[];
 progressObserver=r=>events.push({at:performance.now(),items:r.progressive||[],busy:r.busy});
 const edit=async(old,next)=>{
  const t=literal('size · mm',old),x=t.x+3,y=t.y-t.size/2,start=performance.now();
  await send([...E.press(x,y,0,true),...E.press(x,y,0,false)]);
  await send([...E.key(97,true,2),...E.key(97,false,2),...E.text(String(next)),...E.key(13,true,0),...E.key(13,false,0)]);
  return {start,ack:performance.now()-start};
 };
 const undo=async()=>{
  const start=performance.now();
  await send([...E.key(122,true,2),...E.key(122,false,2)]);
  return performance.now()-start;
 };
 const firstPartial=async()=>{
  const deadline=performance.now()+120000;
  while(performance.now()<deadline){
   const p=(frame?.progressive||[])[0];
   if(p){
    requireCheck([144,576,2304].includes(p.samples)&&p.total===9216&&frame.busy,'bad actual partial metadata');
    requireCheck(window.editor.texts().some(t=>t.text.includes('Progressive')),'partial label not drawn');
    return {...p,at:performance.now()};
   }
   if(!frame?.busy)throw Error('No actual progressive frame');
   await new Promise(r=>setTimeout(r,30));
  }
  throw Error('First partial timeout');
 };
 const exact=async()=>{
  const r=await send([],'checkProgressiveReference');
  requireCheck(JSON.stringify(r.deferredDisplayOrder)===JSON.stringify(['analytic field view','machined cube preview','knurl passes preview','CAM preview']),'actual display schedule differs');
  requireCheck(images().some(im=>im.cols===96&&im.rows===96&&im.hex===r.rgba),'actual final analytic bytes differ');
  requireCheck(!(frame.progressive||[]).length&&!window.editor.texts().some(t=>t.text.includes('Progressive')),'final still provisional');
  return r;
 };
 try{
  const initial=await send([],'export'),reference=await exact();
  const b=await edit(30,36),first=await firstPartial();
  if(window.editor.harnessPause){window.editor.testStage='after-edit';await new Promise(r=>window.editor.resumeProbe=r);}
  await window.editor.waitReady();
  const settled=performance.now()-b.start,changed=await send([],'export'),other=await exact();
  requireCheck(changed.document!==initial.document&&other.rgba!==reference.rgba,'completed edit did not change geometry');
  await undo();await window.editor.waitReady();
  requireCheck((await send([],'export')).document===initial.document,'undo did not restore size');
  const c=await edit(30,34),obsolete=await firstPartial();
  requireCheck(obsolete.generation>first.generation,'generation not advanced');
  const undoAck=await undo(),cut=events.length;
  requireCheck((frame.progressive||[]).every(p=>p.generation>obsolete.generation),'old frame survived undo event');
  await window.editor.waitReady();
  const restored=await send([],'export'),final=await exact();
  requireCheck(events.slice(cut).every(e=>e.items.every(p=>p.generation>obsolete.generation)),'obsolete frame published after undo');
  requireCheck(restored.document===initial.document&&final.rgba===reference.rgba&&final.gcode===reference.gcode,
    'rapid undo exact GID/raster/typed G-code mismatch');
  const last=new Map();
  for(const e of events)for(const p of e.items){
   requireCheck(p.samples>=(last.get(p.generation)||0),'progress regressed in same generation');
   last.set(p.generation,p.samples);
  }
  requireCheck(b.ack<5000&&undoAck<5000,'input blocked on renderer');
  return {verified:true,actualProgressive:true,exactFinalRaster:true,exactGidUndo:true,exactTypedGcode:true,
    deferredDisplayOrder:reference.deferredDisplayOrder,
    inputAckMs:b.ack,firstPartialMs:first.at-b.start,firstSamples:first.samples,settledMs:settled,
    rapidInputAckMs:c.ack,rapidUndoAckMs:undoAck,obsoleteGeneration:obsolete.generation,
    observedStages:events.filter(e=>e.items.length).map(e=>e.items)};
 }finally{progressObserver=null;}
}
window.editor.probe=async()=>{
 if(typeof qp!=='undefined'&&qp.get('stockProduction')==='1'&&docName==='fidget-cube'){
  const {stockProductionProbe}=await import('./stock-production-probe.mjs');
  return stockProductionProbe({send,images,imageEvidence,literal,E,requireCheck,waitReady:()=>window.editor.waitReady(),
    observe:f=>{progressObserver=f},timing:()=>({...timing}),textBackend});
 }
 if(typeof qp!=='undefined'&&qp.get('progressive')==='1'&&docName==='fidget-cube'){
  const result=await progressiveProbe();result.textBackend=textBackend;return result;
 }
 const domainProbes={nonogram:nonogramProbe,evidence:evidenceProbe,'programmable-slice':sliceProbe,'editor-source':sourceProbe};
 const result=await (domainProbes[docName]?domainProbes[docName]():docName==='fidget-cube'?cncProbe():mathProbe());
 result.textBackend=textBackend;
 if(textBackend==='browser'&&docName==='odd-squares'){
  result.browserText=await browserTextProbe();result.verified=result.verified&&result.browserText.verified;
 }
 return result;
};
