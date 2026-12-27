import {applyPacket,draw} from './scene.mjs';import * as E from './events.mjs';import './text-assets.js';
const cv=document.querySelector('#cv'),status=document.querySelector('#status'),overlay=document.querySelector('#overlay'),qp=new URLSearchParams(location.search),aot=qp.has('aot');
const forward=qp.get('forward')==='1';
const textBackend=qp.get('text')==='browser'?'browser':'fallback';
const docName=forward&&qp.get('document')==='fidget-cube'?'fidget-cube':'odd-squares';
const documentSelect=document.querySelector('#document');
if(documentSelect){documentSelect.hidden=!forward;documentSelect.value=docName;documentSelect.onchange=()=>{qp.set('document',documentSelect.value);location.search=qp.toString();};}
const started=performance.now(),timing={};const worker=new Worker('/browser-spike/worker.js?assetBase='+encodeURIComponent(qp.get('assetBase')||(aot?'/aot-spike/app':'/aot-spike/fixed-shell'))+'&bundle='+encodeURIComponent((aot?'/browser-spike/library-aot.tar.gz':'/browser-spike/library-editor.tar.gz'))+(aot?'&aot=1':'')+'&text='+textBackend);
const header='module\npublic meta import HostBootstrap\n';let held=null,frame=null,seq=0,ready=false,active=null,chain=Promise.resolve();
window.editor={get timing(){return {...timing}},get ready(){return ready},get held(){return held},get frame(){return frame},get failed(){return window.failure||null}};
const error=e=>{window.failure=String(e);status.textContent='Failed';overlay.hidden=false;overlay.textContent=String(e);console.error(e)};
worker.onerror=e=>error(e.message);
worker.onmessage=({data:m})=>{switch(m.type){
case 'ready':if(m.textBackend!==textBackend){error('Worker text backend mismatch');worker.terminate();break;}document.querySelector('header em').textContent=textBackend==='browser'?'experimental Wasm · browser-native text':'experimental Wasm · unshaped text metrics';timing.runtimeReadyMs=performance.now()-started;boot();break;
case 'progress':status.textContent=(m.data||'').slice(0,140);break;
case 'result':if(active){const a=active;active=null;const errs=(m.diagnostics||[]).filter(d=>d.severity==='error');if(!m.success||errs.length){a.reject(Error(JSON.stringify(errs.length?errs:m)));break;}let result=m.packets?.at(-1);for(const d of m.diagnostics||[]){const v=d.data||'',i=v.indexOf('@@PROGRED@@');if(i>=0)try{result=JSON.parse(v.slice(i+11).trim())}catch(e){}}if(!result)a.reject(Error('No Lean editor packet: '+JSON.stringify(m).slice(0,1500)));else a.resolve(result)}break;
case 'error':error(m.data);break;
}};
function call(op,arg){return new Promise((resolve,reject)=>{if(active)return reject(Error('overlapping calls'));active={resolve,reject};worker.postMessage({id:++seq,op,arg,code:header+`#eval ProgredHost.${op} ${JSON.stringify(arg)}`,path:'wasm-editor.lean'});});}
function accept(r){if(r.packet){held=applyPacket(held,r.packet);if(cv.width!==r.width||cv.height!==r.height){cv.width=r.width;cv.height=r.height;cv.style.width='min(100vw,'+r.width+'px)';}draw(cv,held,textBackend);frame=r;if(!r.busy)timing.firstSettledMs??=performance.now()-started;status.textContent=r.busy?'Evaluating…':r.dirty?'Modified':'Ready';overlay.hidden=true;}return r}
async function boot(){try{
 const response=await fetch('/project/examples/'+docName+'.gid');
 if(!response.ok)throw Error('Example load failed: '+response.status);
 const src=await response.text();
 if(textBackend==='browser'){
  const assets=await ProgredTextAssets.raw(qp.get('assetBase')||'/aot-spike/app');
  await import(assets.core);await ProgredBrowserText.loadFonts(assets.fonts);
 }else await document.fonts.ready;
 accept(await call('start',src));ready=true;timing.firstFrameMs=performance.now()-started;
 if(docName==='fidget-cube')await send(E.resize(1440,1800));
 cv.focus();setTimeout(poll,150)
}catch(e){error(e)}}
function send(words=[],op='events',extra={}){const p=chain.then(()=>call('step',JSON.stringify({op,words,...extra})).then(accept));chain=p.catch(error);return p}
async function poll(){if(!ready||window.failure)return;if(frame?.busy)await send().catch(error);setTimeout(poll,150)}
function point(e){const r=cv.getBoundingClientRect();return[(e.clientX-r.left)*cv.width/r.width,(e.clientY-r.top)*cv.height/r.height]}
cv.addEventListener('pointerdown',e=>{if(ready){cv.focus();send(E.press(...point(e),e.button,true,e.detail||1,E.mods(e)))}});cv.addEventListener('pointerup',e=>{if(ready)send(E.press(...point(e),e.button,false,e.detail||1,E.mods(e)))});cv.addEventListener('wheel',e=>{if(ready){e.preventDefault();send(E.wheel(...point(e),-e.deltaX,-e.deltaY))}},{passive:false});
cv.addEventListener('keydown',e=>{if(!ready||e.isComposing)return;if(textBackend==='browser'&&(e.ctrlKey||e.metaKey)&&e.key.toLowerCase()==='v')return;const k=E.keyCode(e);if(k){e.preventDefault();const words=[...E.key(k,true,E.mods(e))];if(Array.from(e.key).length===1&&!e.ctrlKey&&!e.metaKey&&!e.altKey)words.push(...E.text(e.key));send(words)}});
cv.addEventListener('paste',e=>{if(!ready||textBackend!=='browser'||!e.clipboardData)return;e.preventDefault();send([...E.key(118,true,2),...E.key(118,false,2)],'pasteText',{text:e.clipboardData.getData('text/plain')});});cv.addEventListener('keyup',e=>{if(ready&&E.keyCode(e))send(E.key(E.keyCode(e),false,E.mods(e)))});
document.querySelector('#export').onclick=async()=>{if(!ready)return;const r=await send([],'export'),a=document.createElement('a');a.href=URL.createObjectURL(new Blob([r.document]));a.download=docName+'.gid';a.click();URL.revokeObjectURL(a.href)};
function texts(s,x=0,y=0,out=[]){if(s[0]==='group'||s[0]==='clip')for(const c of s[3])texts(c,x+s[1],y+s[2],out);else if(s[0]==='shape'&&s[1][0]==='text'){const t=s[1];out.push({text:t[6],x:x+t[1],y:y+t[2],size:t[4],font:t[3]})}return out}
window.editor.texts=()=>held?texts(held.scene):[];window.editor.send=send;
window.editor.waitReady=async()=>{for(let i=0;i<(docName==='fidget-cube'?4500:1800);i++){if(window.failure)throw Error(window.failure);if(ready&&!frame?.busy){timing.firstSettledMs??=performance.now()-started;return;}await new Promise(r=>setTimeout(r,200))}throw Error('editor not ready')};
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
window.editor.probe=async()=>{
 const result=await (docName==='fidget-cube'?cncProbe():mathProbe());
 result.textBackend=textBackend;
 if(textBackend==='browser'&&docName!=='fidget-cube'){
  result.browserText=await browserTextProbe();result.verified=result.verified&&result.browserText.verified;
 }
 return result;
};
