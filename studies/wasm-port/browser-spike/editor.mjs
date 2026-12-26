import {applyPacket,draw} from './scene.mjs';import * as E from './events.mjs';
const cv=document.querySelector('#cv'),status=document.querySelector('#status'),overlay=document.querySelector('#overlay'),qp=new URLSearchParams(location.search),aot=qp.has('aot');
const started=performance.now(),timing={};const worker=new Worker('/browser-spike/worker.js?assetBase='+encodeURIComponent(qp.get('assetBase')||(aot?'/aot-spike/app':'/aot-spike/fixed-shell'))+'&bundle='+encodeURIComponent((aot?'/browser-spike/library-aot.tar.gz':'/browser-spike/library-editor.tar.gz'))+(aot?'&aot=1':''));
const header='module\npublic meta import HostBootstrap\n';let held=null,frame=null,seq=0,ready=false,active=null,chain=Promise.resolve();
window.editor={get timing(){return {...timing}},get ready(){return ready},get held(){return held},get frame(){return frame},get failed(){return window.failure||null}};
const error=e=>{window.failure=String(e);status.textContent='Failed';overlay.hidden=false;overlay.textContent=String(e);console.error(e)};
worker.onerror=e=>error(e.message);
worker.onmessage=({data:m})=>{switch(m.type){
case 'ready':timing.runtimeReadyMs=performance.now()-started;boot();break;
case 'progress':status.textContent=(m.data||'').slice(0,140);break;
case 'result':if(active){const a=active;active=null;const errs=(m.diagnostics||[]).filter(d=>d.severity==='error');if(!m.success||errs.length){a.reject(Error(JSON.stringify(errs.length?errs:m)));break;}let result=m.packets?.at(-1);for(const d of m.diagnostics||[]){const v=d.data||'',i=v.indexOf('@@PROGRED@@');if(i>=0)try{result=JSON.parse(v.slice(i+11).trim())}catch(e){}}if(!result)a.reject(Error('No Lean editor packet: '+JSON.stringify(m).slice(0,1500)));else a.resolve(result)}break;
case 'error':error(m.data);break;
}};
function call(op,arg){return new Promise((resolve,reject)=>{if(active)return reject(Error('overlapping calls'));active={resolve,reject};worker.postMessage({id:++seq,op,arg,code:header+`#eval ProgredHost.${op} ${JSON.stringify(arg)}`,path:'wasm-editor.lean'});});}
function accept(r){if(r.packet){held=applyPacket(held,r.packet);draw(cv,held);frame=r;if(!r.busy)timing.firstSettledMs??=performance.now()-started;status.textContent=r.busy?'Evaluating…':r.dirty?'Modified':'Ready';overlay.hidden=true;}return r}
async function boot(){try{const src=await(await fetch('/project/examples/odd-squares.gid')).text();await document.fonts.ready;accept(await call('start',src));ready=true;timing.firstFrameMs=performance.now()-started;cv.focus();setTimeout(poll,150)}catch(e){error(e)}}
function send(words=[],op='events'){const p=chain.then(()=>call('step',JSON.stringify({op,words})).then(accept));chain=p.catch(error);return p}
async function poll(){if(!ready||window.failure)return;if(frame?.busy)await send().catch(error);setTimeout(poll,150)}
function point(e){const r=cv.getBoundingClientRect();return[(e.clientX-r.left)*cv.width/r.width,(e.clientY-r.top)*cv.height/r.height]}
cv.addEventListener('pointerdown',e=>{if(ready){cv.focus();send(E.press(...point(e),e.button,true,e.detail||1,E.mods(e)))}});cv.addEventListener('pointerup',e=>{if(ready)send(E.press(...point(e),e.button,false,e.detail||1,E.mods(e)))});cv.addEventListener('wheel',e=>{if(ready){e.preventDefault();send(E.wheel(...point(e),-e.deltaX,-e.deltaY))}},{passive:false});
cv.addEventListener('keydown',e=>{if(!ready)return;const k=E.keyCode(e);if(k){e.preventDefault();const words=[...E.key(k,true,E.mods(e))];if(e.key.length===1&&!e.ctrlKey&&!e.metaKey&&!e.altKey)words.push(...E.text(e.key));send(words)}});cv.addEventListener('keyup',e=>{if(ready&&E.keyCode(e))send(E.key(E.keyCode(e),false,E.mods(e)))});
document.querySelector('#export').onclick=async()=>{if(!ready)return;const r=await send([],'export'),a=document.createElement('a');a.href=URL.createObjectURL(new Blob([r.document]));a.download='odd-squares.gid';a.click();URL.revokeObjectURL(a.href)};
function texts(s,x=0,y=0,out=[]){if(s[0]==='group'||s[0]==='clip')for(const c of s[3])texts(c,x+s[1],y+s[2],out);else if(s[0]==='shape'&&s[1][0]==='text'){const t=s[1];out.push({text:t[6],x:x+t[1],y:y+t[2],size:t[4]})}return out}
window.editor.texts=()=>held?texts(held.scene):[];window.editor.send=send;
window.editor.waitReady=async()=>{for(let i=0;i<1800;i++){if(window.failure)throw Error(window.failure);if(ready&&!frame?.busy){timing.firstSettledMs??=performance.now()-started;return;}await new Promise(r=>setTimeout(r,200))}throw Error('editor not ready')};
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
 verified:before.some(t=>t.text.includes('165'))&&after.some(t=>t.text.includes('455'))&&undo.some(t=>t.text.includes('165'))&&changed.document.includes('0x0e00000000000000')&&changed.document!==initial.document&&restored.document===initial.document&&changed.dirty&&!restored.dirty};
};
