// Measurements on the actual Lean editor, not a model of it. Run against
// the loopback Canvas server. Intentionally separate startup, first useful
// result, cached undo, and a warm edit's model->scene latency.
import assert from 'node:assert/strict';
import {applyPacket} from './scene.mjs';
import * as E from './events.mjs';
const url=process.env.PROGRED_TEST_URL||'http://127.0.0.1:4174';
const selected=process.argv[2]||'math';
const count=Number(process.argv[3]||3);
assert(['math','cad'].includes(selected)&&Number.isInteger(count)&&count>=1&&count<=20);
const setup=selected==='math'?{label:'List.range',from:10,to:14,answer:'455'}:
 {label:'knurl density',from:5,to:8,answer:'30 diagonal passes'};
async function post(route,body){
 const t=performance.now(),r=await fetch(url+route,{method:'POST',headers:{'content-type':'application/json'},body:JSON.stringify(body)});
 const raw=await r.text(),j=JSON.parse(raw);
 if(!r.ok||j.error)throw Error(j.error||r.status);
 return {j,requestMs:performance.now()-t,bytes:new TextEncoder().encode(raw).length};
}
function shapes(scene,x=0,y=0,out=[]){
 if(scene[0]==='group'||scene[0]==='clip')for(const t of scene[3])shapes(t,x+scene[1],y+scene[2],out);
 else if(scene[0]==='shape')out.push({s:scene[1],x,y});return out;
}
let t=performance.now();const first=await post('/api/start',{document:selected});let r=first.j,session=r.session,held=applyPacket(null,r.packet);
const startMs=Math.round(performance.now()-t);
let counters={requests:1,wireBytes:first.bytes,sceneApplyMs:0};
async function send(words=[]){
 const {j,bytes}=await post('/api/events',{session,words});
 r=j;const p=performance.now();held=applyPacket(held,r.packet);
 counters.sceneApplyMs+=performance.now()-p;counters.requests++;counters.wireBytes+=bytes;
}
async function ready(){
 for(let i=0;i<1200&&r.busy;i++){await new Promise(f=>setTimeout(f,30));await send();}
 assert(!r.busy,'editor did not finish evaluation');
}
const texts=()=>shapes(held.scene).filter(({s})=>s[0]==='text').map(({s,x,y})=>({text:s[6],x:x+s[1],y:y+s[2],size:s[4]}));
function literal(value){
 const list=texts(),label=list.find(t=>t.text===setup.label&&t.y<r.height);
 assert(label,'missing label '+setup.label);
 const one=list.filter(t=>t.text===String(value)&&t.x>=label.x&&Math.abs(t.y-label.y)<2).sort((a,b)=>a.x-b.x)[0];
 assert(one,'missing literal '+value);return one;
}
function assertResult(needle){assert(texts().some(t=>t.text.includes(needle)),'missing actual result '+needle);}
function clear(){counters={requests:0,wireBytes:0,sceneApplyMs:0};}
const record=(ms)=>({elapsedMs:Math.round(ms),requests:counters.requests,wireBytes:counters.wireBytes,sceneApplyMs:Number(counters.sceneApplyMs.toFixed(2))});
function median(a){const b=[...a].sort((x,y)=>x-y);return b[Math.floor(b.length/2)];}
try{
 await send(E.resize(1440,1800));await ready();
 const startup=record(performance.now()-t);
 const backend=shapes(held.scene).filter(({s})=>s[0]==='raster').map(({s})=>s[5]+'x'+s[6]);
 const edits=[],undos=[];
 for(let i=0;i<count;i++){
  const p=literal(setup.from);clear();t=performance.now();
  await send([...E.press(p.x+3,p.y-p.size/2,0,true),...E.press(p.x+3,p.y-p.size/2,0,false)]);
  await send([...E.key(97,true,2),...E.key(97,false,2),...E.text(String(setup.to)),...E.key(13,true,0),...E.key(13,false,0)]);
  await ready();literal(setup.to);assertResult(setup.answer);assert(r.dirty);edits.push(record(performance.now()-t));
  clear();t=performance.now();await send([...E.key(122,true,2),...E.key(122,false,2)]);await ready();
  literal(setup.from);assert(!r.dirty);undos.push(record(performance.now()-t));
 }
 console.log(JSON.stringify({document:selected,startResponseMs:startMs,firstEvaluated:startup,rasterGrids:backend,
  editTrials:edits,undoTrials:undos,editMedianMs:median(edits.map(e=>e.elapsedMs)),undoMedianMs:median(undos.map(e=>e.elapsedMs)),
  note:'Loopback model-to-scene timing, includes transport, event coalescing & polling; not GPU frame time. Repeated trials may reuse exact evaluation cache.'},null,2));
}finally{await post('/api/close',{session});}
