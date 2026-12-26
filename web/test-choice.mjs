// Exercise a real projected tile in the actual Lean editor using only
// shape positions from the browser wire format, never a second grid model.
import assert from 'node:assert/strict';
import {applyPacket} from './scene.mjs';
import * as E from './events.mjs';
const root=process.env.PROGRED_TEST_URL||'http://127.0.0.1:4174';
async function post(route,body){
 const r=await fetch(root+route,{method:'POST',headers:{'content-type':'application/json'},body:JSON.stringify(body)});
 const j=await r.json();if(!r.ok||j.error)throw Error(j.error||r.status);return j;
}
let r=await post('/api/start',{document:'nonogram'}),session=r.session,held=applyPacket(null,r.packet);
const send=async words=>{
 r=await post('/api/events',{session,words,snapshot:true});
 held=applyPacket(held,r.packet);assert.deepEqual(held.scene,r.snapshot);
};
async function ready(){
 for(let i=0;i<300&&r.busy;i++){await new Promise(f=>setTimeout(f,40));await send([]);}
 assert(!r.busy,'evaluation not ready');
}
function shapes(s,x=0,y=0,out=[]){
 if(s[0]==='group'||s[0]==='clip')for(const t of s[3])shapes(t,x+s[1],y+s[2],out);
 else if(s[0]==='shape')out.push({s:s[1],x,y});
 return out;
}
const texts=()=>shapes(held.scene).filter(({s})=>s[0]==='text').map(({s})=>s[6]).join(' ');
try{
 await send(E.resize(1440,900));await ready();
 assert.match(texts(),/Contradictions:\s*0/);
 const before=(await post('/api/export',{session})).document;
 // Actual filled-cell rectangles use the document-authored graphics color.
 const tiles=shapes(held.scene).filter(({s})=>s[0]==='fill'&&(s[2]&0xffffff)===0x355762).map(({s,x,y})=>{
   const coords=s[1].filter(p=>p.length>=3);const xs=coords.map(p=>p[1]),ys=coords.map(p=>p[2]);
   return {x:x+(Math.min(...xs)+Math.max(...xs))/2,y:y+(Math.min(...ys)+Math.max(...ys))/2};
 }).sort((a,b)=>a.y-b.y||a.x-b.x);
 assert(tiles.length>=7,'could not identify the actual drawn board');
 const {x,y}=tiles[0];
 await send([...E.move(x,y),...E.press(x,y,0,true),...E.press(x,y,0,false)]);await ready();
 assert.match(texts(),/Contradictions:\s*1/);assert(r.dirty);
 assert.notEqual((await post('/api/export',{session})).document,before);
 await send([...E.key(122,true,2),...E.key(122,false,2)]);await ready();
 assert.match(texts(),/Contradictions:\s*0/);assert(!r.dirty);
 assert.equal((await post('/api/export',{session})).document,before);
 console.log('PASS native Canvas choice: graphical click edits actual stored mark, live contradiction, undo exact GID and scene parity');
}finally{await post('/api/close',{session});}
