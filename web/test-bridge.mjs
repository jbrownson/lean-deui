import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {applyPacket} from './scene.mjs';
import * as E from './events.mjs';
const u=process.env.PROGRED_TEST_URL||'http://127.0.0.1:4174';
const post=async(route,b)=>{const r=await fetch(u+route,{method:'POST',headers:{'content-type':'application/json'},body:JSON.stringify(b)});const j=await r.json();if(!r.ok||j.error)throw Error(j.error||r.status);return j;};
let start=performance.now(),r=await post('/api/start',{}),session=r.session,held=applyPacket(null,r.packet);
console.log('initial packet',Math.round(performance.now()-start),'ms',JSON.stringify(r.packet).length,'bytes; slim=',r.slim);
assert(r.slim,'the actual initial view must use Slim projection');
function shapes(s,x=0,y=0,out=[]){
 if(s[0]==='group'||s[0]==='clip'){for(const c of s[3])shapes(c,x+s[1],y+s[2],out);}
 else if(s[0]==='shape'){const sh=s[1];out.push({shape:sh,x,y});}
 return out;
}
function texts(){return shapes(held.scene).filter(s=>s.shape[0]==='text').map(({shape:t,x,y})=>({x:x+t[1],y:y+t[2],size:t[4],text:t[6]}));}
function images(){return shapes(held.scene).filter(({shape})=>shape[0]==='raster').map(({shape:s})=>({cols:s[5],rows:s[6],hash:createHash('sha256').update(s[7]).digest('hex')}));}
async function send(words=[]){r=await post('/api/events',{session,words,snapshot:true});held=applyPacket(held,r.packet);assert.deepEqual(held.scene,r.snapshot);return r;}
async function untilReady(){let start=performance.now();for(let i=0;i<1200&&r.busy;i++){await new Promise(r=>setTimeout(r,50));await send();}assert(!r.busy,'eval never completed');return Math.round(performance.now()-start);}
function literal(label,value){
 const list=texts(),name=list.find(t=>t.text===label&&t.y<r.height);assert(name,'label absent: '+label);
 const t=list.filter(t=>t.text===String(value)&&t.x>=name.x&&Math.abs(t.y-name.y)<2).sort((a,b)=>a.x-b.x)[0];
 assert(t,'numeric literal absent for '+label+': '+value);return t;
}
async function change(label,before,after){
 const t=literal(label,before),x=t.x+3,y=t.y-t.size/2;
 await send([...E.press(x,y,0,true),...E.press(x,y,0,false)]);
 await send([...E.key(97,true,2),...E.key(97,false,2),...E.text(String(after)),...E.key(13,true,0),...E.key(13,false,0)]);
 const waited=await untilReady();literal(label,after);assert(r.dirty);return waited;
}
async function undo(){await send([...E.key(122,true,2),...E.key(122,false,2)]);return await untilReady();}
function paths(n){return texts().some(t=>t.text.includes(n+' diagonal passes'));}
try{
 // The analytic field adds a fourth panel. Use a tall viewport so the
 // real stock, top path overlay and machining graphic are simultaneously placed.
 await send(E.resize(1440,1800));
 const firstWait=await untilReady(),initial=images();
 console.log('initial live evaluation',firstWait,'ms; raster samples',initial.map(x=>x.cols+'×'+x.rows));
 assert(initial.some(i=>i.cols===96&&i.rows===96),'actual 96×96 stock image missing');
 assert(initial.some(i=>i.cols===36&&i.rows===36),'actual top stock image missing');
 assert(paths(18),'default 18 diagonal passes not drawn');
 const densityWait=await change('knurl density',5,8);
 const dense=images();console.log('density 5→8',densityWait,'ms; 30 passes drawn?',paths(30),'images changed?',JSON.stringify(initial)!==JSON.stringify(dense));
 assert(paths(30),'expected 30 actual diagonal passes');
 assert(initial.some((im,i)=>dense[i]?.hash!==im.hash),'stock image did not change');
 let exported=await post('/api/export',{session});assert(exported.document.includes('knurl_density'));
 await send([...E.wheel(400,500,0,-1),...E.wheel(400,500,0,1),...E.move(300,400),...E.resize(1020,740),...E.density(1)]);
 await untilReady();
 await send([...E.resize(1440,1800),...E.density(1)]);
 await untilReady();
 await undo();literal('knurl density',5);assert(!r.dirty);assert(paths(18),'undo did not restore 18 passes');
 assert.deepEqual(images(),initial,'undo did not restore the exact stock image bytes');
 const sizeWait=await change('size · mm',30,36);exported=await post('/api/export',{session});assert(exported.document.includes('0000000000004240'));
 await undo();literal('size · mm',30);assert(!r.dirty);
 console.log('size 30→36',sizeWait,'ms; undo clean; scene parity at every event/poll.');
 console.log('PASS: native Slim editor, actual density→path→stock result, exact raster undo, dimension edit, export, resize, scroll.');
}finally{await post('/api/close',{session});}
