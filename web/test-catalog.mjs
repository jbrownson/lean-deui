import assert from 'node:assert/strict';
import {applyPacket} from './scene.mjs';
import * as E from './events.mjs';
const base=process.env.PROGRED_TEST_URL||'http://127.0.0.1:4174';
const post=async(path,body)=>{const r=await fetch(base+path,{method:'POST',headers:{'content-type':'application/json'},body:JSON.stringify(body)});return {status:r.status,body:await r.json()};};
const catalog=await (await fetch(base+'/api/documents')).json();
assert(catalog.documents.every(d=>!('path' in d)),'catalog leaked server paths');
assert.equal((await post('/api/start',{document:'../examples/fidget-cube.gid'})).status,404);
assert.equal((await post('/api/start',{document:['cad']})).status,404);
const bare=await post('/api/start',{document:'not-a-document'});assert.equal(bare.status,404);
function shapes(s,out=[]){if(s[0]==='group'||s[0]==='clip')for(const c of s[3])shapes(c,out);else if(s[0]==='shape')out.push(s[1]);return out;}
for(const doc of catalog.documents.filter(d=>d.available)){
 let result=await post('/api/start',{document:doc.slug});
 assert.equal(result.status,200,JSON.stringify(result.body));
 let r=result.body,held=applyPacket(null,r.packet),id=r.session;
 try{
   for(let n=0;r.busy&&n<1200;n++){
     await new Promise(f=>setTimeout(f,40));
     const next=await post('/api/events',{session:id,words:[],snapshot:true});assert.equal(next.status,200);
     r=next.body;held=applyPacket(held,r.packet);assert.deepEqual(held.scene,r.snapshot);
   }
   assert(!r.busy,'editor never finished: '+doc.slug);
   const text=shapes(held.scene).filter(s=>s[0]==='text').map(s=>s[6]).join(' ');
   const hints={woven:/woven|gyroid|frequency/i,math:/odd|square|165/i,slice:/slice|layer|hatch/i,cad:/knurl density|KNURL/,nonogram:/contradiction|Nonogram/i,evidence:/challenge|evidence/i,source:/Lean|import/i};
   if(hints[doc.slug])assert.match(text,hints[doc.slug],doc.slug+' expected actual scene output');
   const exp=await post('/api/export',{session:id});assert.equal(exp.status,200);
   assert(exp.body.document.length>100&&exp.body.filename.endsWith('.gid'),'actual GID export missing');
   console.log('PASS',doc.slug,exp.body.filename,exp.body.document.length+' bytes',shapes(held.scene).length+' shapes');
 }finally{await post('/api/close',{session:id});}
}
console.log('PASS curated slugs, no client-visible host paths, actual document evaluation, full scene parity and export');
