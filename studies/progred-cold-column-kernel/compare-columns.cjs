'use strict';
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const {performance}=require('node:perf_hooks');
const {bits,f64,Fallback,emitWasm,emitColumnWasm,PAGES}=require('./column-kernel.cjs');
const original=require('./original-kernel.cjs');
const dir=process.argv[2],CHUNK=512;
function dv(b){return new DataView(b.buffer,b.byteOffset,b.byteLength)}
function time(f){const t=performance.now(),result=f();return {result,ms:performance.now()-t}}
function median(xs){let a=[...xs].sort((a,b)=>a-b);return a[Math.floor(a.length/2)]}
function make(text,face,steps){
 // No changes to the existing exact camera compiler output.
 assert.deepEqual(emitWasm(text),original.emitWasm(text),'original renderer binary changed');
 const wasm=emitColumnWasm(text,face,steps);
 assert(WebAssembly.validate(wasm));
 const mod=new WebAssembly.Module(wasm);
 assert.equal(WebAssembly.Module.imports(mod).length,0);
 const inst=new WebAssembly.Instance(mod,{});
 assert.equal(inst.exports.memory.buffer.byteLength,PAGES*65536);
 return inst;
}
function trace(inst,origins,extent,chunk=CHUNK,current=()=>true){
 assert(Buffer.isBuffer(origins)&&origins.length%24===0);
 assert(Number.isFinite(extent)&&extent>0,'bad column extent');
 const count=origins.length/24;
 assert(count>0&&count<=161*161,'column budget');
 assert(Number.isInteger(chunk)&&chunk>0&&chunk<=161*161);
 const out=Buffer.alloc(origins.length);
 const mem=new Uint8Array(inst.exports.memory.buffer);
 for(let i=0;i<count;i+=chunk){
  if(!current())return null;
  const n=Math.min(chunk,count-i),sz=n*24;
  assert(2*sz<=mem.byteLength);
  mem.set(origins.subarray(i*24,i*24+sz),0);
  const status=inst.exports.trace_batch(0,sz,n,extent);
  if(status!==0)throw new Fallback('nonfinite final field value: discard whole column batch');
  if(!current())return null;
  out.set(mem.subarray(sz,2*sz),i*24);
 }
 return current()?out:null;
}
function compare(originBytes,output,reference,extent){
 const origins=dv(originBytes),got=dv(output),ref=dv(reference),n=originBytes.length/24;
 assert.equal(output.length,n*24);assert.equal(reference.length,n*49);
 let tags=[0,0,0];
 for(let i=0;i<n;i++){
  const o=i*24,r=i*49,tag=got.getUint32(o,true);
  assert.equal(tag,ref.getUint8(r),'ray tag '+i);assert.equal(got.getUint32(o+4,true),0);
  assert(tag>=0&&tag<=2);tags[tag]++;
  const lo=got.getFloat64(o+8,true),hi=got.getFloat64(o+16,true);
  if(tag===0){assert.equal(bits(lo),0n);assert.equal(bits(hi),0n)}
  if(tag===1){assert.equal(bits(lo),bits(extent));assert.equal(bits(hi),0n)}
  if(tag===2){assert(Number.isFinite(lo)&&Number.isFinite(hi)&&lo<=hi)}
  for(let end=0;end<2;end++)for(let a=0;a<3;a++){
   const has=end===0?tag>0:tag===2,t=end===0?lo:hi;
   // Exactly the original local point, not the face-transformed world point.
   const value=has?origins.getFloat64(o+8*a,true)+(a===2?1:0)*t:0;
   assert.equal(bits(value),ref.getBigUint64(r+1+24*end+8*a,true),'ray point bits '+i+','+end+','+a);
  }
 }
 return tags;
}
function verifyFields(inst,samples){
 const r=dv(samples);assert.equal(samples.length%32,0);
 for(let i=0;i<samples.length;i+=32){
  const value=inst.exports.field(r.getFloat64(i,true),r.getFloat64(i+8,true),r.getFloat64(i+16,true));
  assert.equal(bits(value),r.getBigUint64(i+24,true),'sample field bits '+i/32);
 }
 return samples.length/32;
}
function one(root,name){
 const p=path.join(root,name),r=JSON.parse(fs.readFileSync(path.join(p,'meta.json')));
 const field=fs.readFileSync(path.join(p,'field.txt'),'utf8'),origins=fs.readFileSync(path.join(p,'origins.bin')),
 reference=fs.readFileSync(path.join(p,'brackets.bin')),samples=fs.readFileSync(path.join(p,'samples.bin'));
 assert.equal(r.count,origins.length/24);
 const extent=f64(BigInt(r.extentBits));
 // Compilation and actual cold first call, including input/output copy.
 const init=time(()=>make(field,r.face,r.steps)),inst=init.result;
 const cold=time(()=>trace(inst,origins,extent));
 const tags=compare(origins,cold.result,reference,extent);
 const sampleCount=verifyFields(inst,samples);
 const warm=[],single=[];
 for(let i=0;i<3;i++){
  const a=time(()=>trace(inst,origins,extent,CHUNK));warm.push(a.ms);assert.deepEqual(a.result,cold.result);
  const b=time(()=>trace(inst,origins,extent,r.count));single.push(b.ms);assert.deepEqual(b.result,cold.result);
 }
 // Explicit stale-generation token on a multi-chunk batch; never return a partial.
 let polls=0;assert.equal(trace(inst,origins,extent,1,()=>++polls<3),null);
 fs.writeFileSync(path.join(p,'candidate.bin'),cold.result);
 return {...r,tags,sampleCount,compileMs:init.ms,coldBatchMs:cold.ms,coldTotalMs:init.ms+cold.ms,
    warmChunkMs:median(warm),warmSingleMs:median(single)};
}
const results={};let rays=0,samples=0;
for(const size of ['size30','size36','edges']){
 const root=path.join(dir,size),items=fs.readdirSync(root,{withFileTypes:true}).filter(x=>x.isDirectory()).map(x=>x.name);
 results[size]={};
 for(const name of items){
  const r=one(root,name);results[size][name]=r;rays+=r.count;samples+=r.sampleCount;
  if(size!=='edges')console.log(size,name,JSON.stringify(r));
 }
}
const edge=path.join(dir,'edges');
for(const tag of ['cos','nan']){
 const f=fs.readFileSync(path.join(edge,tag+'.txt'),'utf8');
 assert.throws(()=>emitColumnWasm(f,0,24),Fallback);
}
const rejected=make(fs.readFileSync(path.join(edge,'nonfinite.txt'),'utf8'),0,24);
assert.throws(()=>trace(rejected,Buffer.alloc(24),1),Fallback);
assert.throws(()=>trace(rejected,Buffer.alloc(24),0),/bad column extent/);
assert.throws(()=>emitColumnWasm('FIELD1\ncoord 0\nroot 0\n',6,24),/unsupported exact column policy/);
assert.throws(()=>emitColumnWasm('FIELD1\ncoord 0\nroot 0\n',0,0),/unsupported exact column policy/);
const evidence={verified:true,rays,samples,guardFaces:6,guardSteps:[24,96],
 unsupportedCos:true,nonfiniteLiteral:true,nonfiniteBatch:true,invalidExtent:true,invalidPolicy:true,staleBatchDiscard:true,
 originalRendererBytesUnchanged:true,results};
fs.writeFileSync(path.join(dir,'node-evidence.json'),JSON.stringify(evidence,null,2)+'\n');
console.log('COLD COLUMN Node exact bracket/field bits and guard comparisons passed',rays,samples);

