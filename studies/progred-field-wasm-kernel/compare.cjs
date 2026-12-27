'use strict';
const fs=require('node:fs'),path=require('node:path'),os=require('node:os'),crypto=require('node:crypto');
const {pathToFileURL}=require('node:url');
const {performance}=require('node:perf_hooks');
const {bits,f64,Fallback,parseFIELD1,emitWasm,emitJS,D,PAGES}=require('./kernel.cjs');
const RES=96,STEPS=32,RAYS=RES*RES,SAMPLES=RAYS*(STEPS+1);
const CASES=[{name:'default',size:30},{name:'depth16',size:30},{name:'size36',size:36}];
const MATERIALS=[{name:'aluminum',base:[.73,.80,.87]},{name:'brass',base:[.88,.68,.32]}];
const BLANK=0x1000000,BACKGROUND=0x151d2c;
function check(ok,msg){if(!ok)throw Error(msg)}
function finite(x){if(!Number.isFinite(x))throw new Fallback('nonfinite numerical sample; discard frame and use reference renderer');return x}
function bytesAsF64(b){check(b.byteLength%8===0,'f64 byte length');return new Float64Array(b.buffer.slice(b.byteOffset,b.byteOffset+b.byteLength))}
function dv(b){return new DataView(b.buffer,b.byteOffset,b.byteLength)}
function sha(b){return crypto.createHash('sha256').update(b).digest('hex')}
function bytes(a){return new Uint8Array(a.buffer,a.byteOffset,a.byteLength)}
function measure(action){const t=performance.now(),result=action();return {result,ms:performance.now()-t}}
function median(a){const xs=[...a].sort((x,y)=>x-y),i=Math.floor(xs.length/2);return xs.length%2?xs[i]:(xs[i-1]+xs[i])/2}
function metric(a){return {allMs:a,medianMs:median(a),minMs:Math.min(...a),maxMs:Math.max(...a)}}
function camera(size){
 check(Number.isFinite(size)&&size>0,'invalid finite camera');
 const extent=size*.95,side=size*1.52,pixel=side/RES,origins=new Float64Array(RAYS*3);
 const R=[.707106781,-.707106781,0],U=[-.40824829,-.40824829,.81649658];
 for(let j=0;j<RES;j++)for(let i=0;i<RES;i++){
  const u=-side/2+(i+.5)*pixel,v=side/2-(j+.5)*pixel,k=(j*RES+i)*3;
  for(let a=0;a<3;a++)origins[k+a]=R[a]*u+U[a]*v;
 }
 return {size,extent,origins};
}
function coordinate(cam,ray,t,axis){return cam.origins[3*ray+axis]+D[axis]*t}
function sample(fn,cam,ray,t){return finite(fn(coordinate(cam,ray,t,0),coordinate(cam,ray,t,1),coordinate(cam,ray,t,2)))}
function timeAt(cam,k){return k===0?cam.extent:cam.extent-(2*cam.extent)*k/STEPS}
function traceJS(cam,fn){
 const tags=new Uint8Array(RAYS),ts=new Float64Array(RAYS*2);let hits=0,calls=0;
 for(let ray=0;ray<RAYS;ray++){
  let upper=cam.extent;
  let inside=t=>{calls++;return sample(fn,cam,ray,t)<=0};
  if(inside(upper)){tags[ray]=1;ts[2*ray]=upper;hits++;continue}
  for(let k=1;k<=STEPS;k++){
   const lower=timeAt(cam,k);
   if(inside(lower)){
    let lo=lower,hi=upper;
    for(let b=0;b<10;b++){const mid=(lo+hi)/2;if(inside(mid))lo=mid;else hi=mid}
    tags[ray]=2;ts[2*ray]=lo;ts[2*ray+1]=hi;hits++;break;
   }
   upper=lower;
  }
 }
 return {tags,ts,hits,calls};
}
function wasmInstance(binary){
 check(WebAssembly.validate(binary),'generated Wasm validation failed');
 const module=new WebAssembly.Module(binary);
 check(WebAssembly.Module.imports(module).length===0,'unexpected Wasm imports');
 const instance=new WebAssembly.Instance(module,{});
 check(instance.exports.memory.buffer.byteLength===PAGES*65536,'fixed memory');
 return instance;
}
function memoryRegion(instance,offset,length){
 const mem=instance.exports.memory.buffer;
 check(Number.isSafeInteger(offset)&&Number.isSafeInteger(length)&&offset>=0&&length>=0&&
   offset+length<=mem.byteLength,'host linear memory bounds');
 return new Uint8Array(mem,offset,length);
}
// Copy all input, evaluate one batch, then extract only results. This is
// deliberately timed with transfer overhead; JS shares the same worker.
function batchWasm(instance,records){
 check(records instanceof Float64Array&&records.length%4===0,'batch records');
 const n=records.length/4,inBytes=records.byteLength;
 let t=performance.now();
 memoryRegion(instance,0,inBytes).set(bytes(records));
 const inputMs=performance.now()-t;t=performance.now();
 if(instance.exports.eval_batch(0,n)!==0)throw new Fallback('nonfinite Wasm field sample');
 const kernelMs=performance.now()-t;t=performance.now();
 const mem=new Float64Array(instance.exports.memory.buffer,0,records.length),values=new Float64Array(n);
 for(let i=0;i<n;i++)values[i]=mem[4*i+3];
 return {values,parts:{inputMs,kernelMs,outputMs:performance.now()-t}};
}
function batchJS(fn,records){
 const values=new Float64Array(records.length/4);
 for(let i=0;i<values.length;i++)values[i]=finite(fn(records[4*i],records[4*i+1],records[4*i+2]));
 return {values};
}
function traceWasm(cam,instance){
 const out=cam.origins.byteLength,length=RAYS*24;let t=performance.now();
 memoryRegion(instance,0,out).set(bytes(cam.origins));memoryRegion(instance,out,length);
 const inputMs=performance.now()-t;t=performance.now();
 if(instance.exports.trace_batch(0,out,RAYS,cam.extent)!==0)throw new Fallback('nonfinite Wasm ray sample');
 const kernelMs=performance.now()-t;t=performance.now();
 const mem=new DataView(instance.exports.memory.buffer,out,length),tags=new Uint8Array(RAYS),ts=new Float64Array(RAYS*2);let hits=0;
 for(let i=0;i<RAYS;i++){
  tags[i]=mem.getUint32(i*24,true);ts[2*i]=mem.getFloat64(i*24+8,true);ts[2*i+1]=mem.getFloat64(i*24+16,true);
  if(tags[i])hits++;
 }
 return {tags,ts,hits,parts:{inputMs,kernelMs,outputMs:performance.now()-t}};
}
function verifySamples(cam,records,ref,js,wasm){
 check(records.length===SAMPLES*4&&ref.byteLength===SAMPLES*32,'reference samples length');
 check(js.values.length===SAMPLES&&wasm.values.length===SAMPLES,'batch length');
 for(let r=0;r<RAYS;r++)for(let k=0;k<=STEPS;k++){
  const i=r*(STEPS+1)+k,o=i*32,t=timeAt(cam,k);
  for(let a=0;a<3;a++)check(bits(coordinate(cam,r,t,a))===ref.getBigUint64(o+8*a,true),'actual Lean coordinate bits '+r+','+k+','+a);
  const expected=ref.getBigUint64(o+24,true);
  check(bits(js.values[i])===expected&&bits(wasm.values[i])===expected,'actual Lean field bits '+r+','+k);
 }
 return SAMPLES;
}
function verifyBrackets(cam,frame,ref){
 check(ref.byteLength===RAYS*49,'bracket reference length');
 for(let ray=0;ray<RAYS;ray++){
  const offset=ray*49,tag=frame.tags[ray];
  check(tag===ref.getUint8(offset),'actual Lean ray tag '+ray);
  for(let end=0;end<2;end++)for(let a=0;a<3;a++){
   const has=end===0?tag>0:tag===2;
   const value=has?coordinate(cam,ray,frame.ts[2*ray+end],a):0;
   check(bits(value)===ref.getBigUint64(offset+1+end*24+a*8,true),'actual Lean bracket point '+ray+','+end+','+a);
  }
 }
 return RAYS;
}
function dot(a,b){return (a[0]*b[0]+a[1]*b[1])+a[2]*b[2]}
function normalized(v){
 const length=finite(Math.sqrt(finite(dot(v,v))));
 if(length>0){const inverse=finite(1/length);return v.map(x=>finite(x*inverse))}
 return [0,0,1];
}
const min=(a,b)=>a<=b?a:b,max=(a,b)=>a<=b?b:a;
const LIGHT=normalized([.25,.55,.85]),HALF=normalized(LIGHT.map((x,i)=>x+D[i]));
function pack(normal,base){
 const diffuse=max(0,finite(dot(normal,LIGHT))),spec=max(0,finite(dot(normal,HALF)));
 const glossy=spec*spec*spec*spec*spec*spec*spec*spec;
 const intensity=.22+.70*diffuse;
 const rgb=base.map(x=>Math.trunc(max(0,min(255,finite((x*intensity+.24*glossy)*255)))));
 return rgb[0]*65536+rgb[1]*256+rgb[2];
}
function hitXYZ(cam,ray,frame){
 const t=frame.ts[2*ray];return [coordinate(cam,ray,t,0),coordinate(cam,ray,t,1),coordinate(cam,ray,t,2)];
}
function rgba(pixels){
 const out=new Uint8Array(pixels.length*4);
 for(let i=0;i<pixels.length;i++){
  const c=pixels[i]===BLANK?BACKGROUND:pixels[i];out[4*i]=(c>>>16)&255;out[4*i+1]=(c>>>8)&255;out[4*i+2]=c&255;out[4*i+3]=255;
 }
 return out;
}
function rasterJS(cam,fn,base){
 const frame=traceJS(cam,fn),pixels=new Uint32Array(RAYS);pixels.fill(BLANK);const e=cam.size/2000;
 for(let ray=0;ray<RAYS;ray++)if(frame.tags[ray]){
  const [x,y,z]=hitXYZ(cam,ray,frame);
  const n=normalized([finite(finite(fn(x+e,y,z))-finite(fn(x-e,y,z))),
    finite(finite(fn(x,y+e,z))-finite(fn(x,y-e,z))),
    finite(finite(fn(x,y,z+e))-finite(fn(x,y,z-e)))]);
  pixels[ray]=pack(n,base);
 }
 return {pixels,rgba:rgba(pixels),hits:frame.hits};
}
// Full hybrid CPU raster: one Wasm call for all rays, one Wasm call for all
// finite-difference field samples, then exact F64 JS normal/shading/packing.
function rasterWasm(cam,instance,base){
 const frame=traceWasm(cam,instance);let t=performance.now();
 const records=new Float64Array(frame.hits*6*4),rays=new Uint32Array(frame.hits);const e=cam.size/2000;
 let hit=0;
 for(let ray=0;ray<RAYS;ray++)if(frame.tags[ray]){
  const p=hitXYZ(cam,ray,frame);rays[hit]=ray;
  for(let axis=0;axis<3;axis++)for(let sign=0;sign<2;sign++){
   const k=4*(6*hit+2*axis+sign);
   for(let a=0;a<3;a++)records[k+a]=a!==axis?p[a]:sign===0?p[a]+e:p[a]-e;
  }
  hit++;
 }
 check(hit===frame.hits,'normal hit count');const setupMs=performance.now()-t;
 const batch=batchWasm(instance,records);t=performance.now();
 const pixels=new Uint32Array(RAYS);pixels.fill(BLANK);
 for(let i=0;i<hit;i++){
  const j=6*i,v=batch.values;
  const n=normalized([finite(v[j]-v[j+1]),finite(v[j+2]-v[j+3]),finite(v[j+4]-v[j+5])]);
  pixels[rays[i]]=pack(n,base);
 }
 const result=rgba(pixels),shadeMs=performance.now()-t;
 return {pixels,rgba:result,hits:hit,parts:{ray:frame.parts,normalSetupMs:setupMs,
   normalBatch:batch.parts,shadeAndPackMs:shadeMs}};
}
function verifyRaster(result,refPixels,refRGBA){
 check(refPixels.byteLength===RAYS*8&&refRGBA.byteLength===RAYS*4,'raster reference byte length');
 const p=dv(refPixels);
 for(let i=0;i<RAYS;i++){
  check(BigInt(result.pixels[i])===p.getBigUint64(i*8,true),'actual CAD.render packed pixel '+i);
 }
 check(Buffer.from(result.rgba).equals(refRGBA),'actual Prelude.implicitRGBA bytes');
 return {pixelsChecked:RAYS,rgbaBytesChecked:refRGBA.byteLength,rgbaSha256:sha(refRGBA)};
}
function benchmarkPair(js,wasm){
 for(let i=0;i<3;i++){js();wasm()}
 const j=[],w=[],breakdown=[];let lastJS,lastWasm;
 for(let n=0;n<7;n++){
  const doJS=()=>{const m=measure(js);j.push(m.ms);lastJS=m.result};
  const doWasm=()=>{const m=measure(wasm);w.push(m.ms);lastWasm=m.result;breakdown.push(m.result.parts)};
  if(n%2===0){doJS();doWasm()}else{doWasm();doJS()}
 }
 return {lastJS,lastWasm,metrics:{js:metric(j),wasm:metric(w),wasmParts:breakdown}};
}
function expectReject(text,expected){
 let rejected=false;try{emitWasm(text)}catch(e){rejected=true;if(expected)check(e instanceof Fallback,'unsupported field did not use fallback')}
 check(rejected,'invalid/unsupported FIELD1 accepted');
}
function selfTest(){
 check(os.endianness()==='LE','little-endian reference host required');
 const plus='0',minus='9223372036854775808';
 for(const [op,a,b,want] of [['min',plus,minus,0n],['max',plus,minus,0x8000000000000000n],
  ['min',minus,plus,0x8000000000000000n],['max',minus,plus,0n]]){
  const i=wasmInstance(emitWasm('FIELD1\nconst '+a+'\nconst '+b+'\n'+op+' 0 1\nroot 2\n'));
  check(bits(i.exports.field(0,0,0))===want,'Lean min/max signed zero ordering');
 }
 const literal=1n;
 check(bits(wasmInstance(emitWasm('FIELD1\nconst '+literal+'\nroot 0\n')).exports.field(0,0,0))===literal,'subnormal literal bits');
 expectReject('FIELD1\ncoord 3\nroot 0\n',false);
 expectReject('FIELD1\nadd 0 0\nroot 0\n',false);
 expectReject('FIELD1\ncoord 0\nroot 1\n',false);
 expectReject('FIELD1\nwat 0\nroot 0\n',false);
 expectReject('FIELD1\ncoord 0\ncos 0\nroot 1\n',true);
 expectReject('FIELD1\nconst 9218868437227405312\nroot 0\n',true);
 expectReject('FIELD1\n'+('coord 0\n'.repeat(1025))+'root 0\n',false);
 const bad=wasmInstance(emitWasm('FIELD1\ncoord 0\nconst 0\ndiv 0 1\nroot 2\n'));
 let nonfinite=false;
 try{batchWasm(bad,new Float64Array([1,0,0,0]))}catch(e){nonfinite=e instanceof Fallback}
 check(nonfinite,'nonfinite batch failed to reject');
 try{traceWasm(camera(30),bad);check(false,'nonfinite trace accepted')}catch(e){check(e instanceof Fallback,'nonfinite trace failure mode')}
 // Independent easy case verifies static trace control flow and exact tags.
 const text='FIELD1\ncoord 2\nroot 0\n',ok=wasmInstance(emitWasm(text)),cam=camera(30),
  direct=traceJS(cam,(_x,_y,z)=>z),wasm=traceWasm(cam,ok);
 check(direct.hits>0&&direct.hits===wasm.hits,'trace control hit count');
 for(let i=0;i<RAYS;i++)check(direct.tags[i]===wasm.tags[i]&&bits(direct.ts[2*i])===bits(wasm.ts[2*i])&&
  bits(direct.ts[2*i+1])===bits(wasm.ts[2*i+1]),'trace control bracket');
 const vals=batchWasm(ok,new Float64Array([1,2,-0,0,3,4,5,0])).values;
 check(bits(vals[0])===0x8000000000000000n&&vals[1]===5,'batch control values');
 console.log('Generated binary self-test: exact literals, ordered min/max, trace/batch control, invalid/unsupported/nonfinite rejection.');
}
async function run(folder){
 selfTest();const cases=[];
 for(const c of CASES){
  const dir=path.join(folder,c.name),text=fs.readFileSync(path.join(dir,'field.txt'),'utf8');
  const genWasm=measure(()=>emitWasm(text)),binary=genWasm.result;
  fs.writeFileSync(path.join(dir,'field.wasm'),binary);
  const t0=performance.now();check(WebAssembly.validate(binary),'binary invalid');
  const module=new WebAssembly.Module(binary),wasmCompileMs=performance.now()-t0;
  check(WebAssembly.Module.imports(module).length===0,'unexpected external Wasm import');
  const inst=measure(()=>new WebAssembly.Instance(module,{})),instance=inst.result;
  const genJS=measure(()=>emitJS(text)),jsPath=path.join(dir,'direct.mjs');
  const loadStart=performance.now();fs.writeFileSync(jsPath,genJS.result);
  const fn=(await import(pathToFileURL(jsPath).href+'?sha='+sha(genJS.result))).default;
  const jsCompileLoadMs=performance.now()-loadStart;
  const cm=measure(()=>camera(c.size)),cam=cm.result;
  const sampleBytes=fs.readFileSync(path.join(dir,'samples.bin')),sampleRef=dv(sampleBytes),
   records=bytesAsF64(sampleBytes),bracketRef=dv(fs.readFileSync(path.join(dir,'brackets.bin')));
  const lattice=benchmarkPair(()=>batchJS(fn,records),()=>batchWasm(instance,records));
  const samplesChecked=verifySamples(cam,records,sampleRef,lattice.lastJS,lattice.lastWasm);
  const trace=benchmarkPair(()=>traceJS(cam,fn),()=>traceWasm(cam,instance));
  const bracketsChecked=verifyBrackets(cam,trace.lastJS,bracketRef)+verifyBrackets(cam,trace.lastWasm,bracketRef);
  check(trace.lastJS.hits===trace.lastWasm.hits,'trace hits differ');
  // Preserve verified tracer evidence even if later shading parity fails.
  const traceEvidence={verified:true,name:c.name,samplesChecked,bracketsChecked,hits:trace.lastWasm.hits,
   binaryBytes:binary.length,fieldSha256:sha(text),setup:{wasmGenerateMs:genWasm.ms,
    wasmCompileMs,wasmInstantiateMs:inst.ms,jsGenerateMs:genJS.ms,jsCompileLoadMs,cameraMs:cm.ms},
    lattice:lattice.metrics,trace:trace.metrics};
  fs.writeFileSync(path.join(dir,'verified-trace.json'),JSON.stringify(traceEvidence,null,2)+'\n');
  console.log('Exact tracer verified '+c.name+' '+JSON.stringify({samplesChecked,bracketsChecked,traceJS:trace.metrics.js.medianMs,traceWasm:trace.metrics.wasm.medianMs}));
  const raster=benchmarkPair(()=>rasterJS(cam,fn,MATERIALS[0].base),()=>rasterWasm(cam,instance,MATERIALS[0].base));
  const materialChecks=[];
  for(const [i,m] of MATERIALS.entries()){
   const refPixels=fs.readFileSync(path.join(dir,m.name+'-pixels.bin')),refRGBA=fs.readFileSync(path.join(dir,m.name+'-rgba.bin'));
   const js=i===0?raster.lastJS:rasterJS(cam,fn,m.base),wasm=i===0?raster.lastWasm:rasterWasm(cam,instance,m.base);
   const a=verifyRaster(js,refPixels,refRGBA),b=verifyRaster(wasm,refPixels,refRGBA);
   check(js.hits===trace.lastJS.hits&&wasm.hits===trace.lastWasm.hits,'raster trace hits mismatch');
   materialChecks.push({material:m.name,js:a,wasm:b});
  }
  const entry={name:c.name,fieldSha256:sha(text),fieldNodes:parseFIELD1(text).tape.length,
   binarySha256:sha(binary),binaryBytes:binary.length,linearMemoryBytes:instance.exports.memory.buffer.byteLength,
   setup:{wasmGenerateMs:genWasm.ms,wasmCompileMs,wasmInstantiateMs:inst.ms,jsGenerateMs:genJS.ms,
     jsCompileLoadMs,cameraMs:cm.ms},samplesChecked,bracketsChecked,hits:trace.lastWasm.hits,
   lattice:lattice.metrics,trace:trace.metrics,raster:raster.metrics,materialChecks};
  console.log(JSON.stringify({case:c.name,samplesChecked,bracketsChecked,
    lattice:{js:lattice.metrics.js.medianMs,wasm:lattice.metrics.wasm.medianMs},
    trace:{js:trace.metrics.js.medianMs,wasm:trace.metrics.wasm.medianMs},
    fullRaster:{js:raster.metrics.js.medianMs,wasm:raster.metrics.wasm.medianMs},setup:entry.setup}));
  cases.push(entry);
 }
 const output={verified:true,backend:'Node CPU F64 WebAssembly ray batch + normal batch + JS shade; static JS direct comparator',
  node:process.version,v8:process.versions.v8,cpu:os.cpus()[0]?.model,cases};
 fs.writeFileSync(path.join(folder,'verified-wasm.json'),JSON.stringify(output,null,2)+'\n');
 return output;
}
if(process.argv[2]==='--self-test'){try{selfTest()}catch(e){console.error(e);process.exitCode=1}}
else run(path.resolve(process.argv[2]??'kernel-evidence')).catch(e=>{console.error(e);process.exitCode=1});
