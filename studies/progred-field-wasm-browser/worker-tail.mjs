// Appended to the exact verified FIELD1 binary emitter in one trusted
// same-origin worker. No external imports or runtime script evaluation.
const F64_KEYS=['session','generation','serial','graph','backend','sizeBits','material',
  'requestedResolution','resolution','scaleBits','rgb'];
const MAX_RESOLUTION=512,BLANK=0x1000000,BACKGROUND=0x151d2c;
let f64Cache=null,active=false;
function requireField(ok,msg){if(!ok)throw Error(msg)}
function finiteValue(x){if(!Number.isFinite(x))throw new Fallback('nonfinite sample; use Lean reference');return x}
function decimal(s,limit=64){return typeof s==='string'&&s.length<=limit&&/^(0|[1-9]\d*)$/.test(s)}
function floatBits(s){
 requireField(decimal(s,20),'invalid bit string');
 const b=BigInt(s);requireField(b<=0xffffffffffffffffn,'bit string range');
 return f64(b);
}
function palette(material){
 switch(material){
  case 'Brass':case 'Brass C360':return [.88,.68,.32];
  case 'Copper':return [.89,.49,.34];
  case 'Steel':case 'Stainless 304':return [.57,.65,.73];
  case 'Delrin':case 'Acetal':return [.77,.79,.83];
  default:return [.73,.80,.87];
 }
}
const leanMin=(a,b)=>a<=b?a:b,leanMax=(a,b)=>a<=b?b:a;
function packChannels(v){
 const rgb=v.map(x=>Math.trunc(leanMax(0,leanMin(255,finiteValue(x*255)))));
 return rgb[0]*65536+rgb[1]*256+rgb[2];
}
function validateRequest(q,benchmark){
 requireField(q&&F64_KEYS.every(k=>Object.hasOwn(q,k))&&q.backend==='exact-f64','wrong analytic protocol/backend');
 requireField([q.session,q.generation,q.serial].every(s=>decimal(s)),'bad generation ticket');
 requireField(typeof q.graph==='string'&&q.graph.length>0&&q.graph.length<=1000000,'FIELD1 transport budget');
 if(q.graph.length>65536||q.graph.split('\n').length>1027)throw new Fallback('FIELD1 exceeds exact F64 backend budget');
 requireField(typeof q.material==='string'&&new TextEncoder().encode(q.material).length<=1024,'material budget');
 requireField(Number.isInteger(q.requestedResolution)&&q.requestedResolution>=8&&q.requestedResolution<=1024,
  'requested analytic resolution');
 requireField(Number.isInteger(q.resolution)&&q.resolution>=8&&q.resolution<=MAX_RESOLUTION,'effective analytic resolution');
 if(!benchmark)requireField(q.resolution===Math.min(q.requestedResolution,96),'production fallback resolution mismatch');
 else requireField([96,128,160,512].includes(q.resolution),'explicit benchmark resolution');
 const size=floatBits(q.sizeBits),scale=floatBits(q.scaleBits);
 requireField(Number.isFinite(size)&&size>0&&size<=1000000&&bits(size*.8)===bits(scale),
  'original size / legacy scale mismatch');
 requireField(Number.isInteger(q.rgb)&&q.rgb===packChannels(palette(q.material)),'original material / packed RGB mismatch');
 // Use actual full material and actual original size, NOT legacy quantized
 // rgb or scaled size; scale/RGB are echoed only for common transport parity.
 return {size,base:palette(q.material)};
}
function compileField(graph){
 if(f64Cache?.graph===graph)return {instance:f64Cache.instance,cacheHit:true,generateMs:0,compileMs:0,instantiateMs:0,
   binaryBytes:f64Cache.binaryBytes};
 let t=performance.now();const binary=emitWasm(graph),generateMs=performance.now()-t;t=performance.now();
 requireField(WebAssembly.validate(binary),'generated binary rejected');
 const mod=new WebAssembly.Module(binary),compileMs=performance.now()-t;t=performance.now();
 requireField(WebAssembly.Module.imports(mod).length===0,'external Wasm import');
 const instance=new WebAssembly.Instance(mod,{}),instantiateMs=performance.now()-t;
 requireField(instance.exports.memory.buffer.byteLength===PAGES*65536,'fixed linear memory');
 // One entry keyed by full graph, not material, camera, or a truncated hash.
 f64Cache={graph,instance,binaryBytes:binary.length};
 return {instance,cacheHit:false,generateMs,compileMs,instantiateMs,binaryBytes:binary.length};
}
function rawBytes(a){return new Uint8Array(a.buffer,a.byteOffset,a.byteLength)}
function region(instance,offset,length){
 const mem=instance.exports.memory.buffer;
 requireField(Number.isSafeInteger(offset)&&Number.isSafeInteger(length)&&offset>=0&&length>=0&&offset+length<=mem.byteLength,
  'linear memory bounds');
 return new Uint8Array(mem,offset,length);
}
function makeCamera(size,n){
 const extent=size*.95,side=size*1.52,pixel=side/n,origins=new Float64Array(n*n*3);
 const R=[.707106781,-.707106781,0],U=[-.40824829,-.40824829,.81649658];
 for(let j=0;j<n;j++)for(let i=0;i<n;i++){
  const u=-side/2+(i+.5)*pixel,v=side/2-(j+.5)*pixel,k=(j*n+i)*3;
  for(let a=0;a<3;a++)origins[k+a]=R[a]*u+U[a]*v;
 }
 return {size,n,rays:n*n,extent,origins};
}
function coord(cam,r,t,a){return cam.origins[3*r+a]+D[a]*t}
function hitPoint(cam,r,frame){const t=frame.ts[2*r];return [coord(cam,r,t,0),coord(cam,r,t,1),coord(cam,r,t,2)]}
function traceKernel(cam,instance){
 const out=cam.origins.byteLength,length=cam.rays*24;let t=performance.now();
 region(instance,0,out).set(rawBytes(cam.origins));region(instance,out,length);
 const inputMs=performance.now()-t;t=performance.now();
 if(instance.exports.trace_batch(0,out,cam.rays,cam.extent)!==0)throw new Fallback('nonfinite Wasm ray');
 const kernelMs=performance.now()-t;t=performance.now();
 const mem=new DataView(instance.exports.memory.buffer,out,length),tags=new Uint8Array(cam.rays),ts=new Float64Array(cam.rays*2);
 let hits=0;
 for(let i=0;i<cam.rays;i++){
  const tag=mem.getUint32(i*24,true);requireField(tag<=2,'invalid ray tag');tags[i]=tag;
  ts[2*i]=mem.getFloat64(i*24+8,true);ts[2*i+1]=mem.getFloat64(i*24+16,true);if(tag)hits++;
 }
 return {tags,ts,hits,metrics:{inputMs,kernelMs,outputMs:performance.now()-t}};
}
function batchKernel(instance,records){
 const n=records.length/4;let t=performance.now();
 region(instance,0,records.byteLength).set(rawBytes(records));
 const inputMs=performance.now()-t;t=performance.now();
 if(instance.exports.eval_batch(0,n)!==0)throw new Fallback('nonfinite Wasm normal sample');
 const kernelMs=performance.now()-t;t=performance.now();
 const mem=new Float64Array(instance.exports.memory.buffer,0,records.length),values=new Float64Array(n);
 for(let i=0;i<n;i++)values[i]=mem[4*i+3];
 return {values,metrics:{inputMs,kernelMs,outputMs:performance.now()-t}};
}
function dot3(a,b){return (a[0]*b[0]+a[1]*b[1])+a[2]*b[2]}
function normalized3(v){
 const length=finiteValue(Math.sqrt(finiteValue(dot3(v,v))));
 if(length>0){const inv=finiteValue(1/length);return v.map(x=>finiteValue(x*inv))}
 return [0,0,1];
}
const EXACT_LIGHT=normalized3([.25,.55,.85]),EXACT_HALF=normalized3(EXACT_LIGHT.map((x,i)=>x+D[i]));
function shade3(normal,base){
 const diffuse=leanMax(0,finiteValue(dot3(normal,EXACT_LIGHT))),spec=leanMax(0,finiteValue(dot3(normal,EXACT_HALF)));
 const glossy=spec*spec*spec*spec*spec*spec*spec*spec,intensity=.22+.70*diffuse;
 return packChannels(base.map(x=>x*intensity+.24*glossy));
}
function toRGBA(pixels){
 const rgba=new Uint8Array(pixels.length*4);
 for(let i=0;i<pixels.length;i++){
  const c=pixels[i]===BLANK?BACKGROUND:pixels[i];
  rgba[4*i]=(c>>>16)&255;rgba[4*i+1]=(c>>>8)&255;rgba[4*i+2]=c&255;rgba[4*i+3]=255;
 }
 return rgba;
}
function shadeKernel(cam,instance,frame,base){
 let t=performance.now();
 const rays=new Uint32Array(frame.hits);let count=0;
 const pixels=new Uint32Array(cam.rays);pixels.fill(BLANK);
 for(let i=0;i<cam.rays;i++)if(frame.tags[i])rays[count++]=i;
 requireField(count===frame.hits,'hit count');
 let setupMs=performance.now()-t,shadeMs=0,inputMs=0,kernelMs=0,outputMs=0,batches=0;
 // Worst-case 512² rays: bound each chunk by the SAME fixed linear memory.
 const maxHits=Math.floor(instance.exports.memory.buffer.byteLength/(6*32)),e=cam.size/2000;
 for(let start=0;start<count;start+=maxHits){
  t=performance.now();const n=Math.min(maxHits,count-start),records=new Float64Array(n*6*4);
  for(let i=0;i<n;i++){
   const p=hitPoint(cam,rays[start+i],frame);
   for(let axis=0;axis<3;axis++)for(let sign=0;sign<2;sign++){
    const j=4*(6*i+2*axis+sign);
    for(let a=0;a<3;a++)records[j+a]=a!==axis?p[a]:sign===0?p[a]+e:p[a]-e;
   }
  }
  setupMs+=performance.now()-t;
  const batch=batchKernel(instance,records);batches++;
  inputMs+=batch.metrics.inputMs;kernelMs+=batch.metrics.kernelMs;outputMs+=batch.metrics.outputMs;
  t=performance.now();
  const v=batch.values;
  for(let i=0;i<n;i++){
   const j=6*i,normal=normalized3([finiteValue(v[j]-v[j+1]),finiteValue(v[j+2]-v[j+3]),finiteValue(v[j+4]-v[j+5])]);
   pixels[rays[start+i]]=shade3(normal,base);
  }
  shadeMs+=performance.now()-t;
 }
 t=performance.now();const rgba=toRGBA(pixels),packMs=performance.now()-t;
 return {pixels,rgba,metrics:{normalSetupMs:setupMs,normalBatches:batches,
  normalInputMs:inputMs,normalKernelMs:kernelMs,normalOutputMs:outputMs,shadeMs,packMs}};
}
function actualRender(q,view){
 const start=performance.now(),compiled=compileField(q.graph);let t=performance.now();
 const cam=makeCamera(view.size,q.resolution),cameraMs=performance.now()-t;
 const trace=traceKernel(cam,compiled.instance),img=shadeKernel(cam,compiled.instance,trace,view.base);
 return {pixels:img.pixels,rgba:img.rgba,cacheHit:compiled.cacheHit,
  renderMs:performance.now()-start,memory:compiled.instance.exports.memory.buffer.byteLength,
  metrics:{generateMs:compiled.generateMs,compileMs:compiled.compileMs,instantiateMs:compiled.instantiateMs,
    binaryBytes:compiled.binaryBytes,cameraMs,hits:trace.hits,ray:trace.metrics,shade:img.metrics}};
}
// Only used in the separately assembled benchmark worker, with one fixed
// actual typed graph's validated straight-line static JS reference.
function directBenchmark(q,view){
 requireField(BENCHMARK_ENABLED&&q.graph===benchmarkGraph,'direct comparator only for fixed audited graph');
 const start=performance.now(),cam=makeCamera(view.size,q.resolution),pixels=new Uint32Array(cam.rays);
 pixels.fill(BLANK);const fn=benchmarkDirectField,e=cam.size/2000;let hits=0;
 for(let ray=0;ray<cam.rays;ray++){
  const sample=t=>finiteValue(fn(coord(cam,ray,t,0),coord(cam,ray,t,1),coord(cam,ray,t,2)))<=0;
  let upper=cam.extent,lo=0,hit=false;
  if(sample(upper)){lo=upper;hit=true}
  else for(let k=1;k<=32;k++){
   const lower=cam.extent-(2*cam.extent)*k/32;
   if(sample(lower)){
    lo=lower;let hi=upper;
    for(let b=0;b<10;b++){const m=(lo+hi)/2;if(sample(m))lo=m;else hi=m}
    hit=true;break;
   }
   upper=lower;
  }
  if(hit){
   hits++;
   const [x,y,z]=[coord(cam,ray,lo,0),coord(cam,ray,lo,1),coord(cam,ray,lo,2)];
   const normal=normalized3([finiteValue(finiteValue(fn(x+e,y,z))-finiteValue(fn(x-e,y,z))),
    finiteValue(finiteValue(fn(x,y+e,z))-finiteValue(fn(x,y-e,z))),
    finiteValue(finiteValue(fn(x,y,z+e))-finiteValue(fn(x,y,z-e)))]);
   pixels[ray]=shade3(normal,view.base);
  }
 }
 return {pixels,rgba:toRGBA(pixels),renderMs:performance.now()-start,metrics:{hits}};
}
self.onmessage=async({data:m})=>{
 if(m?.op==='init'){self.postMessage({op:'ready',backend:'exact-f64'});return}
 const q=m?.request;
 if(active){self.postMessage({op:'result',request:q,ok:false,error:'analytic worker busy'});return}
 active=true;
 try{
  const benchmark=m.op==='bench'||m.op==='benchDirect';
  requireField(m.op==='render'||BENCHMARK_ENABLED&&benchmark,'unexpected worker operation');
  const view=validateRequest(q,benchmark);
  if(BENCHMARK_ENABLED&&m.delay>0)await new Promise(r=>setTimeout(r,Math.min(1000,Math.max(0,m.delay|0))));
  const result=m.op==='benchDirect'?directBenchmark(q,view):actualRender(q,view);
  requireField(result.rgba instanceof Uint8Array&&result.rgba.byteLength===4*q.resolution*q.resolution,'RGBA size mismatch');
  const {pixels,...out}=result;
  if(benchmark)self.postMessage({op:'result',request:q,ok:true,...out,pixels},[out.rgba.buffer,pixels.buffer]);
  else self.postMessage({op:'result',request:q,ok:true,...out},[out.rgba.buffer]);
 }catch(e){
  const fatal=e instanceof WebAssembly.RuntimeError;
  self.postMessage({op:'result',request:q,ok:false,fallback:e instanceof Fallback||fatal,fatal,error:String(e?.message||e).slice(0,512)});
 }finally{active=false}
};
