'use strict';
const fs=require('node:fs'),path=require('node:path'),os=require('node:os'),crypto=require('node:crypto');
const {performance}=require('node:perf_hooks');
require('./sweep-core.js');
const S=globalThis.ProgredSweepStudy,{check,bits,f64,RowCache,build,camera,coordinate,raster}=S;
if(process.argv[2]==='--self-test'){console.log(JSON.stringify(S.selfTest()));process.exit(0)}
const evidence=path.resolve(process.argv[2]),kernelPath=path.resolve(process.argv[3]);
const {emitWasm}=require(kernelPath);
const CASES=['default','density10','depth16'],RES=[96,160];
const sha=b=>crypto.createHash('sha256').update(b).digest('hex');
const byteView=x=>Buffer.from(x.buffer,x.byteOffset,x.byteLength);
const same=(a,b)=>byteView(a).equals(byteView(b));
const dv=b=>new DataView(b.buffer,b.byteOffset,b.byteLength);
const read=(folder,n)=>fs.readFileSync(path.join(folder,n));
function measure(f){const t=performance.now(),v=f();return {v,ms:performance.now()-t}}
function metric(a){const xs=[...a].sort((a,b)=>a-b);return {allMs:a,medianMs:xs[Math.floor(xs.length/2)],minMs:xs[0],maxMs:xs[xs.length-1]}}
function compile(binary){
 check(WebAssembly.validate(binary),'base kernel binary validation');
 const module=new WebAssembly.Module(binary);
 check(WebAssembly.Module.imports(module).length===0,'unexpected base imports');
 const inst=new WebAssembly.Instance(module,{});
 check(typeof inst.exports.field==='function','base field export');
 return inst.exports.field;
}
function verifySamples(base,scene,folder,meta){
 const r=dv(read(folder,'samples.bin'));check(r.byteLength===meta.points*48,'actual reference samples');
 for(let i=0;i<meta.points;i++){
  const at=i*48,x=r.getFloat64(at,true),y=r.getFloat64(at+8,true),z=r.getFloat64(at+16,true);
  const b=r.getBigUint64(at+24,true),s=r.getBigUint64(at+32,true),c=r.getBigUint64(at+40,true);
  check(bits(base(x,y,z))===b,'actual Lean base field bits '+i);
  check(bits(scene.flatRaw(x,y,z))===s&&bits(scene.treeRaw(x,y,z))===s,'actual Lean raw sweep bits '+i);
  check(bits(scene.flatValue(x,y,z))===c&&bits(scene.treeValue(x,y,z))===c,'actual Lean final CSG bits '+i);
  const inside=f64(c)<=0;
  check(scene.flatInside(x,y,z)===inside&&scene.treeInside(x,y,z)===inside,'actual Lean inclusive sign '+i);
 }
 return meta.points;
}
function verifyReference(frame,cam,folder){
 const r=dv(read(folder,'brackets.bin')),p=dv(read(folder,'pixels.bin')),rays=cam.res*cam.res;
 check(r.byteLength===rays*49&&p.byteLength===rays*8,'actual low resolution bytes');
 for(let i=0;i<rays;i++){
  const tag=r.getUint8(i*49);check(tag===frame.tags[i],'actual Lean ray tag '+i);
  for(let e=0;e<2;e++)for(let axis=0;axis<3;axis++){
   const has=e===0?tag>0:tag===2;
   const v=has?coordinate(cam,i,frame.ts[2*i+e],axis):0;
   check(bits(v)===r.getBigUint64(i*49+1+e*24+axis*8,true),'actual Lean ray bracket bits '+i+','+e+','+axis);
  }check(BigInt(frame.pixels[i])===p.getBigUint64(i*8,true),'actual Lean packed raster '+i);
 }
 return rays;
}
function sameFrame(a,b,tag){
 for(const k of ['tags','ts','pixels','rgba'])check(same(a[k],b[k]),tag+' frame differs: '+k);
 check(a.hits===b.hits,tag+' hits differ');
}
function renderTimed(scene,cam,color,mode){
 scene.reset();
 const f=measure(()=>mode==='flat'?raster(cam,scene.flatInside,scene.flatValue,color):raster(cam,scene.treeInside,scene.treeValue,color));
 return {frame:f.v,ms:f.ms,stats:scene.statistics()};
}
function pngPlaceholder(){/* PNGs encoded by Python evidence script, not a rendering backend. */}
const cache=new RowCache(),entries=[],framesByCase=new Map(),dataByCase=new Map();
for(const name of CASES){
 const folder=path.join(evidence,name),meta=JSON.parse(read(folder,'meta.json'));
 const size=f64(meta.sizeBits),buf=read(folder,'sweeps.bin'),colorBytes=dv(read(folder,'color.bin'));
 const color=[0,8,16].map(a=>colorBytes.getFloat64(a,true));
 const generate=measure(()=>emitWasm(read(folder,'field.txt').toString('utf8')));
 fs.writeFileSync(path.join(folder,'base.wasm'),generate.v);
 const compileTime=measure(()=>compile(generate.v)),base=compileTime.v;
 const setup=measure(()=>build(buf,meta.rowCounts,base,cache)),scene=setup.v;
 check(scene.segments===meta.segments,'actual segment count');
 const setupInfo={ms:setup.ms,rows:meta.rowCounts.length,rowHits:scene.hits,rowMisses:scene.misses,
  cacheEntries:scene.cacheEntries,cacheRawBytes:scene.cacheRawBytes,
  segments:scene.segments,sweepBytes:buf.length,baseWasmBytes:generate.v.length,
  baseGenerationMs:generate.ms,baseCompileMs:compileTime.ms};
 console.log(name,'setup',JSON.stringify(setupInfo));
 const points=verifySamples(base,scene,folder,meta);
 const low=camera(size,meta.resolution),flatLo=renderTimed(scene,low,color,'flat'),treeLo=renderTimed(scene,low,color,'tree');
 sameFrame(flatLo.frame,treeLo.frame,name+' 16');
 const referenceRays=verifyReference(treeLo.frame,low,folder);
 verifyReference(flatLo.frame,low,folder);
 const small={resolution:meta.resolution,flatMs:flatLo.ms,treeMs:treeLo.ms,
  flatStats:flatLo.stats,treeStats:treeLo.stats,referenceRays};
 console.log(name,'native exact parity',JSON.stringify({points,small}));
 const levels=[];
 for(const res of RES){
  const cam=camera(size,res);
  // Same camera, base kernel, fixed 32+10 ray samples and shade arithmetic.
  // The 96 reference is a real full flat capsule loop, not extrapolated.
  // Both variants share the sign shortcut and first-negative early exit.
  const flat=res===96?renderTimed(scene,cam,color,'flat'):null;
  const ms=[];let tree;
  for(let n=0;n<3;n++){tree=renderTimed(scene,cam,color,'tree');ms.push(tree.ms)}
  if(flat)sameFrame(flat.frame,tree.frame,name+' '+res);
  const rgbaSha=sha(tree.frame.rgba);
  fs.writeFileSync(path.join(folder,'image-'+res+'.rgba'),tree.frame.rgba);
  const level={resolution:res,flatMs:flat?.ms??null,flatStats:flat?.stats??null,
   tree:metric(ms),treeStats:tree.stats,flatParity:!!flat,rgbaSha,hits:tree.frame.hits};
  levels.push(level);
  console.log(name,'render',JSON.stringify(level));
  if(res===96)framesByCase.set(name,tree.frame);
 }
 dataByCase.set(name,{meta,size,buf,color,base});
 const result={name,points,setup:setupInfo,small,levels};entries.push(result);
 fs.writeFileSync(path.join(folder,'node-verified.json'),JSON.stringify(result,null,2));
}
// Exact undo, and actual geometry row reuse independent of scene material.
const d=dataByCase.get('default'),undoSetup=measure(()=>build(d.buf,d.meta.rowCounts,d.base,cache)),undo=undoSetup.v;
check(undo.misses===0&&undo.hits===d.meta.rowCounts.length,'undo must retain all exact rows');
const image=renderTimed(undo,camera(d.size,96),d.color,'tree');
sameFrame(image.frame,framesByCase.get('default'),'undo');
const brass=[.88,.68,.32],mat=renderTimed(undo,camera(d.size,16),brass,'tree'),
 matFlat=renderTimed(undo,camera(d.size,16),brass,'flat');
sameFrame(mat.frame,matFlat.frame,'material-only');
check(!same(mat.frame.rgba,renderTimed(undo,camera(d.size,16),d.color,'tree').frame.rgba),'expected changed color');
const undoInfo={rows:undo.hits,setupMs:undoSetup.ms,renderMs:image.ms,exactUndo:true,materialParity:true};
const report={verified:true,cpu:os.cpus()[0].model,node:process.version,cases:entries,undo:undoInfo};
fs.writeFileSync(path.join(evidence,'verified.json'),JSON.stringify(report,null,2));
console.log(JSON.stringify(report,null,2));
