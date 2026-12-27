// Isolated CPU-only actual FIELD1 evaluator and spatial certificate study.
const dv=new DataView(new ArrayBuffer(8))
function bits(x){dv.setFloat64(0,x,true);return dv.getBigUint64(0,true)}
function f64(b){dv.setBigUint64(0,b,true);return dv.getFloat64(0,true)}
function runTape({tape,root}){let v=new Float64Array(tape.length);let constants=tape.map(a=>a[0]==='const'?f64(BigInt(a[1])):0);return (x,y,z)=>{
 for(let i=0;i<tape.length;i++){const [op,a,b]=tape[i];switch(op){
 case'coord':v[i]=a===0?x:a===1?y:z;break;case'const':v[i]=constants[i];break;
 case'abs':v[i]=Math.abs(v[a]);break;case'neg':v[i]=-v[a];break;case'square':v[i]=v[a]*v[a];break;case'cos':v[i]=Math.cos(v[a]);break;
 case'add':v[i]=v[a]+v[b];break;case'sub':v[i]=v[a]-v[b];break;case'mul':v[i]=v[a]*v[b];break;case'div':v[i]=v[a]/v[b];break;
 case'min':v[i]=v[a]<=v[b]?v[a]:v[b];break;case'max':v[i]=v[a]<=v[b]?v[b]:v[a];break;default:throw Error(op)
 }}return v[root]
}}
function emitJS({tape,root}){
 const fmt=x=>Object.is(x,-0)?'-0':String(x),v=i=>'v'+i;
 const lines=tape.map(([op,a,b],i)=>{
 let e;
 if(op==='coord')e=['x','y','z'][a];else if(op==='const'){const x=f64(BigInt(a));if(!Number.isFinite(x))throw Error('nonfinite literal');e=fmt(x);}
 else if(op==='abs'||op==='cos')e='Math.'+op+'('+v(a)+')';
 else if(op==='square')e=v(a)+'*'+v(a);else if(op==='neg')e='-'+v(a);
 else if(op==='min'||op==='max')e=v(a)+'<='+v(b)+'?'+(op==='min'?v(a)+':'+v(b):v(b)+':'+v(a));
 else if(op in {add:1,sub:1,mul:1,div:1})e=v(a)+({add:'+',sub:'-',mul:'*',div:'/'})[op]+v(b);else throw Error(op);
 return 'const '+v(i)+'='+e+';'
 });
 return Function('x','y','z',lines.join('\n')+'\nreturn '+v(root))
}
function down(x){if(!Number.isFinite(x))throw Error('nonfinite bound');return x===0?-Number.MIN_VALUE:f64(bits(x)+(x>0?-1n:1n))}
function up(x){if(!Number.isFinite(x))throw Error('nonfinite bound');return x===0?Number.MIN_VALUE:f64(bits(x)+(x>0?1n:-1n))}
function interval({tape,root},bounds,constRanges=null){
 let states=[],opCount=0;
 try{
  for(const [op,a,b] of tape){
   let l,h,r,q;
   if(op==='coord'){r=bounds[a]}
   else if(op==='const'){const x=f64(BigInt(a));if(!Number.isFinite(x))throw Error('bad const');r=constRanges?.[states.length]??[x,x]}
   else {
     opCount++;l=states[a];h=states[b];
     if(op==='abs'){r=l[0]>=0?l:l[1]<=0?[-l[1],-l[0]]:[0,Math.max(-l[0],l[1])]}
     else if(op==='neg'){r=[-l[1],-l[0]]}
     else if(op==='cos'){throw Error('cosine not certified by this study')}
     else if(op==='square'){let a=l[0]*l[0],b=l[1]*l[1];r=[l[0]<=0&&l[1]>=0?0:down(Math.min(a,b)),up(Math.max(a,b))]}
     else if(op==='add'){r=[down(l[0]+h[0]),up(l[1]+h[1])]}
     else if(op==='sub'){r=[down(l[0]-h[1]),up(l[1]-h[0])]}
     else if(op==='mul'||op==='div'){
       if(op==='div'&&h[0]<=0&&h[1]>=0)throw Error('zero interval divisor');
       q=l.flatMap(x=>h.map(y=>op==='mul'?x*y:x/y));
       r=[down(Math.min(...q)),up(Math.max(...q))];
     }
     else if(op==='min'){r=[Math.min(l[0],h[0]),Math.min(l[1],h[1])]}
     else if(op==='max'){r=[Math.max(l[0],h[0]),Math.max(l[1],h[1])]}
     else throw Error(op)
   }
   if(!Number.isFinite(r[0])||!Number.isFinite(r[1])||r[0]>r[1])throw Error('invalid bound');
   states.push(r)
  }
  return {r:states[root],opCount}
 }catch(e){return {r:null,opCount,reason:String(e)}}
}
function parseFIELD1(text,params){const ls=text.trimEnd().split(/\r?\n/);if(ls.shift()!=='FIELD1')throw Error('bad magic');const m=/^root ([0-9]+)$/.exec(ls.pop());if(!m)throw Error('missing root');const root=Number(m[1]),tape=[];if(ls.length>1024)throw Error('bounded study graph budget exceeded');
for(const line of ls){const [op,...args]=line.split(' ');const arity={coord:1,const:1,abs:1,cos:1,neg:1,square:1,add:2,sub:2,mul:2,div:2,min:2,max:2}[op];
if(!arity||args.length!==arity||!args.every(x=>/^\d+$/.test(x)))throw Error('bad instruction '+line);
const n=args.map(Number);if(op==='const'){const b=BigInt(args[0]);if(b<0n||b>0xffffffffffffffffn)throw Error('const out of range');tape.push([op,b.toString()])}
else{if(!n.every(Number.isSafeInteger)||op==='coord'&&n[0]>2||op!=='coord'&&n.some(x=>x>=tape.length))throw Error('bad operand '+line);tape.push([op,...n])}
}if(!Number.isSafeInteger(root)||root<0||root>=tape.length)throw Error('bad root');return {tape,root,params}
}
function toFIELD1(g){return 'FIELD1\n'+g.tape.map(a=>a.join(' ')).join('\n')+'\nroot '+g.root+'\n'}

const RES=96,STEPS=32,TILE=8,SLAB=4,DEPTHS=Math.ceil((STEPS+1)/SLAB),TILES=Math.ceil(RES/TILE),RAYS=RES*RES;
const CASES=[{name:'default',params:[30,3,12]},{name:'depth16',params:[30,3,16]},{name:'size36',params:[36,4,8]}];
function check(ok,msg){if(!ok)throw Error(msg)}
function camera(size){
 const extent=size*.95,side=size*1.52,pixel=side/RES;
 const D=[.577350269,.577350269,.577350269],R=[.707106781,-.707106781,0],U=[-.40824829,-.40824829,.81649658];
 const t=k=>k===0?extent:extent-(2*extent)*k/STEPS;
 function origin(i,j){const u=-side/2+(i+.5)*pixel,v=side/2-(j+.5)*pixel;return R.map((x,k)=>x*u+U[k]*v)}
 function point(o,t){return D.map((x,k)=>o[k]+x*t)}
 return {extent,t,origin,point}
}
function maskIndex(i,j,k){return ((Math.floor(j/TILE)*TILES)+Math.floor(i/TILE))*DEPTHS+Math.floor(k/SLAB)}
function sign(r){return r?.[0]>0?1:r?.[1]<=0?-1:0}
function buildMask(g,cam,ranges=null){
 const states=[];let intervalOps=0,outside=0,inside=0,unknownNumeric=0;
 for(let j0=0;j0<RES;j0+=TILE)for(let i0=0;i0<RES;i0+=TILE){
 const j1=Math.min(RES-1,j0+TILE-1),i1=Math.min(RES-1,i0+TILE-1);
 for(let k0=0;k0<=STEPS;k0+=SLAB){
 const k1=Math.min(STEPS,k0+SLAB-1),corners=[];
 for(const j of [j0,j1])for(const i of [i0,i1])for(const k of [k0,k1])corners.push(cam.point(cam.origin(i,j),cam.t(k)));
 // Finite orthographic per-coordinate calculation is monotone in i,j,k;
 // all extremes are attained among these exact original sample corners.
 const box=[0,1,2].map(axis=>[Math.min(...corners.map(p=>p[axis])),Math.max(...corners.map(p=>p[axis]))]);
 const q=interval(g,box,ranges);intervalOps+=q.opCount;
 if(!q.r)unknownNumeric++;
 const s=sign(q.r);if(s>0)outside++;if(s<0)inside++;
 states.push(q.r)
 }}
 check(states.length===TILES*TILES*DEPTHS,'bad mask dimensions');
 return {states,intervalOps,outside,inside,unknownNumeric,slabs:states.length}
}
function sampleOffset(i,j,k){return (((j*RES+i)*(STEPS+1))+k)*32}
function getRefView(bytes){return new DataView(bytes.buffer,bytes.byteOffset,bytes.byteLength)}
function verifySamples(g,cam,fn,bytes){
 check(bytes.byteLength===RAYS*(STEPS+1)*32,'bad reference samples size');
 const ref=getRefView(bytes),interpret=runTape(g);let n=0;
 for(let j=0;j<RES;j++)for(let i=0;i<RES;i++){
 const origin=cam.origin(i,j);
 for(let k=0;k<=STEPS;k++){
 const p=cam.point(origin,cam.t(k)),offset=sampleOffset(i,j,k);
 for(let axis=0;axis<3;axis++)check(bits(p[axis])===ref.getBigUint64(offset+axis*8,true),'coordinate bits differ from Lean '+i+','+j+','+k+','+axis);
 const direct=fn(...p),tape=interpret(...p),expected=ref.getBigUint64(offset+24,true);
 check(Number.isFinite(direct)&&bits(direct)===expected,'specialized scalar differs from Lean at '+i+','+j+','+k);
 check(bits(tape)===expected,'tape scalar differs from Lean at '+i+','+j+','+k);
 n++
 }}
 return n
}
function verifyMask(mask,refBytes){
 const ref=getRefView(refBytes);let checked=0;
 for(let j=0;j<RES;j++)for(let i=0;i<RES;i++)for(let k=0;k<=STEPS;k++){
 const r=mask.states[maskIndex(i,j,k)];if(!sign(r))continue;
 const v=ref.getFloat64(sampleOffset(i,j,k)+24,true);
 check(Number.isFinite(v)&&r[0]<=v&&v<=r[1],'certificate does not enclose actual Lean lattice value');
 checked++
 }
 return checked
}
function traceFrame(cam,fn,mask=null){
 const tags=new Uint8Array(RAYS),ts=new Float64Array(RAYS*2);
 let pointCalls=0,skipped=0,hits=0;
 for(let j=0;j<RES;j++)for(let i=0;i<RES;i++){
 const ray=j*RES+i,origin=cam.origin(i,j);let last=cam.t(0);
 for(let k=0;k<=STEPS;k++){
 const tt=cam.t(k),certificate=mask?sign(mask.states[maskIndex(i,j,k)]):0;
 let inside=false;
 if(certificate){inside=certificate<0;skipped++}
 else{const f=fn(...cam.point(origin,tt));pointCalls++;check(Number.isFinite(f),'nonfinite direct sample');inside=f<=0}
 if(inside){
 hits++;
 if(k===0){tags[ray]=1;ts[2*ray]=tt;break}
 let lo=tt,hi=last;
 for(let b=0;b<10;b++){
 const mid=(lo+hi)/2,f=fn(...cam.point(origin,mid));pointCalls++;
 check(Number.isFinite(f),'nonfinite direct refine');if(f<=0)lo=mid;else hi=mid
 }
 tags[ray]=2;ts[ray*2]=lo;ts[ray*2+1]=hi;break
 }
 last=tt
 }}
 return {tags,ts,hits,pointCalls,skipped}
}
function verifyBrackets(cam,frame,refBytes){
 check(refBytes.byteLength===RAYS*49,'bad bracket byte size');
 const ref=getRefView(refBytes);
 for(let j=0;j<RES;j++)for(let i=0;i<RES;i++){
 const idx=j*RES+i,o=idx*49,tag=frame.tags[idx];
 check(tag===ref.getUint8(o),'Lean ray tag differs at '+i+','+j);
 const origin=cam.origin(i,j);
 for(let end=0;end<2;end++){
 const has=end===0?tag>0:tag===2;
 const p=has?cam.point(origin,frame.ts[2*idx+end]):[0,0,0];
 for(let axis=0;axis<3;axis++)check(bits(p[axis])===ref.getBigUint64(o+1+end*24+axis*8,true),'Lean bracket point bits differ at '+i+','+j+','+end+','+axis)
 }}
 return RAYS
}
function makeEnvelope(a,b){
 check(a.root===b.root&&a.tape.length===b.tape.length&&Object.is(a.params[0],b.params[0]),'different field topology or camera');
 let changingLiteralSlots=0;
 const ranges=a.tape.map((p,i)=>{
 const q=b.tape[i];check(p[0]===q[0],'different field op '+i);
 if(p[0]==='const'){
 const u=f64(BigInt(p[1])),v=f64(BigInt(q[1]));check(Number.isFinite(u)&&Number.isFinite(v),'nonfinite envelope literal');
 if(!Object.is(u,v))changingLiteralSlots++;
 return [Math.min(u,v),Math.max(u,v)]
 }
 check(p.join(' ')===q.join(' '),'different ordered graph operands '+i);return null
 });
 check(changingLiteralSlots>0,'parameter edit changed no actual literal slot');
 return {ranges,changingLiteralSlots}
}
function acceptsEnvelope(template,candidate,ranges){
 if(template.root!==candidate.root||template.tape.length!==candidate.tape.length||template.params[0]!==candidate.params[0])return false;
 for(let i=0;i<template.tape.length;i++){
 const p=template.tape[i],q=candidate.tape[i];
 if(p[0]!==q[0])return false;
 if(p[0]==='const'){const x=f64(BigInt(q[1])),r=ranges[i];if(!r||!Number.isFinite(x)||x<r[0]||x>r[1])return false}
 else if(p.join(' ')!==q.join(' '))return false
 }
 return true
}
function timedCase(c,graph,refSamples,refBrackets,now){
 const cam=camera(c.params[0]),begin=now(),fn=emitJS(graph),compileMs=now()-begin;
 // Read-only validation and point counts, excluded from timing.
 const samplesChecked=verifySamples(graph,cam,fn,refSamples);
 const mask=buildMask(graph,cam),certifiedLatticeChecks=verifyMask(mask,refSamples);
 const direct=traceFrame(cam,fn),sparse=traceFrame(cam,fn,mask);
 verifyBrackets(cam,direct,refBrackets);verifyBrackets(cam,sparse,refBrackets);
 check(mask.outside>0&&mask.inside>0&&mask.unknownNumeric===0,'fixture did not exercise both finite classifications');
 check(sparse.pointCalls<direct.pointCalls&&direct.pointCalls-sparse.pointCalls===sparse.skipped,'classification did not eliminate exact point calls');
 // Warm both routes. Seven alternating pairs reduce obvious order bias.
 // Use the same specialized evaluator in both. Rebuild the mask on every
 // slab route, including cold classification cost; never time verification.
 for(let warm=0;warm<3;warm++){
 traceFrame(cam,fn);
 traceFrame(cam,fn,buildMask(graph,cam))
 }
 const directMs=[],slabMs=[],maskMs=[],slabTraceMs=[],retainedMaskTraceMs=[];
 function d(){const t=now(),result=traceFrame(cam,fn);directMs.push(now()-t);check(result.pointCalls===direct.pointCalls&&result.hits===direct.hits,'direct instability')}
 function s(){const t=now(),m=buildMask(graph,cam),u=now(),result=traceFrame(cam,fn,m),v=now();slabMs.push(v-t);maskMs.push(u-t);slabTraceMs.push(v-u);check(result.pointCalls===sparse.pointCalls&&result.hits===direct.hits,'slab instability')}
 for(let k=0;k<7;k++){if(k%2){s();d()}else{d();s()}}
 for(let k=0;k<7;k++){const t=now(),result=traceFrame(cam,fn,mask);retainedMaskTraceMs.push(now()-t);check(result.pointCalls===sparse.pointCalls,'retained instability')}
 const quantiles=a=>{const sorted=[...a].sort((x,y)=>x-y);return {median:sorted[3],range:[sorted[0],sorted[6]],runs:a}};
 return {
 report:{name:c.name,params:c.params,tapeWords:graph.tape.length,arithmeticNodes:graph.tape.filter(x=>x[0]!=='coord'&&x[0]!=='const').length,
 samplesChecked,bracketsChecked:RAYS*2,hits:direct.hits,certifiedLatticeChecks,slabs:mask.slabs,outsideSlabs:mask.outside,insideSlabs:mask.inside,unknownNumeric:mask.unknownNumeric,intervalOps:mask.intervalOps,
 directPointCalls:direct.pointCalls,sparsePointCalls:sparse.pointCalls,eliminatedPointCalls:sparse.skipped,compileMs,
 timingMs:{direct:quantiles(directMs),slabIncludingMask:quantiles(slabMs),mask:quantiles(maskMs),slabTrace:quantiles(slabTraceMs),retainedMaskTrace:quantiles(retainedMaskTraceMs)}},
 state:{graph,cam,fn,mask,refSamples,refBrackets}}
}
function parameterEnvelope(old,next,other){
 const a=old.graph,b=next.graph,e=makeEnvelope(a,b);
 check(acceptsEnvelope(a,a,e.ranges)&&acceptsEnvelope(a,b,e.ranges),'envelope rejected endpoints');
 check(!acceptsEnvelope(a,other.graph,e.ranges),'changed camera must invalidate envelope');
 const tampered={...b,tape:b.tape.map(x=>[...x])};
 const changed=tampered.tape.findIndex((x,i)=>x[0]==='const'&&e.ranges[i][0]!==e.ranges[i][1]);
 tampered.tape[changed][1]=bits(e.ranges[changed][1]+1).toString();
 check(!acceptsEnvelope(a,tampered,e.ranges),'out-of-range literal must invalidate mask');
 const altered={...b,tape:b.tape.map(x=>[...x])};
 const binary=altered.tape.findIndex(x=>x.length===3&&x[1]!==x[2]);
 const v=altered.tape[binary];[v[1],v[2]]=[v[2],v[1]];
 check(!acceptsEnvelope(a,altered,e.ranges),'changed ordered graph must invalidate mask');
 const robust=buildMask(a,old.cam,e.ranges);
 const checkedOld=verifyMask(robust,old.refSamples),checkedNew=verifyMask(robust,next.refSamples);
 const oldResult=traceFrame(old.cam,old.fn,robust),newResult=traceFrame(next.cam,next.fn,robust);
 verifyBrackets(old.cam,oldResult,old.refBrackets);verifyBrackets(next.cam,newResult,next.refBrackets);
 check(robust.inside+robust.outside>0&&robust.unknownNumeric===0,'no finite robust certificates');
 return {changingLiteralSlots:e.changingLiteralSlots,literalRanges:e.ranges.map((r,i)=>r&&r[0]!==r[1]?{slot:i,low:r[0],high:r[1]}:null).filter(Boolean),
 slabs:robust.slabs,oldCertain:old.mask.inside+old.mask.outside,newCertain:next.mask.inside+next.mask.outside,
 reusableOutside:robust.outside,reusableInside:robust.inside,reusableCertain:robust.inside+robust.outside,
 exactLeanEndpointChecks:checkedOld+checkedNew,oldPointCalls:oldResult.pointCalls,newPointCalls:newResult.pointCalls,
 endpointBracketsChecked:RAYS*2,changedCameraRejected:true,outsideRangeRejected:true,orderedTopologyChangeRejected:true};
}
function negativeControls(){
 const p=[[-1,1],[-1,1],[-1,1]];
 const bad={tape:[['const',bits(1).toString()],['coord',0],['div',0,1]],root:2};
 check(interval(bad,p).r===null,'zero-crossing divisor must produce unknown');
 const trig={tape:[['coord',0],['cos',0]],root:1};
 check(interval(trig,p).r===null,'cos not certified');
 const inf={tape:[['const',bits(Infinity).toString()]],root:0};
 check(interval(inf,p).r===null,'nonfinite literal not certified');
 const tie=parseFIELD1('FIELD1\ncoord 0\ncoord 1\nmax 0 1\nroot 2\n',[30,3,12]);
 check(Object.is(emitJS(tie)(0,-0,0),-0),'ordered Float max ties preserve signed zero');
 return true
}

const api={parseFIELD1,toFIELD1,emitJS,runTape,camera,traceFrame,buildMask,verifySamples,verifyMask,verifyBrackets,timedCase,parameterEnvelope,negativeControls,bits,RES,STEPS,CASES};
module.exports=api;
if(require.main===module){
 const fs=require('node:fs'),path=require('node:path'),os=require('node:os'),{performance}=require('node:perf_hooks');
 const folder=process.argv[2]||'slab-evidence';negativeControls();
 const all=CASES.map(c=>{
 const dir=path.join(folder,c.name),field=fs.readFileSync(path.join(dir,'field.txt'),'utf8');
 const g=parseFIELD1(field,c.params);
 const result=timedCase(c,g,fs.readFileSync(path.join(dir,'samples.bin')),fs.readFileSync(path.join(dir,'brackets.bin')),()=>performance.now());
 console.log(JSON.stringify(result.report));return result
 });
 const envelope=parameterEnvelope(all[0].state,all[1].state,all[2].state);
 const evidence={verified:true,node:process.version,v8:process.versions.v8,system:{platform:process.platform,arch:process.arch,cpu:os.cpus()[0]?.model},
 source:'actual CamExport.eval / Symbolic.exportExpr / CAD.traceChecked; no GID parser in JS',
 resolution:RES,coarseSteps:STEPS,refinementSteps:10,tile:TILE,depthSlab:SLAB,
 negativeControls:true,cases:all.map(x=>x.report),parameterEnvelope:envelope,
 scope:'sampled analytic preview only, actual tested finite F64 ops; no manufacturing, GPU or continuous-intersection certificate'};
 fs.writeFileSync(path.join(folder,'verified.json'),JSON.stringify(evidence,null,2)+'\n');
 console.log(JSON.stringify(evidence))
}
