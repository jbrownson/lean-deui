'use strict';
// Exact F64 residual-bound BVH for independent ideal swept-ball rows.
// No generated cutter tape, no approximate SDF/distance stepping,
// no arbitrary JS eval or machine/fixture/shank model.
(function(g){
const MAX_COORD=1e6,MAX_ROWS=4096,MAX_SEGMENTS=100000,RECORD=56;
const D=[.577350269,.577350269,.577350269],R=[.707106781,-.707106781,0],
 U=[-.40824829,-.40824829,.81649658],BLANK=0x1000000,BACKGROUND=0x151d2c;
const min=(a,b)=>a<=b?a:b,max=(a,b)=>a<=b?b:a;
const check=(v,msg)=>{if(!v)throw Error(msg)};
const valid=x=>Number.isFinite(x)&&Math.abs(x)<=MAX_COORD;
function point(x,y,z){check(valid(x)&&valid(y)&&valid(z),'query outside finite certified-domain guard')}
function finite(x){check(Number.isFinite(x),'nonfinite actual field');return x}
const dot=(x,y,z)=>(x*x+y*y)+z*z;
const mem=new DataView(new ArrayBuffer(8));
function bits(x){mem.setFloat64(0,x,true);return mem.getBigUint64(0,true)}
function f64(x){mem.setBigUint64(0,BigInt(x),true);return mem.getFloat64(0,true)}
function hex(a){let s='';for(let i=0;i<a.length;i++)s+=a[i].toString(16).padStart(2,'0');return s}
function segment(v,i){
 const ax=v[0],ay=v[1],az=v[2],bx=v[3],by=v[4],bz=v[5],radius=v[6];
 check(v.every(valid)&&radius>0,'invalid swept-ball record');
 // Exactly CAD.Point.segmentDistanceSquared, with query-independent
 // operations precomputed in the same order (no FMA, no regrouping).
 const dx=bx+ax*(-1),dy=by+ay*(-1),dz=bz+az*(-1),den=dot(dx,dy,dz);
 check(Number.isFinite(den),'nonfinite segment denominator');
 const a=[ax,ay,az],d=[dx,dy,dz];
 return {ax,ay,az,dx,dy,dz,den,radius,i,center:[(ax+bx)/2,(ay+by)/2,(az+bz)/2],
  bounds:{alo:a,ahi:a,dlo:d,dhi:d,radius}};
}
function value(s,x,y,z){
 const qx=x+s.ax*(-1),qy=y+s.ay*(-1),qz=z+s.az*(-1);
 const t=s.den>0?max(0,min(1,((qx*s.dx+qy*s.dy)+qz*s.dz)/s.den)):0;
 if(!(t>=0&&t<=1))throw Error('invalid actual clamped segment parameter');
 const xx=qx+s.dx*(-t),yy=qy+s.dy*(-t),zz=qz+s.dz*(-t);
 return Math.sqrt(dot(xx,yy,zz))-s.radius;
}
function bounds(items){
 const alo=[Infinity,Infinity,Infinity],ahi=[-Infinity,-Infinity,-Infinity],
  dlo=[Infinity,Infinity,Infinity],dhi=[-Infinity,-Infinity,-Infinity];let radius=0;
 for(const item of items){const b=item.bounds;
  for(let i=0;i<3;i++){alo[i]=min(alo[i],b.alo[i]);ahi[i]=max(ahi[i],b.ahi[i]);
   dlo[i]=min(dlo[i],b.dlo[i]);dhi[i]=max(dhi[i],b.dhi[i]);}
  radius=max(radius,b.radius);
 }
 return {alo,ahi,dlo,dhi,radius};
}
function node(items,leafSize,kind){
 if(!items.length)return null;
 const b=bounds(items);
 // Precompute extrema of delta*(-t): t is clamped into [0,1].
 const minus=[min(0,-b.dhi[0]),min(0,-b.dhi[1]),min(0,-b.dhi[2])],
  plus=[max(0,-b.dlo[0]),max(0,-b.dlo[1]),max(0,-b.dlo[2])];
 const n={bounds:b,minus,plus,kind,items:null,left:null,right:null};
 if(items.length<=leafSize){n.items=items;return n}
 let axis=0,best=-1;
 for(let i=0;i<3;i++){let lo=Infinity,hi=-Infinity;
  for(const item of items){lo=min(lo,item.center[i]);hi=max(hi,item.center[i])}
  if(hi-lo>best){best=hi-lo;axis=i}
 }
 // Sorting affects only visitation, never the ordered min/tie semantics.
 const sorted=items.slice().sort((a,b)=>a.center[axis]-b.center[axis]||a.i-b.i);
 const mid=sorted.length>>>1;
 n.left=node(sorted.slice(0,mid),leafSize,kind);n.right=node(sorted.slice(mid),leafSize,kind);
 return n;
}
function absLower(p,lo,hi,minus,plus){
 const l=(p+(-hi))+minus,h=(p+(-lo))+plus;
 if(!(l<=h))throw Error('invalid residual interval');
 // Rounding-to-nearest addition/multiplication are monotone in these
 // finite bounds. The lower abs is bounded by the actual computed d.
 return l>0?l:h<0?-h:0;
}
function lower(n,x,y,z){
 const b=n.bounds,m=n.minus,p=n.plus;
 const a=absLower(x,b.alo[0],b.ahi[0],m[0],p[0]),
  c=absLower(y,b.alo[1],b.ahi[1],m[1],p[1]),
  d=absLower(z,b.alo[2],b.ahi[2],m[2],p[2]);
 return Math.sqrt(dot(a,c,d))-b.radius;
}
function parseRow(bytes){
 const view=new DataView(bytes.buffer,bytes.byteOffset,bytes.byteLength),segments=[];
 for(let k=0;k<bytes.length/RECORD;k++){
  const v=[];for(let i=0;i<7;i++)v.push(view.getFloat64(k*RECORD+i*8,true));
  segments.push(segment(v,k));
 }
 const root=node(segments,8,'segment');
 return {segments,root,rawBytes:bytes.byteLength};
}
class RowCache{
 constructor(maxRows=1024,maxRaw=8*1024*1024){
  check(Number.isInteger(maxRows)&&maxRows>0&&Number.isInteger(maxRaw)&&maxRaw>=0,'cache bounds');
  this.maxRows=maxRows;this.maxRaw=maxRaw;this.rawBytes=0;this.entries=new Map();
 }
 get(bytes){
  // Full immutable bit string, not a hash-only identity. Includes all actual
  // world centre coordinates, segment order, radius and signed-zero bits.
  const key=hex(bytes),old=this.entries.get(key);
  if(old){this.entries.delete(key);this.entries.set(key,old);return [old,true]}
  const row=parseRow(bytes);
  if(row.rawBytes<=this.maxRaw){
   this.entries.set(key,row);this.rawBytes+=row.rawBytes;
   while(this.entries.size>this.maxRows||this.rawBytes>this.maxRaw){
    const k=this.entries.keys().next().value;this.rawBytes-=this.entries.get(k).rawBytes;this.entries.delete(k);
   }
  }
  return [row,false];
 }
}
function statistics(){return {fieldCalls:0,membershipCalls:0,baseReject:0,nodes:0,segments:0}}
function build(bytes,counts,base,cache=new RowCache()){
 check(bytes instanceof Uint8Array&&Array.isArray(counts)&&counts.length<=MAX_ROWS,'invalid row payload');
 check(typeof base==='function','base field required');
 let size=0;for(const n of counts){check(Number.isSafeInteger(n)&&n>=0&&n<=MAX_SEGMENTS,'invalid row length');size+=n}
 check(size<=MAX_SEGMENTS&&bytes.byteLength===size*RECORD,'bounded exact sweep payload length');
 let offset=0,hits=0,misses=0,index=0;
 const items=[],flat=[];
 for(let i=0;i<counts.length;i++){
  const n=counts[i],part=bytes.subarray(offset,offset+n*RECORD);offset+=n*RECORD;
  if(!n)continue;
  const [row,hit]=cache.get(part);if(hit)hits++;else misses++;
  const b=row.root.bounds;
  items.push({row,offset:index,i,bounds:b,center:b.alo.map((x,k)=>(x+b.ahi[k])/2)});
  index+=n;
  // Ordered refs; cached row nodes do not contain mutable world ordinals.
  for(const s of row.segments)flat.push(s);
 }
 const root=node(items,2,'row');
 let stats=statistics();
 function update(best,v,index){
  // Lean min chooses the first argument on equality. Retain original
  // global segment order even though traversal reorders spatially.
  if(v<best.v||(v===best.v&&index<best.index)){best.v=v;best.index=index}
 }
 function walk(n,lb,x,y,z,best,offset){
  stats.nodes++;
  if(lb>best.v)return; // strict, including signed-zero/tie preservation
  if(n.items){
   if(n.kind==='segment'){
    for(const s of n.items){stats.segments++;update(best,value(s,x,y,z),offset+s.i)}
   }else{
    for(const item of n.items){const c=item.row.root;walk(c,lower(c,x,y,z),x,y,z,best,item.offset)}
   }return;
  }
  const a=lower(n.left,x,y,z),b=lower(n.right,x,y,z);
  if(a<=b){walk(n.left,a,x,y,z,best,offset);walk(n.right,b,x,y,z,best,offset)}
  else{walk(n.right,b,x,y,z,best,offset);walk(n.left,a,x,y,z,best,offset)}
 }
 function hasNegative(n,lb,x,y,z){
  stats.nodes++;
  if(lb>=0)return false; // exact cutter boundary is retained by max(base,-sweep)<=0
  if(n.items){
   if(n.kind==='segment'){
    for(const s of n.items){stats.segments++;if(value(s,x,y,z)<0)return true}
   }else{
    for(const item of n.items){const c=item.row.root;if(hasNegative(c,lower(c,x,y,z),x,y,z))return true}
   }return false;
  }
  const a=lower(n.left,x,y,z),b=lower(n.right,x,y,z);
  return a<=b?(hasNegative(n.left,a,x,y,z)||hasNegative(n.right,b,x,y,z)):
    (hasNegative(n.right,b,x,y,z)||hasNegative(n.left,a,x,y,z));
 }
 function flatRaw(x,y,z){
  point(x,y,z);let best=Infinity;
  for(const s of flat){stats.segments++;best=min(best,value(s,x,y,z))}return best;
 }
 function treeRaw(x,y,z){
  point(x,y,z);const best={v:Infinity,index:Infinity};
  if(root)walk(root,lower(root,x,y,z),x,y,z,best,0);return best.v;
 }
 function flatValue(x,y,z){stats.fieldCalls++;return max(finite(base(x,y,z)),-flatRaw(x,y,z))}
 function treeValue(x,y,z){
  stats.fieldCalls++;point(x,y,z);const b=finite(base(x,y,z)),best={v:-b,index:Infinity};
  // We require the exact CSG value, not a distance to the nearest ball
  // when it cannot affect max(base,-min). Strict prune preserves ties.
  if(root)walk(root,lower(root,x,y,z),x,y,z,best,0);
  return best.index===Infinity?b:max(b,-best.v);
 }
 function flatInside(x,y,z){
  stats.membershipCalls++;point(x,y,z);
  if(finite(base(x,y,z))>0){stats.baseReject++;return false}
  for(const s of flat){stats.segments++;if(value(s,x,y,z)<0)return false}
  return true;
 }
 function treeInside(x,y,z){
  stats.membershipCalls++;point(x,y,z);
  if(finite(base(x,y,z))>0){stats.baseReject++;return false}
  return !root||!hasNegative(root,lower(root,x,y,z),x,y,z);
 }
 return {flatRaw,treeRaw,flatValue,treeValue,flatInside,treeInside,
  root,flat,rows:items,hits,misses,segments:size,cacheEntries:cache.entries.size,cacheRawBytes:cache.rawBytes,
  reset(){stats=statistics()},statistics(){return {...stats}}};
}
function camera(size,res){
 check(valid(size)&&size>0&&Number.isInteger(res)&&res>0&&res<=160,'bounded CAD render camera');
 const extent=size*.95,side=size*1.52,pixel=side/res,origins=new Float64Array(res*res*3);
 for(let j=0;j<res;j++)for(let i=0;i<res;i++){
  const u=-side/2+(i+.5)*pixel,v=side/2-(j+.5)*pixel,k=(j*res+i)*3;
  for(let a=0;a<3;a++)origins[k+a]=R[a]*u+U[a]*v;
 }
 return {size,res,extent,origins};
}
function coordinate(cam,ray,t,axis){return cam.origins[3*ray+axis]+D[axis]*t}
function trace(cam,inside){
 const rays=cam.res*cam.res,tags=new Uint8Array(rays),ts=new Float64Array(rays*2);let hits=0,calls=0;
 for(let ray=0;ray<rays;ray++){
  let upper=cam.extent;
  const test=t=>{calls++;return inside(coordinate(cam,ray,t,0),coordinate(cam,ray,t,1),coordinate(cam,ray,t,2))};
  if(test(upper)){tags[ray]=1;ts[2*ray]=upper;hits++;continue}
  for(let k=1;k<=32;k++){
   const lower=cam.extent-(2*cam.extent)*k/32;
   if(test(lower)){
    let lo=lower,hi=upper;
    for(let b=0;b<10;b++){const mid=(lo+hi)/2;if(test(mid))lo=mid;else hi=mid}
    tags[ray]=2;ts[2*ray]=lo;ts[2*ray+1]=hi;hits++;break;
   }upper=lower;
  }
 }return {tags,ts,hits,calls};
}
function normalized(v){const length=finite(Math.sqrt(finite(dot(v[0],v[1],v[2]))));
 return length>0?v.map(x=>finite(x*(1/length))):[0,0,1]}
const LIGHT=normalized([.25,.55,.85]),HALF=normalized(LIGHT.map((x,i)=>x+D[i]));
function pack(n,base){
 const diffuse=max(0,finite((n[0]*LIGHT[0]+n[1]*LIGHT[1])+n[2]*LIGHT[2])),
  spec=max(0,finite((n[0]*HALF[0]+n[1]*HALF[1])+n[2]*HALF[2]));
 const glossy=spec*spec*spec*spec*spec*spec*spec*spec,intensity=.22+.70*diffuse;
 const rgb=base.map(x=>Math.trunc(max(0,min(255,finite((x*intensity+.24*glossy)*255)))));
 return rgb[0]*65536+rgb[1]*256+rgb[2];
}
function raster(cam,inside,field,color){
 const f=trace(cam,inside),pixels=new Uint32Array(cam.res*cam.res);pixels.fill(BLANK);const e=cam.size/2000;
 for(let i=0;i<pixels.length;i++)if(f.tags[i]){
  const x=coordinate(cam,i,f.ts[2*i],0),y=coordinate(cam,i,f.ts[2*i],1),z=coordinate(cam,i,f.ts[2*i],2);
  const n=normalized([finite(field(x+e,y,z)-field(x-e,y,z)),
   finite(field(x,y+e,z)-field(x,y-e,z)),finite(field(x,y,z+e)-field(x,y,z-e))]);
  pixels[i]=pack(n,color);
 }
 const rgba=new Uint8Array(pixels.length*4);
 for(let i=0;i<pixels.length;i++){const c=pixels[i]===BLANK?BACKGROUND:pixels[i];rgba[i*4]=(c>>>16)&255;rgba[i*4+1]=(c>>>8)&255;rgba[i*4+2]=c&255;rgba[i*4+3]=255}
 return {...f,pixels,rgba};
}
function encode(rows){
 const counts=rows.map(r=>r.length),bytes=new Uint8Array(counts.reduce((a,b)=>a+b,0)*RECORD),dv=new DataView(bytes.buffer);let at=0;
 for(const r of rows)for(const v of r){check(v.length===7,'test segment');for(const x of v){dv.setFloat64(at,x,true);at+=8}}
 return {counts,bytes};
}
function selfTest(){
 const values=[
 [[0,-0,0,0,0,0,1],[1,2,3,1,2,3,.25],[1,2,3,4,5,6,1]],
 [[5,-5,1,-5,5,1,.75],[1e6,1e6,-1e6,-1e6,-1e6,1e6,2]],
 [[0,0,0,Number.MIN_VALUE,0,0,Number.MIN_VALUE],[0,0,0,1e-150,0,0,1e-150]],
 ];
 let seed=0x12345678;
 const random=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296};
 for(let i=0;i<10;i++){const row=[];for(let j=0;j<19;j++){const v=Array.from({length:6},()=>20*random()-10);v.push(.01+2*random());row.push(v)}values.push(row)}
 const {bytes,counts}=encode(values),cache=new RowCache(),base=(x,y,z)=>max(Math.abs(x)-3,max(Math.abs(y)-3,Math.abs(z)-3)),s=build(bytes,counts,base,cache);
 const points=[[0,0,-0],[1,0,0],[1+Number.EPSILON,0,0],[1-Number.EPSILON,0,0],[1e6,-1e6,1e6],[-1e6,1e6,-1e6],[Number.MIN_VALUE,0,0]];
 for(let i=0;i<15000;i++)points.push(Array.from({length:3},()=>30*random()-15));
 function checkBounds(n,p){
  const lb=lower(n,...p);
  if(n.items){for(const item of n.items){if(n.kind==='segment')check(lb<=value(item,...p),'leaf bound violation');
   else{check(lb<=flatRow(item.row,p),'row bound violation');checkBounds(item.row.root,p)}}}
  else{checkBounds(n.left,p);checkBounds(n.right,p);
   // Every parent also bounds all descendants; direct check for sampled points.
   check(lb<=flatNode(n,p),'parent bound violation')}
 }
 function flatRow(row,p){let v=Infinity;for(const s of row.segments)v=min(v,value(s,...p));return v}
 function flatNode(n,p){if(n.items){let v=Infinity;for(const item of n.items)v=min(v,n.kind==='segment'?value(item,...p):flatRow(item.row,p));return v}
  return min(flatNode(n.left,p),flatNode(n.right,p))}
 for(let i=0;i<points.length;i++){
  const p=points[i];check(bits(s.flatRaw(...p))===bits(s.treeRaw(...p)),'synthetic raw bits');
  check(bits(s.flatValue(...p))===bits(s.treeValue(...p)),'synthetic CSG bits');
  check(s.treeInside(...p)===(s.flatValue(...p)<=0)&&s.flatInside(...p)===s.treeInside(...p),'synthetic membership');
  if(i<100)checkBounds(s.root,p);
 }
 const same=build(bytes,counts,base,cache);check(same.hits===counts.length&&same.misses===0,'row reuse');
 const empty=build(new Uint8Array(0),[],()=>-0);check(bits(empty.treeValue(0,0,0))===bits(-0)&&empty.treeRaw(0,0,0)===Infinity,'empty union');
 for(const invalid of [[[0,0,0,0,0,0,0]],[[0,0,NaN,0,0,0,1]],[[1e7,0,0,0,0,0,1]]]){
  const b=encode([invalid]);let rejected=false;try{build(b.bytes,b.counts,base)}catch{rejected=true}check(rejected,'invalid input accepted');
 }
 let rejected=false;try{s.treeRaw(Infinity,0,0)}catch{rejected=true}check(rejected,'invalid query accepted');
 return {points:points.length,segments:s.segments,verified:true};
}
g.ProgredSweepStudy={bits,f64,RowCache,build,camera,coordinate,trace,raster,selfTest,check};
})(globalThis);
