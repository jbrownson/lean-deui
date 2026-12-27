'use strict';
// Small bounded FIELD1 -> core WebAssembly binary compiler. No imports,
// source eval, Function, JIT text injection, or f32 approximation.
const u8 = new DataView(new ArrayBuffer(8));
function bits(x){u8.setFloat64(0,x,true);return u8.getBigUint64(0,true)}
function f64(b){u8.setBigUint64(0,b,true);return u8.getFloat64(0,true)}
class Fallback extends Error {}
function requireOK(ok,msg){if(!ok)throw Error(msg)}
const arity=new Map([['coord',1],['const',1],['abs',1],['neg',1],['square',1],['cos',1],
 ['add',2],['sub',2],['mul',2],['div',2],['min',2],['max',2]]);
function parseFIELD1(text){
 requireOK(typeof text==='string'&&text.length<=65536&&text.endsWith('\n'),'FIELD1 byte budget/format');
 const lines=text.slice(0,-1).split('\n');requireOK(lines.shift()==='FIELD1','FIELD1 magic');
 const rootLine=/^root (0|[1-9]\d*)$/.exec(lines.pop()??'');
 requireOK(rootLine&&lines.length>0&&lines.length<=1024,'FIELD1 root/node budget');
 const root=Number(rootLine[1]),tape=[];
 requireOK(Number.isSafeInteger(root)&&root>=0&&root<lines.length,'FIELD1 root reference');
 for(const line of lines){
  const [op,...args]=line.split(' ');
  requireOK(arity.has(op)&&args.length===arity.get(op)&&args.every(x=>/^(0|[1-9]\d*)$/.test(x)),
    'FIELD1 instruction rejected: '+line);
  if(op==='const'){
   const b=BigInt(args[0]);requireOK(b>=0n&&b<=0xffffffffffffffffn,'FIELD1 literal range');
   if(!Number.isFinite(f64(b)))throw new Fallback('nonfinite literal: use reference renderer');
   tape.push([op,b]);
  }else{
   const ns=args.map(Number);
   requireOK(ns.every(Number.isSafeInteger)&&
     (op==='coord'?ns[0]>=0&&ns[0]<=2:ns.every(n=>n>=0&&n<tape.length)),'FIELD1 topological operand');
   if(op==='cos')throw new Fallback('cosine has no exact portable Wasm primitive; use reference renderer');
   tape.push([op,...ns]);
  }
 }
 return {tape,root};
}
const flat=(...xs)=>xs.flat(Infinity);
function uleb(n){
 requireOK(Number.isSafeInteger(n)&&n>=0&&n<=0xffffffff,'ULEB range');
 let x=BigInt(n),out=[];
 do{let b=Number(x&127n);x>>=7n;out.push(b|(x?128:0))}while(x);
 return out;
}
function sleb32(n){
 requireOK(Number.isSafeInteger(n)&&n>=-2147483648&&n<=2147483647,'SLEB32 range');
 let x=BigInt(n),out=[],again=true;
 while(again){let b=Number(x&127n);x>>=7n;again=!((x===0n&&(b&64)===0)||(x===-1n&&(b&64)!==0));out.push(b|(again?128:0))}
 return out;
}
const vec=xs=>flat(uleb(xs.length),xs);
function section(id,bytes){return flat(id,uleb(bytes.length),bytes)}
function ascii(s){requireOK(/^[\x20-\x7e]*$/.test(s),'ASCII export name');return vec(Array.from(s,c=>c.charCodeAt(0)))}
const I=0x7f,F=0x7c,EMPTY=0x40,END=0x0b,RET=0x0f;
const get=i=>flat(0x20,uleb(i)),set=(i,e)=>flat(e,0x21,uleb(i));
const i32=x=>flat(0x41,sleb32(x));
function rawF64(b){let out=[0x44];for(let i=0;i<8;i++)out.push(Number((b>>BigInt(8*i))&255n));return out}
const cf=x=>rawF64(bits(x));
const binary=(op,a,b)=>flat(a,b,op);
const fadd=(a,b)=>binary(0xa0,a,b),fsub=(a,b)=>binary(0xa1,a,b),fmul=(a,b)=>binary(0xa2,a,b),fdiv=(a,b)=>binary(0xa3,a,b);
const fle=(a,b)=>binary(0x65,a,b),iadd=(a,b)=>binary(0x6a,a,b),imul=(a,b)=>binary(0x6c,a,b);
const igeu=(a,b)=>binary(0x4f,a,b),ieqz=a=>flat(a,0x45),toF=a=>flat(a,0xb8);
const call=(index,...args)=>flat(args,0x10,uleb(index));
const branch=n=>flat(0x0c,uleb(n)),branchIf=(cond,n)=>flat(cond,0x0d,uleb(n));
const block=body=>flat(0x02,EMPTY,body,END),loop=body=>flat(0x03,EMPTY,body,END);
const iff=(cond,yes,no=null)=>flat(cond,0x04,EMPTY,yes,no===null?[]:flat(0x05,no),END);
const ld=(p,off)=>flat(p,0x2b,uleb(3),uleb(off));
const stF=(p,off,v)=>flat(p,v,0x39,uleb(3),uleb(off));
const stI=(p,off,v)=>flat(p,v,0x36,uleb(2),uleb(off));
const fnType=(params,results)=>flat(0x60,vec(params),vec(results));
function body(locals,ins){const b=flat(vec(locals.map(([n,t])=>flat(uleb(n),t))),ins,END);return flat(uleb(b.length),b)}
const FIELD=0,AT=1,FINITE=2,BATCH=3,TRACE_ONE=4,TRACE=5;
const D=[.577350269,.577350269,.577350269];
// Every opcode is selected by a validated bounded tape. min and max compare
// a<=b explicitly, rather than using f64.min/max (signed-zero/NaN differ).
function emitField({tape,root}){
 const local=i=>get(3+i),instr=[];
 for(let i=0;i<tape.length;i++){
  const [op,a,b]=tape[i];let expr;
  switch(op){
   case 'coord':expr=get(a);break;
   case 'const':expr=rawF64(a);break;
   case 'abs':expr=flat(local(a),0x99);break;
   case 'neg':expr=flat(local(a),0x9a);break;
   case 'square':expr=fmul(local(a),local(a));break;
   case 'add':expr=fadd(local(a),local(b));break;
   case 'sub':expr=fsub(local(a),local(b));break;
   case 'mul':expr=fmul(local(a),local(b));break;
   case 'div':expr=fdiv(local(a),local(b));break;
   case 'min':expr=flat(local(a),local(b),fle(local(a),local(b)),0x1b);break;
   case 'max':expr=flat(local(b),local(a),fle(local(a),local(b)),0x1b);break;
   default:throw Error('unvalidated op');
  }
  instr.push(set(3+i,expr));
 }
 return body([[tape.length,F]],flat(instr,local(root)));
}
// fieldAt(origin x/y/z, t): exactly Lean's origin.add(direction.scale t).
function emitAt(){
 return body([],call(FIELD,...D.map((d,i)=>fadd(get(i),fmul(cf(d),get(3))))));
}
function emitFinite(){return body([],fle(flat(get(0),0x99),cf(Number.MAX_VALUE)))}
// eval_batch(ptr,count): each input is x,y,z,output (four f64 little-endian).
// A sampled nonfinite value immediately returns error status. The caller must
// discard ALL outputs if status != 0 and use the existing reference renderer.
function emitBatch(){
 const i=2,p=3,val=4;
 return body([[2,I],[1,F]],flat(set(i,i32(0)),
  block(loop(flat(
   branchIf(igeu(get(i),get(1)),1),
   set(p,iadd(get(0),imul(get(i),i32(32)))),
   set(val,call(FIELD,ld(get(p),0),ld(get(p),8),ld(get(p),16))),
   iff(ieqz(call(FINITE,get(val))),flat(i32(1),RET)),
   stF(get(p),24,get(val)),
   set(i,iadd(get(i),i32(1))),branch(0)
  ))),i32(0)));
}
// trace_one(origin xyz, extent, outptr): fixed original 32 intervals, 10
// bisections. Result record is tag:i32, padding:i32, inside t:f64, outside t:f64.
function emitTraceOne(){
 const upper=5,lower=6,lo=7,hi=8,mid=9,val=10,k=11,b=12;
 const evalAt=t=>set(val,call(AT,get(0),get(1),get(2),t));
 const nonfinite=iff(ieqz(call(FINITE,get(val))),flat(i32(1),RET));
 const inside=()=>fle(get(val),cf(0));
 const store=(tag,a,c)=>flat(stI(get(4),0,i32(tag)),stI(get(4),4,i32(0)),
   stF(get(4),8,a),stF(get(4),16,c));
 const refine=flat(set(lo,get(lower)),set(hi,get(upper)),set(b,i32(0)),
   block(loop(flat(branchIf(igeu(get(b),i32(10)),1),
    set(mid,fdiv(fadd(get(lo),get(hi)),cf(2))),
    evalAt(get(mid)),nonfinite,
    iff(inside(),set(lo,get(mid)),set(hi,get(mid))),
    set(b,iadd(get(b),i32(1))),branch(0)))),
   store(2,get(lo),get(hi)),i32(0),RET);
 return body([[6,F],[2,I]],flat(
  set(upper,get(3)),evalAt(get(upper)),nonfinite,
  iff(inside(),flat(store(1,get(upper),cf(0)),i32(0),RET)),
  set(k,i32(1)),
  block(loop(flat(branchIf(igeu(get(k),i32(33)),1),
   set(lower,fsub(get(3),fdiv(fmul(fmul(cf(2),get(3)),toF(get(k))),cf(32)))),
   evalAt(get(lower)),nonfinite,iff(inside(),refine),
   set(upper,get(lower)),set(k,iadd(get(k),i32(1))),branch(0)
  ))),
  store(0,cf(0),cf(0)),i32(0)));
}
// trace_batch(in,out,count,extent): xyz f64 inputs, tag/t pair results.
function emitTraceBatch(){
 const i=4,p=5,q=6;
 return body([[3,I]],flat(set(i,i32(0)),block(loop(flat(
  branchIf(igeu(get(i),get(2)),1),
  set(p,iadd(get(0),imul(get(i),i32(24)))),
  set(q,iadd(get(1),imul(get(i),i32(24)))),
  iff(call(TRACE_ONE,ld(get(p),0),ld(get(p),8),ld(get(p),16),get(3),get(q)),flat(i32(1),RET)),
  set(i,iadd(get(i),i32(1))),branch(0)
 ))),i32(0)));
}
const PAGES=256;
function emitWasm(text){
 const g=parseFIELD1(text);
 const types=vec([fnType([F,F,F],[F]),fnType([F,F,F,F],[F]),fnType([F],[I]),
  fnType([I,I],[I]),fnType([F,F,F,F,I],[I]),fnType([I,I,I,F],[I])]);
 const memory=vec([flat(1,uleb(PAGES),uleb(PAGES))]); // fixed 16 MiB; bounds trap
 const ex=(s,kind,index)=>flat(ascii(s),kind,uleb(index));
 const exports=vec([ex('field',0,FIELD),ex('eval_batch',0,BATCH),ex('trace_batch',0,TRACE),ex('memory',2,0)]);
 const code=vec([emitField(g),emitAt(),emitFinite(),emitBatch(),emitTraceOne(),emitTraceBatch()]);
 return new Uint8Array(flat([0,97,115,109,1,0,0,0],
  section(1,types),section(3,vec([0,1,2,3,4,5].map(uleb))),
  section(5,memory),section(7,exports),section(10,code)));
}
// Direct straight-line JS comparator for a Node static module file. Only
// validated opcodes, compiler-generated names and verified numeric literals.
function emitJS(text){
 const {tape,root}=parseFIELD1(text),v=i=>'v'+i;
 const out=tape.map(([op,a,b],i)=>{
  let e;
  if(op==='coord')e=['x','y','z'][a];
  else if(op==='const'){
   const x=f64(a);e=Object.is(x,-0)?'-0':String(x);
   requireOK(bits(Number(e))===a,'JS literal roundtrip');
  }else if(op==='abs')e='Math.abs('+v(a)+')';
  else if(op==='neg')e='-'+v(a);
  else if(op==='square')e=v(a)+'*'+v(a);
  else if(op==='min'||op==='max')e=v(a)+'<='+v(b)+'?'+(op==='min'?v(a)+':'+v(b):v(b)+':'+v(a));
  else {const glyph={add:'+',sub:'-',mul:'*',div:'/'}[op];requireOK(glyph,'JS unsupported op');e=v(a)+glyph+v(b)}
  return 'const '+v(i)+'='+e+';';
 });
 return 'export default function field(x,y,z){\n'+out.join('\n')+'\nreturn '+v(root)+';\n}\n';
}
module.exports={bits,f64,Fallback,parseFIELD1,emitWasm,emitJS,PAGES,D};
