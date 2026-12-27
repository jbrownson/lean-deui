'use strict';
const fs=require('node:fs');
const [source,out]=process.argv.slice(2);
let s=fs.readFileSync(source,'utf8');
function rep(old,next){if(s.split(old).length!==2)throw Error('nonunique kernel anchor '+old);s=s.replace(old,next)}
rep(`function emitAt(){
 return body([],call(FIELD,...D.map((d,i)=>fadd(get(i),fmul(cf(d),get(3))))));
}`,`function emitAt(direction=D,face=0){
 // Never replace 0*t or x+0 with a constant or identity; signed zero matters.
 const p=direction.map((d,i)=>fadd(get(i),fmul(cf(d),get(3)))),
       neg=e=>flat(e,0x9a);
 const world=[p,[p[0],neg(p[1]),neg(p[2])],
   [p[2],p[1],neg(p[0])],[neg(p[2]),p[1],p[0]],
   [p[0],p[2],neg(p[1])],[p[0],neg(p[2]),p[1]]][face];
 return body([],call(FIELD,...world));
}`);
rep('function emitTraceOne(){','function emitTraceOne(steps=32){');
rep('branchIf(igeu(get(k),i32(33)),1),','branchIf(igeu(get(k),i32(steps+1)),1),');
rep('fdiv(fmul(fmul(cf(2),get(3)),toF(get(k))),cf(32))','fdiv(fmul(fmul(cf(2),get(3)),toF(get(k))),cf(steps))');
rep(`function emitWasm(text){
 const g=parseFIELD1(text);`,`function emitWasm(text,column=null){
 const g=parseFIELD1(text);
 if(column!==null)requireOK(Number.isInteger(column.face)&&column.face>=0&&column.face<=5&&
   [24,96].includes(column.steps),'unsupported exact column policy');
 const direction=column===null?D:[0,0,1],face=column===null?0:column.face,
   steps=column===null?32:column.steps;`);
rep('emitField(g),emitAt(),emitFinite(),emitBatch(),emitTraceOne(),emitTraceBatch()',
'emitField(g),emitAt(direction,face),emitFinite(),emitBatch(),emitTraceOne(steps),emitTraceBatch()');
rep('module.exports={bits,f64,Fallback,parseFIELD1,emitWasm,emitJS,PAGES,D};',
`function emitColumnWasm(text,face,steps){return emitWasm(text,{face,steps})}
module.exports={bits,f64,Fallback,parseFIELD1,emitWasm,emitJS,emitColumnWasm,PAGES,D};`);
fs.writeFileSync(out,s);

