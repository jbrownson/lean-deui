'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const dir=path.resolve(process.argv[2]),kernelPath=path.resolve(process.argv[3]),here=__dirname;
const sha=b=>crypto.createHash('sha256').update(b).digest('hex');
const check=(x,s)=>{if(!x)throw Error(s)};
const original=fs.readFileSync(kernelPath,'utf8'),api=require(kernelPath);
const tail='module.exports={bits,f64,Fallback,parseFIELD1,emitWasm,emitJS,PAGES,D};';
check(original.split(tail).length===2&&original.trimEnd().endsWith(tail),'unexpected verified emitter source');
const body=original.replace(tail,'');
const adapter=fs.readFileSync(path.join(here,'worker-tail.mjs'),'utf8');
const graph=fs.readFileSync(path.join(dir,'default','field.txt'),'utf8');
api.parseFIELD1(graph);
const staticJS=api.emitJS(graph),anchor='export default function field(';
check(staticJS.split(anchor).length===2,'generated direct comparator anchor');
const direct=staticJS.replace(anchor,'function benchmarkDirectField(');
fs.writeFileSync(path.join(dir,'candidate-worker.mjs'),body+'\nconst BENCHMARK_ENABLED=false;\n'+adapter);
fs.writeFileSync(path.join(dir,'benchmark-worker.mjs'),body+'\nconst BENCHMARK_ENABLED=true;\nconst benchmarkGraph='+JSON.stringify(graph)+';\n'+direct+'\n'+adapter);
for(const name of ['harness.html','harness.mjs'])fs.copyFileSync(path.join(here,name),path.join(dir,name));
function entry(name){
 const b=fs.readFileSync(path.join(dir,name));return {path:name,bytes:b.length,sha256:sha(b)};
}
const cases={default:[96,128,160],density8:[96],depth16:[96],size36:[96],brass:[96],orb:[]};
const fixtures={};
for(const [name,ns] of Object.entries(cases)){
 fixtures[name]={request:entry(name+'/request.json'),field:entry(name+'/field.txt'),refs:{}};
 for(const n of ns)fixtures[name].refs[n]={pixels:entry(name+'/'+n+'-pixels.bin'),rgba:entry(name+'/'+n+'-rgba.bin')};
}
const manifest={format:1,sourceCommit:fs.readFileSync(path.join(dir,'source-commit.txt'),'utf8').trim(),
 sourceTree:fs.readFileSync(path.join(dir,'source-tree.txt'),'utf8').trim(),emitterSourceSha256:sha(original),
 candidate:entry('candidate-worker.mjs'),benchmark:entry('benchmark-worker.mjs'),
 harness:entry('harness.mjs'),page:entry('harness.html'),fixtures};
const encoded=JSON.stringify(manifest,null,2)+'\n';
fs.writeFileSync(path.join(dir,'manifest.json'),encoded);
fs.writeFileSync(path.join(dir,'manifest.sha256'),sha(encoded)+'\n');
console.log('Pinned browser Worker/fixture SHA-256 manifest generated.');
