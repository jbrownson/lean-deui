/* Node test of exact packed bytes and loader integrity; not a browser/Wasm editor boot. */
import assert from 'node:assert/strict';import {readFile} from 'node:fs/promises';import {createReadStream} from 'node:fs';import {createHash} from 'node:crypto';import {resolve} from 'node:path';import {Readable} from 'node:stream';
const dir=resolve(process.argv[2]),base=new URL('https://test.invalid/wasm-v1/');globalThis.location=base;globalThis.self=globalThis;
let badPath=null;
globalThis.fetch=async url=>{const u=new URL(url);assert.notEqual(u.protocol,'blob:','verified Wasm input must not fetch a Blob');assert.equal(u.origin,base.origin);const path=resolve(dir,'.'+u.pathname);assert(path.startsWith(dir+'/wasm-v1/runtime/'));if(badPath===u.pathname){const b=await readFile(path);b[0]^=1;return new Response(b);}return new Response(Readable.toWeb(createReadStream(path)));};
await import('./chunk-stream.js');await import('file://'+dir+'/wasm-v1/browser-spike/release-config.js');
const pin=globalThis.PROGRED_RELEASE;
const desc=await ProgredChunks.manifest(base,pin);assert.equal(desc.version,pin.version);
const ctx=await ProgredChunks.prepare(base,pin);assert.equal(ctx.textBackend,pin.textBackend||'fallback');assert.equal(ctx.version,pin.version);assert.equal(ctx.profile,pin.profile);assert.equal(ctx.ciHarness,pin.ciHarness);assert.deepEqual(ctx.fixtures,pin.fixtures);assert(ctx.script.startsWith(base.href));
assert.equal(ctx.domainFixtures,pin.domainFixtures===true);assert.equal(ctx.sourceReader,pin.sourceReader===true);assert.equal(ctx.liveSwitch,pin.liveSwitch);await assert.rejects(ProgredChunks.manifest(base,{...pin,liveSwitch:!pin.liveSwitch}),/live switch profile mismatch/);
const expected=['odd-squares','fidget-cube','nonogram','evidence','programmable-slice','editor-source','woven-orb','fidget-cube-ideal','fidget-cube-ideal-160'];assert.deepEqual(ctx.fixtures,expected);
if(pin.domainFixtures)await assert.rejects(ProgredChunks.manifest(base,{...pin,domainFixtures:false}),/domain fixture profile mismatch/);
if(pin.sourceReader)await assert.rejects(ProgredChunks.manifest(base,{...pin,sourceReader:false}),/source reader fixture profile mismatch/);
for(const item of desc.fixtures){const src=await ctx.fixture(item.id);const b=new TextEncoder().encode(src);assert.equal(b.length,item.bytes);assert.equal(createHash('sha256').update(b).digest('hex'),item.sha256);}
await assert.rejects(ctx.fixture('../project/examples/odd-squares.gid'),/unknown named fixture/);
if(ctx.textBackend==='browser'){
 const t=await ProgredChunks.prepareText(base,pin);assert.equal(t.fonts.length,2);assert(t.core.startsWith(base.href));
 for(const d of [desc.textCore,...desc.fonts]){
  const b=await ProgredChunks.verifiedBytes(base,d,4*1024*1024);
  assert.equal(createHash('sha256').update(b).digest('hex'),d.sha256);
 }
}else assert.equal(ctx.text,null);
const hash=async stream=>{const h=createHash('sha256');let bytes=0;for await(const b of stream){h.update(b);bytes+=b.byteLength;}return {bytes,sha256:h.digest('hex')};};
assert.equal(ctx.wasmInput,'verified-bytes');
const raw=ctx.takeWasm();assert(raw instanceof Uint8Array);assert.deepEqual({bytes:raw.byteLength,sha256:createHash('sha256').update(raw).digest('hex')},desc.wasmRaw);
assert.throws(()=>ctx.takeWasm(),/already handed off/);
assert.deepEqual(await hash(ctx.modules()),{bytes:desc.modules.bytes,sha256:desc.modules.sha256});ctx.dispose();
await assert.rejects(ProgredChunks.manifest(base,{...pin,version:'wrong'}),/version\/profile mismatch/);
await assert.rejects(ProgredChunks.manifest(base,{...pin,profile:pin.profile==='current'?'baseline':'current'}),/version\/profile mismatch/);
await assert.rejects(ProgredChunks.manifest(base,{...pin,sha256:'0'.repeat(64)}),/SHA-256 mismatch/);
await assert.rejects(ProgredChunks.manifest(base,{...pin,wasmInput:'blob'}),/verified byte-input profile mismatch/);
const badPart=desc.wasmGzip.parts[0];badPath='/wasm-v1/'+badPart.path;
const original=await readFile(dir+badPath);original[0]^=1;const badHash=createHash('sha256').update(original).digest('hex');
const exactFailure=e=>e.code==='HASH_MISMATCH'&&e.path===badPart.path&&e.expected===badPart.sha256&&e.actual===badHash&&/SHA-256 mismatch/.test(e.message);
await assert.rejects(ProgredChunks.prepare(base,pin),exactFailure);
// Model browsers that normalize upstream decompression-stream errors.
const NativeDecompression=globalThis.DecompressionStream;
globalThis.DecompressionStream=class ErasingDecompression{
 constructor(format){
  const inner=new NativeDecompression(format),reader=inner.readable.getReader();
  this.writable=inner.writable;
  this.readable=new ReadableStream({async pull(controller){
   try{const r=await reader.read();if(r.done)controller.close();else controller.enqueue(r.value);}
   catch{controller.error(new TypeError('normalized decompression-stream failure'));}
  },cancel(){return reader.cancel();}});
 }
};
try{await assert.rejects(ProgredChunks.prepare(base,pin),exactFailure);}finally{globalThis.DecompressionStream=NativeDecompression;}
if(ctx.textBackend==='browser'){
 badPath='/wasm-v1/'+desc.textCore.path;await assert.rejects(ProgredChunks.prepareText(base,pin),/SHA-256 mismatch/);
 badPath='/wasm-v1/'+desc.fonts[0].path;await assert.rejects(ProgredChunks.verifiedBytes(base,desc.fonts[0],4*1024*1024),/SHA-256 mismatch/);
}
for(const d of Object.values(desc.fieldAssets)){badPath=null;const bytes=await ProgredChunks.verifiedBytes(base,d,16*1024*1024);assert.equal(bytes.byteLength,d.bytes);assert.equal(createHash('sha256').update(bytes).digest('hex'),d.sha256);}
badPath='/wasm-v1/'+desc.fieldAssets.exact.path;await assert.rejects(ProgredChunks.verifiedBytes(base,desc.fieldAssets.exact,1000000),/SHA-256 mismatch/);badPath=null;
assert.equal(ctx.idealSweep,true);const ideal=await ProgredChunks.verifiedBytes(base,desc.idealAsset,1000000);
assert.equal(createHash('sha256').update(ideal).digest('hex'),desc.idealAsset.sha256);
badPath='/wasm-v1/'+desc.idealAsset.path;await assert.rejects(ProgredChunks.verifiedBytes(base,desc.idealAsset,1000000),/SHA-256 mismatch/);badPath=null;
const page=await readFile(dir+'/wasm-v1/browser-spike/editor.mjs','utf8'),worker=await readFile(dir+'/wasm-v1/browser-spike/worker.js','utf8');assert(!page.includes('URLSearchParams')&&!worker.includes('URLSearchParams'));assert(!worker.includes('_lean_wasm_compile'));if(!pin.ciHarness)assert(!page.includes('window.editor')&&!page.includes('checkCncFixture')&&!page.includes('checkBrowserText')&&!page.includes('checkNonogramFixture')&&!page.includes('checkEvidenceFixture')&&!page.includes('checkSliceFixture')&&!page.includes('checkSourceFixture'));else if(pin.profile==='current')assert(page.includes('checkCncFixture')&&page.includes('cncProbe')&&page.includes('mathProbe'));
if(!pin.ciHarness){assert(!worker.includes('holdExactResult')&&!worker.includes('checkExactReference')&&!worker.includes('checkFidgetRequest')&&!worker.includes('fieldAudit')&&!page.includes('fieldAudit')&&!worker.includes('checkIdealReference')&&!page.includes('checkIdealReference')&&!worker.includes('testHeld')&&!worker.includes('idealDelay'));}
console.log('PASS exact raw Wasm SHA256 and complete module stream, pinned manifest version/hash, corruption rejection, no runtime query overrides.');
