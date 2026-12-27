import http from 'node:http';
import {spawn} from 'node:child_process';
import {createInterface} from 'node:readline';
import {readFile} from 'node:fs/promises';
import {existsSync} from 'node:fs';
import {dirname,resolve,join,extname} from 'node:path';
import {fileURLToPath} from 'node:url';
import {randomUUID} from 'node:crypto';
import {documents,publicDocument} from './catalog.mjs';
const root=resolve(dirname(fileURLToPath(import.meta.url)),'..');
const web=join(root,'web'),exe=join(root,'.lake/build/bin/progred_web');
// The operator may choose a curated local document. This is not accepted over HTTP.
const catalog=[...documents];
const documentPath=process.env.PROGRED_DOCUMENT;
if(documentPath)catalog.push({slug:'operator',path:documentPath,title:'Local document',kind:'Operator-selected',number:'LOCAL',description:'A document selected by the local operator.',prompt:'Explore its structure in the actual editor.',accent:'source'});
const defaultSlug=documentPath?'operator':'cad';
const lookup=new Map(catalog.map(doc=>[doc.slug,doc]));
const available=doc=>existsSync(resolve(root,doc.path));
const launchArgs=doc=>[doc.path,...(process.env.PROGRED_PRESET==='all'?['--all']:[])];
const pi=process.argv.indexOf('--port');
const port=Number(process.env.PORT||(pi>=0?process.argv[pi+1]:4174)),sessions=new Map();
const leanEnv={...process.env};
// Managed test checkout can share its toolchain without installing globally.
const managed=resolve(root,'../../lean-toolchain-bin/bin');
if(existsSync(join(managed,'lean')))leanEnv.PATH=managed+':'+(leanEnv.PATH||'');
const deps=resolve(root,'../../deps/usr/lib/x86_64-linux-gnu');
if(existsSync(deps))leanEnv.LD_LIBRARY_PATH=deps+':'+(leanEnv.LD_LIBRARY_PATH||'');
const prefix='@@PROGRED@@';
const assets=new Set(['index.html','style.css','client.mjs','transport.mjs','shell.mjs','events.mjs','scene.mjs','cad.png','nonogram.png','evidence.png','source.png','math.png','slice.png','woven.png','NotoSans-Regular.ttf','NotoSansMono-Regular.ttf','NotoSans-SemiBold.ttf']);
const types={'.html':'text/html; charset=utf-8','.mjs':'application/javascript; charset=utf-8','.ttf':'font/ttf','.css':'text/css; charset=utf-8','.png':'image/png'};
function response(res,value,status=200){res.writeHead(status,{'content-type':'application/json; charset=utf-8','cache-control':'no-store'});res.end(JSON.stringify(value));}
function validWords(a){if(!Array.isArray(a)||a.length>80000||a.some(v=>!Number.isInteger(v)||v<0||v>4294967295))return false;let at=0;while(at<a.length){let n=a[at];if(n<1||at+n>=a.length)return false;at+=n+1;}return true;}
async function body(req){if(!(req.headers['content-type']||'').startsWith('application/json'))throw Error('JSON required');let b='',bytes=0;for await(const chunk of req){bytes+=chunk.length;if(bytes>1_200_000)throw Error('request too large');b+=chunk.toString();}return JSON.parse(b);}
class LeanSession {
 constructor(doc){
   this.process=spawn(exe,launchArgs(doc),{cwd:root,env:leanEnv,stdio:['pipe','pipe','pipe']});
   this.queued=[];this.waiting=null;this.ended=false;this.touched=Date.now();this.chain=Promise.resolve();
   this.lines=createInterface({input:this.process.stdout,crlfDelay:Infinity});
   this.lines.on('line',line=>{
     if(!line.startsWith(prefix))return;
     try{const r=JSON.parse(line.slice(prefix.length));if(this.waiting){const waiter=this.waiting;this.waiting=null;waiter.resolve(r);}else this.queued.push(r);}
     catch(e){this.close(e);}
   });
   this.process.stderr.on('data',buf=>process.stderr.write('[lean] '+buf));
   this.process.on('error',e=>this.close(e));this.process.on('exit',code=>this.close(Error('Lean process exited ('+code+')'),false));
 }
 next(){if(this.queued.length)return Promise.resolve(this.queued.shift());if(this.ended)return Promise.reject(Error('Lean process is closed'));return new Promise((resolve,reject)=>{const timer=setTimeout(()=>{this.close(Error('Lean response timed out'));},30000);this.waiting={resolve:r=>{clearTimeout(timer);resolve(r)},reject:e=>{clearTimeout(timer);reject(e)}};});}
 send(msg){let job=this.chain.then(async()=>{this.touched=Date.now();if(this.ended)throw Error('Lean process is closed');this.process.stdin.write(JSON.stringify(msg)+'\n');return this.next();});this.chain=job.catch(()=>{});return job;}
 close(e=Error('session closed'),kill=true){if(this.ended)return;this.ended=true;if(this.waiting){this.waiting.reject(e);this.waiting=null;}if(kill)this.process.kill();}
}
const server=http.createServer(async(req,res)=>{
 try{
  const url=new URL(req.url,'http://localhost');
  if(req.method==='GET'){
    if(url.pathname==='/api/documents'){response(res,{documents:catalog.map(doc=>publicDocument(doc,available(doc))),defaultSlug});return;}
    const file=url.pathname==='/'?'index.html':url.pathname.slice(1);
    if(!assets.has(file)||!existsSync(join(file.endsWith('.ttf')?root+'/assets':web,file))){res.writeHead(404);res.end();return;}
    res.writeHead(200,{'content-type':types[extname(file)],'cache-control':'no-store','x-content-type-options':'nosniff'});res.end(await readFile(join(file.endsWith('.ttf')?root+'/assets':web,file)));return;
  }
  if(req.method!=='POST'){response(res,{error:'method not allowed'},405);return;}
  // Same-origin local use only. This is not a production multi-user service.
  const origin=req.headers.origin;if(origin&&new URL(origin).host!==req.headers.host){response(res,{error:'cross-origin request rejected'},403);return;}
  const b=await body(req);
  if(url.pathname==='/api/start'){
   if(sessions.size>=4){response(res,{error:'Too many active editor sessions. Close unused sessions or restart bridge.'},429);return;}
   const slug=b.document===undefined?defaultSlug:b.document;
   const doc=typeof slug==='string'?lookup.get(slug):undefined;
   if(!doc||!available(doc)){response(res,{error:'Unknown or unavailable example document'},404);return;}
   const id=randomUUID(),s=new LeanSession(doc);sessions.set(id,s);
   try{response(res,{session:id,...await s.next()});}catch(e){s.close();sessions.delete(id);throw e;}return;
  }
  const s=sessions.get(b.session);if(!s){response(res,{error:'Unknown editor session'},404);return;}
  if(url.pathname==='/api/events'){
    if(!validWords(b.words)){response(res,{error:'Invalid event words'},400);return;}
    response(res,await s.send({op:'events',words:b.words,snapshot:b.snapshot===true}));if(s.ended)sessions.delete(b.session);return;
  }
  if(url.pathname==='/api/export'){response(res,await s.send({op:'export'}));return;}
  if(url.pathname==='/api/close'){s.close();sessions.delete(b.session);response(res,{closed:true});return;}
  response(res,{error:'not found'},404);
 }catch(e){response(res,{error:e.message},500);}
});
const tidy=setInterval(()=>{for(const [id,s] of sessions)if(s.ended||Date.now()-s.touched>15*60*1000){s.close();sessions.delete(id);}},30000);tidy.unref();
const finish=()=>{for(const s of sessions.values())s.close();server.close(()=>process.exit(0));};
process.on('SIGINT',finish);process.on('SIGTERM',finish);
server.listen(port,'127.0.0.1',()=>console.log('Progred native Canvas bridge: http://127.0.0.1:'+port+'/'));
