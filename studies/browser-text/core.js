/* Browser-native Deui text services. One independent instance per browser
 * document / Emscripten Worker / pthread. No Emscripten proxy or editor model.
 */
(function(g){
'use strict';
const families=['Progred Browser Sans','Progred Browser Mono'];
const requireOk=(x,msg)=>{if(!x)throw Error(msg);};
const grapheme=new Intl.Segmenter('en',{granularity:'grapheme'});
const word=new Intl.Segmenter('en',{granularity:'word'});
const cjk=/[\p{Script=Han}\p{Script=Hiragana}\p{Script=Katakana}\p{Script=Hangul}]/u;
const hard=/[\r\n\u0085\u2028\u2029]/u;
const space=/^[\t \u1680\u2000-\u2006\u2008-\u200a\u205f\u3000]+$/u;
const close=/^[\p{Pe}\p{Pf},.!?:;、。！？：；]/u;
const open=/[\p{Ps}\p{Pi}]$/u;
const glue=/[\u00a0\u202f\u2060\u2007\u2011]/u;
let loaded=false,faces=[],ctx=null;
const hash=async bytes=>Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',bytes)),x=>x.toString(16).padStart(2,'0')).join('');
async function loadFonts(fonts){
 requireOk(!loaded&&Array.isArray(fonts)&&fonts.length===2,'Expected two pinned font assets');
 const set=typeof document!=='undefined'?document.fonts:g.fonts;
 requireOk(set&&typeof FontFace==='function','Browser FontFace unavailable');
 faces=await Promise.all(fonts.map(async(f,i)=>{
  const u=new URL(f.url,location.href);requireOk(u.origin===location.origin,'Nonlocal font');
  requireOk(Number.isSafeInteger(f.bytes)&&f.bytes>0&&f.bytes<=4*1024*1024&&/^[0-9a-f]{64}$/.test(f.sha256),'Invalid font descriptor');
  const r=await fetch(u,{credentials:'same-origin',redirect:'error'});
  requireOk(r.ok&&r.body,'Font fetch '+r.status);
  const bytes=new Uint8Array(f.bytes),reader=r.body.getReader();let n=0;
  try{for(;;){const {done,value}=await reader.read();if(done)break;requireOk(n+value.byteLength<=bytes.length,'Oversize font');bytes.set(value,n);n+=value.byteLength;}}
  finally{await reader.cancel().catch(()=>{});}
  requireOk(n===bytes.length&&await hash(bytes)===f.sha256,'Font SHA-256 mismatch');
  const face=new FontFace(families[i],bytes.buffer,{style:'normal',weight:'400'});
  await face.load();requireOk(face.status==='loaded','FontFace failed');
  set.add(face);return face;
 }));
 await set.ready;
 requireOk(faces.every(f=>f.status==='loaded'&&set.has(f)),'Font not registered');
 loaded=true;
}
function fontsReady(){return loaded&&faces.length===2&&faces.every(f=>f.status==='loaded');}
function style(c,f,z){
 requireOk(fontsReady()&&(f===0||f===1)&&Number.isInteger(z)&&z>=0&&z<=0xffffffff,'Browser text before font load or invalid style');
 c.font=z+'px "'+families[f]+'", "'+families[1-f]+'", '+(f===1?'monospace':'sans-serif');
 c.direction='ltr';c.textAlign='left';c.textBaseline='alphabetic';
 if('fontKerning' in c)c.fontKerning='normal';
 if('letterSpacing' in c)c.letterSpacing='0px';
 if('wordSpacing' in c)c.wordSpacing='0px';
 if('textRendering' in c)c.textRendering='optimizeLegibility';
}
function context(f,z){
 if(!ctx){requireOk(typeof OffscreenCanvas==='function','OffscreenCanvas unavailable');ctx=new OffscreenCanvas(1,1).getContext('2d');requireOk(ctx,'Canvas2D unavailable');}
 style(ctx,f,z);return ctx;
}
function cache(max){
 const m=new Map();let cost=0;
 return function(k,compute){
  if(m.has(k)){const x=m.get(k);m.delete(k);m.set(k,x);return x.v;}
  const v=compute(),n=k.length*2+(Array.isArray(v)?v.length*8:8)+100;
  if(n<=max){while(cost+n>max||m.size>=4096){const first=m.keys().next().value;cost-=m.get(first).n;m.delete(first);}m.set(k,{v,n});cost+=n;}
  return v;
 };
}
const widthCache=cache(4*1024*1024),caretCache=cache(4*1024*1024),breakCache=cache(2*1024*1024);
function key(f,z,s){return JSON.stringify([f,z,s]);}
function width(f,z,s){return z===0?0:widthCache(key(f,z,s),()=>Math.max(0,Math.round(context(f,z).measureText(s).width)));}
function metrics(f,z){
 if(z===0)return {height:0,rise:0};
 const m=context(f,z).measureText('Hg'),a=m.fontBoundingBoxAscent,d=m.fontBoundingBoxDescent;
 requireOk(Number.isFinite(a)&&Number.isFinite(d)&&a>=0&&d>=0,'Font bounding metrics unavailable');
 return {height:Math.ceil(a+d),rise:Math.ceil(a)};
}
function positions(s){
 let u=0,i=0;const scalarAt=new Map([[0,0]]);
 for(const ch of s){u+=ch.length;scalarAt.set(u,++i);}
 return {count:i,scalarAt};
}
function boundary(s){
 const p=positions(s),segments=Array.from(grapheme.segment(s));
 return {count:p.count,scalarAt:p.scalarAt,segments,stops:[...segments.map(x=>p.scalarAt.get(x.index)),p.count]};
}
/* Canvas has no cluster/caret API. A prefix+suffix estimate divides the
 * context across each legal boundary. Clamp monotone in LTR at whole pixels,
 * fix exact endpoints, and make interior scalars of a grapheme share x.
 * Full-run shaping/drawing remains Canvas; visual bidi caret mapping is not
 * claimed. Cost is quadratic in run length, but actual editable runs are
 * typically short and the bounded per-thread cache avoids redraw work.
 */
function carets(f,z,s){return caretCache(key(f,z,s),()=>{
 const {count,segments,stops}=boundary(s),out=new Array(count+1).fill(0);
 if(!count||!z)return out;
 const c=context(f,z),full=c.measureText(s).width,total=Math.max(0,Math.round(full));let last=0;
 for(let i=1;i<stops.length;i++){
  const u=i<segments.length?segments[i].index:s.length;
  const x=i===stops.length-1?total:Math.round((c.measureText(s.slice(0,u)).width+full-c.measureText(s.slice(u)).width)/2);
  const next=Math.max(last,Math.min(total,x));
  for(let j=stops[i-1]+1;j<stops[i];j++)out[j]=last;
  out[stops[i]]=next;last=next;
 }
 return out;
});}
function breaks(k,s){return breakCache(JSON.stringify([k,s]),()=>{
 const {count,scalarAt,segments,stops}=boundary(s);
 if(k===0)return stops;
 const words=Array.from(word.segment(s));
 if(k===1)return words.filter(x=>x.isWordLike).flatMap(x=>[scalarAt.get(x.index),scalarAt.get(x.index+x.segment.length)]);
 requireOk(k===2,'Invalid break kind');
 const out=new Set([0,count]);
 // Intl.Segmenter does not expose UAX #14 line breaks. Use conservative
 // word/space/CJK opportunities, protect glue and paired punctuation.
 // Hard-newline semantics remain at the Lean hard-line boundary.
 const nextWord=new Set(words.filter((w,i)=>i>0&&w.isWordLike&&words[i-1].isWordLike).map(w=>w.index));
 for(let i=0;i+1<segments.length;i++){
  const a=segments[i].segment,b=segments[i+1].segment,u=segments[i+1].index;
  if(hard.test(a)){out.add(stops[i+1]);continue;}
  if(glue.test(a)||glue.test(b)||open.test(a)||close.test(b))continue;
  if((space.test(a)&&!space.test(b))||/[-\u2010\u2013\u2014/]$/u.test(a)||
     nextWord.has(u)||(cjk.test(a)&&cjk.test(b)))out.add(stops[i+1]);
 }
 return Array.from(out).sort((a,b)=>a-b);
});}
/* Reference width-aware grapheme fallback for the standalone regression.
 * Actual editor layout stays in Lean; see note about Form.wrapped/Spec.
 * Keep original codepoints including mandatory newline separators.
 */
function wrapReference(f,z,s,budget){
 const a=Array.from(s),stops=breaks(0,s),preferred=new Set(breaks(2,s)),lines=[];
 let start=0,lastFit=0,lastPreferred=0;
 for(let i=1;i<stops.length;){
  const end=stops[i],piece=a.slice(stops[i-1],end).join('');
  if(hard.test(piece)){lines.push(a.slice(start,end).join(''));start=end;lastFit=end;lastPreferred=end;i++;continue;}
  if(width(f,z,a.slice(start,end).join(''))<=budget||lastFit===start){
   lastFit=end;if(preferred.has(end))lastPreferred=end;i++;continue;
  }
  const cut=lastPreferred>start?lastPreferred:lastFit;lines.push(a.slice(start,cut).join(''));
  start=cut;lastFit=cut;lastPreferred=cut;i=stops.indexOf(cut)+1;
 }
 if(start<a.length||!lines.length)lines.push(a.slice(start).join(''));
 return lines;
}
/* The pinned Emscripten runtime passes mainScriptUrlOrBlob directly to
 * new Worker(...,{name:"em-pthread"}). Await fonts before importing glue.
 * Queue original MessageEvents, including its "load" message; after glue
 * installs onmessage replay them into the current handler in order.
 */
function pthreadBootstrap({core,glue,fonts}){
 const absolute=s=>new URL(s,location.href).href;
 const args=JSON.stringify({core:absolute(core),glue:absolute(glue),fonts:fonts.map(f=>({...f,url:absolute(f.url)}))});
 const js='const spec='+args+';'+
 'const q=[];self.onmessage=e=>q.push(e);'+
 '(async()=>{importScripts(spec.core);await ProgredBrowserText.loadFonts(spec.fonts);importScripts(spec.glue);'+
 'for(const e of q.splice(0)){if(typeof self.onmessage!=="function")throw Error("Emscripten pthread handler missing");self.onmessage(e);}})()'+
 '.catch(e=>setTimeout(()=>{throw e},0));';
 return URL.createObjectURL(new Blob([js],{type:'text/javascript'}));
}
g.ProgredBrowserText={loadFonts,fontsReady,style,width,metrics,carets,breaks,wrapReference,pthreadBootstrap};
})(globalThis);
