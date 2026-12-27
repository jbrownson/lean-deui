/* Raw CI archive text asset descriptors. Static route independently pins
 * these bytes in its release manifest. Same-origin and size/hash checked.
 */
(function(g){
'use strict';
const assert=(x,msg)=>{if(!x)throw Error(msg);};
async function verifiedCore(d){
 assert(d&&d.path==='/browser-spike/browser-text-core.js'&&Number.isSafeInteger(d.bytes)&&d.bytes>0&&d.bytes<=1024*1024&&/^[0-9a-f]{64}$/.test(d.sha256),'Invalid browser text descriptor');
 const u=new URL(d.path,location.href),r=await fetch(u,{credentials:'same-origin',redirect:'error'});
 assert(r.ok&&r.body,'Browser text core fetch '+r.status);
 const bytes=new Uint8Array(d.bytes),reader=r.body.getReader();let n=0;
 try{for(;;){const {done,value}=await reader.read();if(done)break;assert(n+value.byteLength<=bytes.length,'Oversize browser text core');bytes.set(value,n);n+=value.byteLength;}}
 finally{await reader.cancel().catch(()=>{});}
 const hash=Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',bytes)),x=>x.toString(16).padStart(2,'0')).join('');
 assert(n===bytes.length&&hash===d.sha256,'Browser text core SHA-256 mismatch');return u.href;
}
async function raw(base){
 const home=new URL(base+'/',location.href);assert(home.origin===location.origin,'Nonlocal text runtime');
 const r=await fetch(new URL('browser-text.json',home),{credentials:'same-origin',redirect:'error'});
 assert(r.ok,'Browser text manifest fetch '+r.status);
 const m=await r.json();
 assert(m.format===1&&m.textBackend==='browser'&&Array.isArray(m.fonts)&&m.fonts.length===2,'Invalid browser text manifest');
 assert(m.fonts.map(f=>f.path).join(',')==='/project/assets/NotoSans-Regular.ttf,/project/assets/NotoSansMono-Regular.ttf','Wrong browser font paths');
 return {core:await verifiedCore(m.core),fonts:m.fonts.map(f=>({...f,url:new URL(f.path,location.href).href}))};
}
g.ProgredTextAssets={raw};
})(globalThis);
