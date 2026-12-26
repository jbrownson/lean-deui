// Transport owns the remote session capability. A future Worker/Wasm
// implementation can satisfy this same start/events/export/close interface;
// the Canvas renderer and host event encoding do not change.
async function post(path,body){
  const res=await fetch(path,{method:'POST',headers:{'content-type':'application/json'},body:JSON.stringify(body)});
  const result=await res.json();if(!res.ok||result.error)throw Error(result.error||String(res.status));return result;
}
export class NativeTransport {
  label='Native Lean / Canvas';
  async documents(){
    const res=await fetch('/api/documents');if(!res.ok)throw Error('Unable to load example catalog');return res.json();
  }
  async start(document){const result=await post('/api/start',{document});this.session=result.session;return result;}
  async events(words){return post('/api/events',{session:this.session,words});}
  async export(){return post('/api/export',{session:this.session});}
  async close(){const session=this.session;this.session=null;if(session)await post('/api/close',{session});}
  closeBeacon(){if(this.session)navigator.sendBeacon('/api/close',new Blob([JSON.stringify({session:this.session})],{type:'application/json'}));this.session=null;}
}
