async function loadLibraryArchive(FS,source,progress){
 let stream;
 if(source instanceof ReadableStream)stream=source;
 else{const r=source instanceof Response?source:await fetch(source);if(!r.ok||!r.body)throw Error('archive fetch '+r.status);stream=r.body;}
 const reader=stream.pipeThrough(new DecompressionStream('gzip')).getReader();let chunk=new Uint8Array(),at=0,eof=false,files=0,bytes=0;
 async function refill(){if(at<chunk.length)return;const r=await reader.read();eof=r.done;chunk=r.value||new Uint8Array();at=0;}
 async function take(n){const out=new Uint8Array(n);let pos=0;while(pos<n){await refill();if(eof)throw Error('truncated tar');const k=Math.min(n-pos,chunk.length-at);out.set(chunk.subarray(at,at+k),pos);pos+=k;at+=k}return out;}
 function str(a){const end=a.indexOf(0);return new TextDecoder().decode(end<0?a:a.subarray(0,end))}
 while(true){const h=await take(512);if(h.every(x=>x===0))break;const n=str(h.subarray(0,100)),p=str(h.subarray(345,500)),path=p?p+'/'+n:n;if(path.startsWith('/')||path.split('/').includes('..'))throw Error('unsafe archive path');const length=parseInt(str(h.subarray(124,136)).trim(),8);if(!Number.isSafeInteger(length)||length<0)throw Error('bad tar size');const dest='/lib/lean/'+path;let dir='';for(const s of dest.split('/').slice(1,-1)){dir+='/'+s;try{FS.mkdir(dir)}catch(e){}}
 const fd=FS.open(dest,'w');let left=length;try{while(left){await refill();if(eof)throw Error('truncated file '+path);const n=Math.min(left,chunk.length-at);FS.write(fd,chunk,at,n);at+=n;left-=n;bytes+=n}}finally{FS.close(fd)}
 const pad=(512-length%512)%512;if(pad)await take(pad);files++;if(files%100===0)progress(files,bytes);}
 progress(files,bytes);await reader.cancel();return {files,bytes}
}
