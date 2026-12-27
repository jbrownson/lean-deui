// Implementation source view: actual graph-driven navigation, not a second editor.
// Exact outline and source bytes are checked against the pinned native snapshot.
export function canonicalJSON(v){
 if(Array.isArray(v))return '['+v.map(canonicalJSON).join(',')+']';
 if(v&&typeof v==='object')return '{'+Object.keys(v).sort().map(k=>JSON.stringify(k)+':'+canonicalJSON(v[k])).join(',')+'}';
 return JSON.stringify(v);
}
export async function shaHex(bytes){
 return Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',bytes)),x=>x.toString(16).padStart(2,'0')).join('');
}
export function sourceBytes(result){
 const h=result.bytesHex;
 if(typeof h!=='string'||h.length!==result.byteCount*2||!/^[0-9a-f]*$/.test(h))throw Error('Invalid source byte export');
 const bytes=new Uint8Array(result.byteCount);for(let i=0;i<bytes.length;i++)bytes[i]=parseInt(h.slice(2*i,2*i+2),16);
 return bytes;
}
export async function checkSourceExport(result,descriptor){
 const bytes=sourceBytes(result);
 if(result.file!==descriptor.file||bytes.length!==descriptor.sourceBytes||await shaHex(bytes)!==descriptor.sourceSha256)
  throw Error('Exported source differs from the pinned imported snapshot');
 return bytes;
}
export function sourceLibraryOutline({select,reference,back,note,send,onError,focusEditor,canNavigate}){
 let epoch=0,module=null,state=null,entries=new Map(),pending=false,queued=false;
 const option=(value,label)=>{const e=document.createElement('option');e.value=value;e.textContent=label;return e;};
 function updateEnabled(){
  const active=!!module&&!!state&&!pending&&canNavigate();
  select.disabled=!active;
  reference.disabled=!active||reference.options.length<2;
  back.disabled=!active||!state?.trailCount;
 }
 function clear(){
  epoch++;module=null;state=null;entries=new Map();pending=false;queued=false;
  for(const e of [select,reference,back,note])e.hidden=true;
  select.replaceChildren(option('','Declaration…'));reference.replaceChildren(option('','Stored local reference…'));
  updateEnabled();
 }
 async function apply(next,generation){
  if(generation!==epoch||!module)return;
  const d=module,o=next.outline;
  if(!o||o.file!==d.file||o.bytes!==d.sourceBytes||o.blocks!==d.blocks||o.sameModuleReferences!==d.sameModuleReferences||o.referenceBlocks!==d.referenceBlocks||o.proofChecked!==false||!Array.isArray(o.entries)||o.entries.length!==d.blocks)
   throw Error('Actual source outline differs from pinned imported module');
  if(await shaHex(new TextEncoder().encode(canonicalJSON(o)))!==d.outlineSha256)throw Error('Actual source outline graph identity differs from native pin');
  if(generation!==epoch||module!==d)return;
  const ids=new Map(),options=[option('','Declaration…')];
  for(const [i,e] of o.entries.entries()){
   if(!/^[0-9a-f]{32}$/.test(e.id)||ids.has(e.id)||typeof e.heading!=='string'||!Array.isArray(e.references))throw Error('Malformed actual declaration');
   ids.set(e.id,e);options.push(option(e.id,(i+1)+'. '+(e.heading||'(untitled imported label)')));
  }
  for(const e of ids.values())if(e.references.some(id=>!ids.has(id)))throw Error('Reference is not a real local declaration');
  entries=ids;state=next;
  select.replaceChildren(...options);select.value=ids.has(next.focusCell)?next.focusCell:'';
  const refs=ids.get(next.focusCell)?.references||[];
  reference.replaceChildren(option('','Stored local reference…'),...refs.map(id=>option(id,ids.get(id).heading||id)));
  reference.value='';reference.hidden=refs.length===0;back.hidden=false;
  note.textContent='Read-only imported snapshot · '+d.blocks+' source blocks · proof not checked here';
  updateEnabled();
 }
 async function refresh(verifySource=false){
  if(!module||pending)return;
  const generation=epoch,d=module;pending=true;updateEnabled();
  try{
   const next=await send([],'sourceOutline');
   if(generation!==epoch)return;
   if(verifySource){const exported=await send([],'exportLeanSource');if(generation!==epoch)return;await checkSourceExport(exported,d);}
   await apply(next,generation);
  }catch(e){if(generation===epoch){state=null;onError(e);}}
  finally{if(generation===epoch){pending=false;updateEnabled();}}
 }
 async function open(descriptor){
  if(module?.id===descriptor?.id&&state){updateEnabled();return;}
  clear();if(!descriptor)return;
  module=descriptor;
  for(const e of [select,back,note])e.hidden=false;
  note.textContent='Checking imported source identity…';await refresh(true);
 }
 function scheduleRefresh(){
  if(!module||queued||pending)return;
  queued=true;const generation=epoch;
  queueMicrotask(()=>{queued=false;if(generation===epoch&&module&&canNavigate())void refresh();});
 }
 async function move(op,id){
  if(!module||pending||!canNavigate()||(op==='sourceFocus'&&!entries.has(id)))return;
  const generation=epoch;pending=true;updateEnabled();
  try{await send([],op,id?{id}:{});}
  catch(e){if(generation===epoch){state=null;onError(e);return;}}
  finally{if(generation===epoch)pending=false;}
  if(generation===epoch){await refresh();focusEditor();}
 }
 select.onchange=()=>void move('sourceFocus',select.value);
 reference.onchange=()=>void move('sourceFocus',reference.value);
 back.onclick=()=>void move('sourceBack');
 clear();return {open,clear,refresh,scheduleRefresh,updateEnabled,get moduleId(){return module?.id??null;}};
}
