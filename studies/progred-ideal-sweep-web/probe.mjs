// Actual raw editor only. Never include in a production static release.
const IDEAL_OK='Ideal sweep · exact F64 worker',IDEAL_FALLBACK='Ideal sweep · exact Lean fallback';
async function idealProbeHash(bytes){
 return Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',bytes)),x=>x.toString(16).padStart(2,'0')).join('');
}
function idealProbeBytes(hex){
 requireCheck(typeof hex==='string'&&hex.length%2===0&&/^[0-9a-f]*$/.test(hex),'Malformed ideal reference bytes');
 const bs=new Uint8Array(hex.length/2);for(let i=0;i<bs.length;i++)bs[i]=parseInt(hex.slice(2*i,2*i+2),16);return bs;
}
function idealRaster(label,res){
 if(!held)return null;
 const items=allShapes(held.scene),labels=items.filter(({shape:s})=>s[0]==='text'&&s[6].includes(label));
 const near=items.filter(({shape:s,x:gx,y:gy})=>s[0]==='raster'&&s[5]===res&&s[6]===res&&
   labels.some(t=>t.x+t.shape[1]>=gx+s[1]&&t.x+t.shape[1]<=gx+s[1]+s[3]&&
     t.y+t.shape[2]>=gy+s[2]&&t.y+t.shape[2]<=gy+s[2]+s[4]));
 return near.length===1?near[0].shape[7]:null;
}
async function idealWebProbe(){
 await window.editor.waitReady();
 const res=docName==='fidget-cube-ideal-160'?160:96,corrupt=qp.get('expectIdealFallback')==='1',label=corrupt?IDEAL_FALLBACK:IDEAL_OK;
 const inspect=async(includePayload=false)=>{
  const ref=await send([],'checkIdealReference',{payload:includePayload});
  requireCheck(ref.verified&&ref.exactWorldRows&&ref.resolution===res,'Actual typed ideal reference invalid');
  const rgba=idealRaster(label,res),hash=await idealProbeHash(idealProbeBytes(ref.rgba));
  requireCheck(rgba===ref.rgba,'Actual labelled ideal raster differs byte-for-byte from native Lean reference');
  const graphHash=await idealProbeHash(new TextEncoder().encode(ref.graph)),payloadHash=ref.payloadHex===null?null:await idealProbeHash(idealProbeBytes(ref.payloadHex));
  const sameArray=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const e=idealEvents.findLast(e=>e.ok&&e.kind==='ideal-sweep-f64-v1'&&e.resolution===res&&e.hash===hash&&
    e.graphSha256===graphHash&&e.sizeBits===ref.sizeBits&&e.radiusBits===ref.radiusBits&&e.material===ref.material&&e.byteCount===ref.byteCount&&
    sameArray(e.colorBits,ref.colorBits)&&sameArray(e.rowCounts,ref.rowCounts)&&(!payloadHash||e.payloadSha256===payloadHash));
  if(corrupt){
   requireCheck(!e&&frame.idealSweep.accepted===0&&idealEvents.some(x=>x.ok===false&&x.error.includes('SHA-256')),'Corrupt ideal worker did not fail closed');
   requireCheck(!idealRaster(IDEAL_OK,res),'Unexpected worker-labelled output after corruption');
  }else requireCheck(e&&frame.idealSweep.accepted>0&&!idealRaster(IDEAL_FALLBACK,res),'Actual ideal paint lacks matching accepted bytes and exact metadata');
  const {rgba:_,gcode,payloadHex:__,graph:___,...meta}=ref;
  return {rgba,hash,gcode,event:e,meta:{...meta,graphHash,payloadHash},images:await imageEvidence(images())};
 };
 const original=await send([],'export'),base=await inspect(true);
 requireCheck(base.meta.paths===18&&base.meta.pointsPerPass===73&&base.meta.byteCount===435456,'Default actual six indexed rows missing');
 if(corrupt)return {verified:true,corruptFallback:true,exactFinalPaint:true,textBackend,base:base.meta,events:idealEvents,timing:window.editor.timing};
 requireCheck(base.event.payloadSha256===base.meta.payloadHash,'Exact Lean binary payload vs transferred bytes mismatch');
 const priorExpected={96:'9c5ee6bf9c5b596487928bdee823a0dcfd7214918bdc6c773b018800b6e07623',160:'d67ee6644c8d294e418f3084fd60f9d2ab7eafac2e5260c6034864a997e17a97'};
 if(priorExpected[res])requireCheck(base.hash===priorExpected[res],'Prior independent native/Chromium default hash differs');
 if(res===160)return {verified:true,exactFinalPaint:true,exactPayload:true,textBackend,resolution:res,base:base.meta,event:base.event,timing:window.editor.timing};
 const edit=async(name,old,value)=>{
  let t;try{t=literal(name,old)}catch(e){if(typeof old!=='string')throw e;t=literal(name,'"'+old+'"')}
  const previous=idealRaster(label,res),start=performance.now();let first=null;
  progressObserver=()=>{const im=idealRaster(label,res);if(im&&im!==previous)first??=performance.now()-start};
  try{
   const x=t.x+3,y=t.y-t.size/2;
   await send([...E.press(x,y,0,true),...E.press(x,y,0,false)]);
   await send([...E.key(97,true,2),...E.key(97,false,2),...E.text(String(value)),...E.key(13,true,0),...E.key(13,false,0)]);
   return {start,ack:performance.now()-start,get first(){return first}};
  }catch(e){progressObserver=null;throw e}
 };
 const undo=async()=>{
  progressObserver=null;
  const start=performance.now();
  await send([...E.key(122,true,2),...E.key(122,false,2)]);
  const ack=performance.now()-start;await window.editor.waitReady();
  const x=await send([],'export'),a=await inspect();
  requireCheck(x.document===original.document&&!x.dirty&&a.rgba===base.rgba&&a.gcode===base.gcode&&JSON.stringify(a.images)===JSON.stringify(base.images),'Exact ideal GID/whole image/checked G-code undo failed');
  return {ack,after:a.event};
 };
 try{
  if(qp.get('idealDelay')==='1'){
   const editSize=await edit('size · mm',30,36),bits=new DataView(new ArrayBuffer(8));bits.setFloat64(0,36,true);
   const changedBits=bits.getBigUint64(0,true).toString(),deadline=performance.now()+60000;
   const heldTicket=()=>idealEvents.findLast(e=>e.held&&e.session===frame.idealSweep.session&&e.generation===frame.idealSweep.generation&&
     BigInt(e.serial)>BigInt(base.event.serial)&&e.sizeBits===changedBits);
   const debug=()=>JSON.stringify({state:frame?.idealSweep,events:idealEvents}).slice(-5000);
   while(!heldTicket()&&performance.now()<deadline){
    if(!frame.busy)throw Error('No held actual changed-size SWEEP1 reply '+debug());
    await new Promise(r=>setTimeout(r,20));
   }
   const obsolete=heldTicket();requireCheck(obsolete,'No held computed SWEEP1 reply '+debug());
   const same=e=>e.session===obsolete.session&&e.generation===obsolete.generation&&e.serial===obsolete.serial&&e.payloadSha256===obsolete.payloadSha256;
   const restored=await undo(),end=performance.now()+5000;
   requireCheck(frame.idealSweep.generation!==obsolete.generation,'Undo did not advance ideal generation');
   while(!idealEvents.some(e=>same(e)&&e.stale)&&performance.now()<end)await new Promise(r=>setTimeout(r,25));
   requireCheck(idealEvents.some(e=>same(e)&&e.stale)&&!idealEvents.some(e=>same(e)&&e.ok),'Obsolete computed SWEEP1 reply not discarded '+debug());
   requireCheck(editSize.ack<5000&&restored.ack<5000,'Input blocked on ideal worker');
   return {verified:true,staleDropped:true,exactGidUndo:true,textBackend,obsolete,inputAckMs:editSize.ack,undoAckMs:restored.ack,base:base.meta,events:idealEvents,timing:window.editor.timing};
  }
  const trials=[];
  for(const test of [
   {name:'material',label:'material',old:'Aluminum 6061',value:'Brass C360',paths:18},
   {name:'density10',label:'knurl density',old:5,value:10,paths:38},
   {name:'depth16',label:'control point depth · mm',old:12,value:16,paths:18},
   {name:'size36',label:'size · mm',old:30,value:36,paths:18},
  ]){
   const active=await edit(test.label,test.old,test.value);
   await window.editor.waitReady();const settled=performance.now()-active.start;progressObserver=null;
   const after=await inspect(true),changed=await send([],'export');
   requireCheck(after.meta.paths===test.paths&&after.rgba!==base.rgba&&changed.document!==original.document&&changed.dirty,'Wrong actual ideal edit');
   requireCheck(after.meta.payloadHash===null||after.meta.payloadHash===after.event.payloadSha256,'Transferred SWEEP1 payload differs from exact typed reference');
   const priorHash={density10:'6ada2bf9cf77a020c992d7ca2040daa1fe28e7a8335a45b56b9929c68f62fe47',depth16:'f8ab95b8556f32be45e20f7443e6983bf8392d11eede43227ce3ab0ae3b2d789'}[test.name];
   if(priorHash)requireCheck(after.hash===priorHash,'Prior independent actual ideal edit hash differs');
   if(test.name==='material'){
    requireCheck(after.event.payloadSha256===base.event.payloadSha256&&after.event.metrics.graphHit&&after.event.metrics.rowMisses===0&&after.gcode===base.gcode,'Material did not preserve exact graph/row geometry and checked code');
   }else if(test.name==='density10'){
    requireCheck(after.event.payloadSha256!==base.event.payloadSha256&&after.event.metrics.graphHit&&after.event.metrics.rowMisses>0,'Density did not preserve base graph and change world rows');
   }else requireCheck(after.meta.graphHash!==base.meta.graphHash&&!after.event.metrics.graphHit,'Geometry changed without recompiling exact base graph');
   requireCheck(active.ack<5000&&active.first!==null,'No first visible ideal raster or blocked input');
   if(test.name==='size36'&&window.editor.harnessPause){window.editor.testStage='after-edit';await new Promise(r=>window.editor.resumeProbe=r)}
   const restored=await undo();requireCheck(restored.ack<5000,'Undo blocked');
   trials.push({edit:test.name,inputAckMs:active.ack,firstIdealMs:active.first,settledMs:settled,referenceMs:after.meta.referenceMs,
      meta:after.meta,event:after.event,undo:restored});
  }
  return {verified:true,exactFinalPaint:true,exactPayload:true,exactGidUndo:true,exactTypedGcode:true,textBackend,base:base.meta,event:base.event,trials,timing:window.editor.timing};
 }finally{progressObserver=null}
}
if(idealStudy&&['fidget-cube-ideal','fidget-cube-ideal-160'].includes(docName))window.editor.probe=idealWebProbe;
