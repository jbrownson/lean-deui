
// Raw CI only: observe actual resolve/paint before invoking independent
// original CAM reference; never inject graphics into the editor.
const originalColumnProbe=window.editor.probe;
window.editor.probe=async()=>{
 if(!columnStudy)return originalColumnProbe();
 await window.editor.waitReady();
 const backend=qp.get('columnBackend')||'lean',fault=qp.get('columnFault')||'',
  cos=docName==='fidget-cube-columns-cos',hold=qp.get('columnDelay')==='1',
  corrupt=qp.get('expectColumnFallback')==='1',negative=cos||corrupt||!!fault;
 const exact=backend==='exact-f64',trials=[];
 const state=()=>({...frame.columns});
 const events=()=>columnEvents.slice();
 const sha=async(s)=>Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',new TextEncoder().encode(s))),x=>x.toString(16).padStart(2,'0')).join('');
 const inspect=async(verifyAudit=true)=>{
  const r=await send([],'checkColumnReference',{verifyAudit});
  requireCheck(r.verified&&r.actualResolvedLayerExact&&r.memoGraphicsExact&&r.typedPlanExact&&r.typedGcodeExact&&r.memoEntries<=2,
    'actual resolved CAM layer/memo/typed program mismatch '+JSON.stringify({verified:r.verified,layer:r.actualResolvedLayerExact,memo:r.memoGraphicsExact,plan:r.typedPlanExact,gcode:r.typedGcodeExact}));
  requireCheck(r.referencePolylines.length>0&&r.labels.some(l=>window.editor.texts().some(t=>t.text===l)), 'actual CAM caption/geometry absent');
  const {graph,gcode,referencePolylines,...stats}=r;
  return {stats,graph,gcode,poly:JSON.stringify(referencePolylines),images:await imageEvidence(images())};
 };
 const healthy=async(r)=>{
   const s=r.stats,ev=events().find(e=>e.ok&&e.session===s.auditSession&&e.generation===s.auditGeneration&&e.serial===s.auditSerial);
   requireCheck(s.auditState==='valid'&&s.auditExact&&s.exactAuditOrigins&&s.auditRayBits&&s.auditGridBits&&s.auditPlanBits&&s.auditGcode,
    'actual accepted columns not bit-identical to original '+JSON.stringify(s));
   requireCheck(ev&&ev.echoExact&&ev.graphHash===await sha(r.graph)&&ev.count===s.count&&ev.face===s.face&&ev.steps===s.steps&&ev.extentBits===s.extentBits&&ev.byteCount===s.originBytes&&ev.originHash.length===64&&ev.bracketHash.length===64,
    'accepted exact column ticket/transport evidence mismatch');
 };
 const same=(a,b)=>a.gcode===b.gcode&&a.poly===b.poly&&JSON.stringify(a.images)===JSON.stringify(b.images);
 const edit=async(label,old,next)=>{
   let t;try{t=literal(label,old)}catch(e){if(typeof old!=='string')throw e;t=literal(label,'"'+old+'"')}
   const xs=images(),previous=window.editor.texts().filter(t=>t.text.includes('depth levels')||/rows.*points/.test(t.text)).map(t=>t.text).join('|');
   const start=performance.now();let firstRaster=null,firstCaption=null;
   progressObserver=()=>{
     const now=performance.now(),ys=images();
     if(xs.length===ys.length&&ys.some((im,i)=>!sameImage(im,xs[i])))firstRaster??=now-start;
     const caption=window.editor.texts().filter(t=>t.text.includes('depth levels')||/rows.*points/.test(t.text)).map(t=>t.text).join('|');
     if(caption&&caption!==previous)firstCaption??=now-start;
   };
   const x=t.x+3,y=t.y-t.size/2;
   await send([...E.press(x,y,0,true),...E.press(x,y,0,false)]);
   await send([...E.key(97,true,2),...E.key(97,false,2),...E.text(String(next)),...E.key(13,true,0),...E.key(13,false,0)]);
   return {start,ack:performance.now()-start,get firstRaster(){return firstRaster},get firstCaption(){return firstCaption}};
 };
 const undo=async()=>{
  progressObserver=null;const start=performance.now();
  await send([...E.key(122,true,2),...E.key(122,false,2)]);
  const ack=performance.now()-start;await window.editor.waitReady();return {ack,settled:performance.now()-start};
 };
 const original=await send([],'export'),base=await inspect(exact),baseState=state();
 const baseEvidence={gcodeHash:await sha(base.gcode),camPolylineHash:await sha(base.poly),documentHash:await sha(original.document),images:base.images};
 const restored=async()=>{
   const doc=await send([],'export'),r=await inspect(false);
   requireCheck(doc.document===original.document&&!doc.dirty&&same(base,r),'exact GID/full raster/CAM polyline/GCode undo failed');
   return r;
 };
 try{
  requireCheck(base.stats.count===9025&&base.stats.face===0&&base.stats.originBytes===9025*24,'actual authored default request geometry changed');
  if(!exact)requireCheck(!baseState.enabled&&baseState.requested===0&&events().length===0,'pure control unexpectedly used worker');
  else if(negative){
   if(fault==='bracket'){
    requireCheck(base.stats.auditState==='invalid'&&events().some(e=>e.ok&&e.fault==='bracket'),'malformed actual bracket did not reach typed fallback');
   }else{
    requireCheck(base.stats.auditState==='absent'&&events().some(e=>e.ok===false&&e.error),'actual failure not observed');
    const error=events().find(e=>e.ok===false).error;
    requireCheck(corrupt?/SHA-256 mismatch/.test(error):cos?/cos|unsupported/i.test(error):/origin echo/.test(error),'wrong rejection '+error);
    if(cos)requireCheck(base.graph.split('\n').some(l=>l.startsWith('cos ')),'not genuine authored unsupported graph');
   }
   // After request-local unsupported and corrupt/host fallback, actual
   // future edited geometry also remains original checked Lean result.
   const active=await edit('size · mm',30,36);await window.editor.waitReady();
   const settled=performance.now()-active.start;progressObserver=null;
   const changed=await inspect(fault==='bracket'),doc=await send([],'export');
   if(fault==='bracket')await healthy(changed);
   if(cos)requireCheck(events().some(e=>e.ok===false&&e.extentBits===changed.stats.extentBits&&e.count===12321&&/cos|unsupported/i.test(e.error)),'unsupported request incorrectly disabled subsequent field handling');
   requireCheck(changed.stats.count===12321&&changed.gcode!==base.gcode&&doc.dirty&&doc.document!==original.document,'negative case edit not genuine');
   const u=await undo();await restored();
   return {verified:true,textBackend,mode:cos?'unsupported':fault||'corrupt',fallbackExact:true,base:base.stats,
    edit:{inputAckMs:active.ack,firstChangedRasterMs:active.firstRaster,settledMs:settled,referenceMs:changed.stats.referenceMs},undo:u,events:events(),timing:{...timing}};
  }else await healthy(base);
  if(hold){
   requireCheck(exact,'stale gate requires worker');const active=await edit('size · mm',30,36),deadline=performance.now()+120000;
   let h;
   while(performance.now()<deadline){h=events().find(e=>e.held&&e.count===12321&&e.extentBits!==base.stats.extentBits);if(h)break;if(window.failure)throw Error(window.failure);await new Promise(r=>setTimeout(r,20))}
   requireCheck(h,'actual completed changed-size ticket not held '+JSON.stringify(events()));
   const begin=performance.now();await send([...E.key(122,true,2),...E.key(122,false,2)]);const ack=performance.now()-begin;progressObserver=null;
   await window.editor.waitReady();const r=await restored();
   // Owner reply arrives asynchronously even after the exact cached undo
   // settles. Wait for the actual held ticket, not an unrelated counter.
   const matches=()=>events().filter(e=>e.session===h.session&&e.generation===h.generation&&e.serial===h.serial);
   const dropDeadline=performance.now()+5000;
   while(performance.now()<dropDeadline&&!matches().some(e=>e.stale||e.ok))await new Promise(r=>setTimeout(r,20));
   const matching=matches();
   requireCheck(matching.some(e=>e.stale)&&!matching.some(e=>e.ok)&&state().accepted===baseState.accepted&&r.stats.extentBits===base.stats.extentBits,'held completed old result was not dropped '+JSON.stringify(events()));
   requireCheck(ack<5000,'undo acknowledgement blocked');
   return {verified:true,textBackend,mode:'stale',exactGidUndo:true,held:h,dropped:matching,undoAckMs:ack,inputAckMs:active.ack,events:events(),timing:{...timing}};
  }
  for(const t of [{tag:'size',label:'size · mm',old:30,next:36},
    ...(exact?[{tag:'density',label:'knurl density',old:5,next:8},{tag:'material',label:'material',old:'Aluminum 6061',next:'Brass C360'},{tag:'face',label:'indexed face (0–5)',old:0,next:1}]:[])]){
   const before=state(),active=await edit(t.label,t.old,t.next);
   await window.editor.waitReady();const settled=performance.now()-active.start;progressObserver=null;
   const miss=t.tag==='size'||t.tag==='face',r=await inspect(exact&&miss),doc=await send([],'export'),after=state();
   const firstRaster=active.firstRaster,firstCaption=active.firstCaption;
   requireCheck(doc.dirty&&doc.document!==original.document&&active.ack<5000,'actual edit or input acknowledgement failed');
   if(t.tag==='size')requireCheck(r.stats.count===12321&&r.stats.extentBits!==base.stats.extentBits&&r.gcode!==base.gcode&&firstRaster!==null,'size geometry unchanged');
   if(t.tag==='face')requireCheck(r.stats.face===1&&r.stats.count===base.stats.count,'actual face edit not applied');
   if(exact&&miss){await healthy(r);requireCheck(after.requested===before.requested+1,'cold key did not issue exactly one worker request')}
   else requireCheck(after.requested===before.requested,'unchanged geometry or pure control issued columns');
   if(t.tag==='density'||t.tag==='material')requireCheck(r.poly===base.poly&&r.graph===base.graph&&r.stats.extentBits===base.stats.extentBits,'non-CAM edit changed sampled CAM plan: '+t.tag);
   if(t.tag==='density')requireCheck(r.gcode!==base.gcode,'density did not change the independently authored knurl finish program');
   if(t.tag==='material')requireCheck(r.gcode===base.gcode,'material changed reviewed program');
   if(t.tag==='size'&&window.editor.harnessPause){window.editor.testStage='after-edit';await new Promise(r=>window.editor.resumeProbe=r)}
   const u=await undo(),final=await restored(),restoredState=state();
   requireCheck(u.ack<5000&&restoredState.requested===after.requested,'undo retraced retained CAM memo or blocked');
   trials.push({edit:t.tag,inputAckMs:active.ack,firstChangedRasterMs:firstRaster,firstChangedCamCaptionMs:firstCaption,settledMs:settled,referenceMs:r.stats.referenceMs,edited:r.stats,restored:final.stats,undo:u,images:r.images,gcodeHash:await sha(r.gcode),camPolylineHash:await sha(r.poly),documentHash:await sha(doc.document),columnsBefore:before,columnsAfter:after});
  }
  return {verified:true,textBackend,mode:exact?'columns':'pure',exactResolvedCam:true,exactTypedGcode:true,exactGidUndo:true,base:base.stats,baseEvidence,baseColumns:baseState,trials,events:events(),timing:{...timing}};
 }finally{progressObserver=null}
};
