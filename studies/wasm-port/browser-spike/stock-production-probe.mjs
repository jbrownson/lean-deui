/* CI-only: actual structured fidget-cube edits and visible production
   sampled-stock rasters. Reference computation follows visible timings. */
export async function stockProductionProbe(c){
 const {send,images,imageEvidence,literal,E,requireCheck,waitReady,observe,timing,textBackend}=c;
 await waitReady();
 const original=await send([],'export');
 const inspect=async()=>{
   const r=await send([],'checkStockPreview');
   requireCheck(r.verified&&r.lightEntries<=2,'actual stock/checked program oracle failed');
   const xs=images(),indices=xs.map((im,i)=>im.cols===r.resolution&&im.rows===r.resolution&&im.hex===r.rgba?i:-1).filter(i=>i>=0);
   requireCheck(indices.length===1,'actual settled six-face stock did not equal reference bytes');
   const evidence=await imageEvidence(xs),index=indices[0];
   const {rgba,gcode,...counts}=r;
   return {rgba,gcode,index,evidence,counts};
 };
 const base=await inspect(),trials=[];
 requireCheck(base.counts.paths===18&&base.counts.pointsPerPass===73&&base.counts.lightMisses>0,'default authored stock/cache');
 const edit=async(label,old,value)=>{
   let t;
   try{t=literal(label,old)}catch(e){if(typeof old!=='string')throw e;t=literal(label,'"'+old+'"')}
   const prior=images()[base.index]?.hex,start=performance.now();
   let firstStock=null,firstAny=null;
   const allPrior=images().map(i=>i.hex);
   observe(()=>{
      const xs=images(),now=performance.now();
      if(xs.length===allPrior.length&&xs.some((i,j)=>i.hex!==allPrior[j]))firstAny??=now-start;
      if(xs.length===allPrior.length&&xs[base.index]?.hex!==prior)firstStock??=now-start;
   });
   try{
    const x=t.x+3,y=t.y-t.size/2;
    await send([...E.press(x,y,0,true),...E.press(x,y,0,false)]);
    await send([...E.key(97,true,2),...E.key(97,false,2),...E.text(String(value)),...E.key(13,true,0),...E.key(13,false,0)]);
    return {start,ack:performance.now()-start,get firstStock(){return firstStock},get firstAny(){return firstAny}};
   }catch(e){observe(null);throw e}
 };
 const undo=async()=>{
   observe(null);
   const start=performance.now();
   await send([...E.key(122,true,2),...E.key(122,false,2)]);
   const ack=performance.now()-start;
   await waitReady();const settled=performance.now()-start;
   return {ack,settled};
 };
 const sameBase=async()=>{
   const restored=await send([],'export'),a=await inspect();
   requireCheck(restored.document===original.document&&!restored.dirty&&
     a.rgba===base.rgba&&a.gcode===base.gcode&&JSON.stringify(a.evidence)===JSON.stringify(base.evidence),
     'exact GID/full frame raster and typed checked G-code undo failed');
   return a;
 };
 try{
   let prior=base;
   for(const test of [
      {tag:'material',label:'material',old:'Aluminum 6061',value:'Brass C360',paths:18,points:73},
      {tag:'density',label:'knurl density',old:5,value:8,paths:30,points:73},
      {tag:'size',label:'size · mm',old:30,value:36,paths:18,points:73},
   ]){
     const active=await edit(test.label,test.old,test.value);
     await waitReady();const settled=performance.now()-active.start;
     observe(null);
     const next=await inspect(),changed=await send([],'export');
     requireCheck(next.counts.paths===test.paths&&next.counts.pointsPerPass===test.points&&next.rgba!==base.rgba&&
       changed.document!==original.document&&changed.dirty,'actual edited stock wrong or unchanged');
     if(test.tag==='material'){
       requireCheck(next.counts.material==='Brass C360'&&next.counts.lightHits>prior.counts.lightHits&&
         next.counts.lightMisses===prior.counts.lightMisses&&next.gcode===base.gcode,'material retraced geometry or changed offline code');
     }else{
       requireCheck(next.counts.lightMisses>prior.counts.lightMisses,'changed sampled geometry reused illumination');
       if(test.tag==='size')requireCheck(next.counts.baseMisses>prior.counts.baseMisses,'size reused old uncut grid');
       if(test.tag==='density')requireCheck(next.counts.baseMisses===prior.counts.baseMisses,'density resampled uncut grid');
     }
     requireCheck(active.firstStock!==null&&active.ack<5000,'stock first frame or input acknowledgement missing');
     const restore=await undo();prior=await sameBase();
     requireCheck(restore.ack<5000,'undo acknowledgement blocked');
     trials.push({edit:test.tag,inputAckMs:active.ack,firstChangedRasterMs:active.firstAny,firstStockMs:active.firstStock,
       settledMs:settled,referenceMs:next.counts.referenceMs,edited:next.counts,restored:prior.counts,undo:restore,
       finalImages:next.evidence});
   }
   return {verified:true,textBackend,exactStockReference:true,exactTypedGcode:true,exactGidUndo:true,
     boundedLightMemo:true,base:base.counts,trials,timing:timing()};
 }finally{observe(null)}
}
