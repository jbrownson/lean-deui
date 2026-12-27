async function bytesHash(bytes){
    const h=await crypto.subtle.digest('SHA-256',bytes);
    return Array.from(new Uint8Array(h),x=>x.toString(16).padStart(2,'0')).join('');
}
async function imageHash(im){
    requireCheck(im&&im.hex.length===im.cols*im.rows*8,'actual scene raster malformed');
    const a=new Uint8Array(im.hex.length/2);
    for(let i=0;i<a.length;i++)a[i]=parseInt(im.hex.slice(i*2,i*2+2),16);
    return bytesHash(a);
}
const fidgetImage=()=>images().find(i=>i.cols===512&&i.rows===512);
const fidgetLabel=()=>window.editor.texts().some(t=>t.text.includes('Fidget · browser Wasm'));
async function fidgetProbe(){
    await window.editor.waitReady();
    if(qp.get('expectFallback')==='1'){
        requireCheck(!fidgetImage()&&!fidgetLabel(),'corrupt asset falsely published native image');
        requireCheck(window.editor.texts().some(t=>t.text.includes('Pure Lean fallback')),'fallback label absent');
        requireCheck(fidgetEvents.some(e=>e.ok===false&&e.error.includes('SHA-256')),'corrupt asset did not fail closed');
        const pure=await send([],'checkProgressiveReference');
        requireCheck(images().some(i=>i.cols===96&&i.rows===96&&i.hex===pure.rgba),'actual final Lean fallback differs');
        return {verified:true,textBackend,corruptRejected:true,exactFallback:true,events:fidgetEvents,timing:window.editor.timing};
    }
    const cube=docName==='fidget-cube',sizeLabel=cube?'size · mm':'diameter · mm',initialSize=cube?30:28;
    const actual=async()=>{
        requireCheck(fidgetLabel()&&!window.editor.texts().some(t=>t.text.includes('Pure Lean fallback')),'real Fidget success label missing');
        const im=fidgetImage(),hash=await imageHash(im);
        const q=await send([],'checkFidgetRequest');
        requireCheck(q.verified&&q.resolution===512,'typed analytic request invalid');
        const graphHash=await bytesHash(new TextEncoder().encode(q.graph));
        const e=fidgetEvents.findLast(e=>e.ok&&e.hash===hash&&e.graphHash===graphHash&&e.scaleBits===q.scaleBits&&e.rgb===q.rgb&&e.sizeBits===q.sizeBits&&e.material===q.material&&e.backend==='fidget');
        requireCheck(e&&e.resolution===512,'actual scene is not the matching typed Fidget result');
        if(qp.get('fidgetVerify')==='1')requireCheck(e.audit===true,'uncached reference audit missing');
        requireCheck(!(frame.progressive||[]).length,'unexpected provisional fallback');
        return {hash,q:{...q,graph:undefined,graphHash},event:e};
    };
    const edit=async(label,old,next)=>{
        let t;
        try{t=literal(label,old)}catch(e){if(typeof old!=='string')throw e;t=literal(label,'"'+old+'"')}
        const previous=fidgetImage()?.hex,start=performance.now();let first=null,progressFrames=0;
        progressObserver=r=>{
            if((r.progressive||[]).length)progressFrames++;
            const im=fidgetImage();if(im&&im.hex!==previous)first??=performance.now()-start;
        };
        try{
            const x=t.x+3,y=t.y-t.size/2;
            await send([...E.press(x,y,0,true),...E.press(x,y,0,false)]);
            await send([...E.key(97,true,2),...E.key(97,false,2),...E.text(String(next)),...E.key(13,true,0),...E.key(13,false,0)]);
            return {start,ack:performance.now()-start,get first(){return first},get progressFrames(){return progressFrames}};
        }catch(e){progressObserver=null;throw e}
    };
    const undo=async()=>{
        const start=performance.now();
        await send([...E.key(122,true,2),...E.key(122,false,2)]);
        return performance.now()-start;
    };
    const original=await send([],'export'),base=await actual();
    const restore=async()=>{
        const ack=await undo();await window.editor.waitReady();
        const restored=await send([],'export'),a=await actual();
        requireCheck(restored.document===original.document&&a.hash===base.hash,'undo failed exact GID/Fidget image');
        return ack;
    };
    if(cube)requireCheck(base.q.paths===18,'default real knurl paths');
    const trials=[];
    if(Number(qp.get('fidgetDelay'))>0){
        const count=frame.field.requested,c=await edit(sizeLabel,initialSize,cube?36:32);
        const limit=performance.now()+60000;
        while(frame.field.requested===count&&performance.now()<limit){
            if(!frame.busy)throw Error('No deferred analytic request');
            await new Promise(r=>setTimeout(r,20));
        }
        requireCheck(frame.field.requested>count,'new analytic request not issued');
        const obsolete=frame.field.generation,ack=await undo();
        const cut=performance.now();await window.editor.waitReady();
        const restored=await send([],'export'),after=await actual();
        requireCheck(restored.document===original.document&&after.hash===base.hash,'rapid undo failed exact GID/Fidget image');
        // The worker's explicit delayed delivery may finish after the restored
        // model settled. Give it bounded time to emit the observed stale drop.
        const end=cut+5000;
        while(!fidgetEvents.some(e=>e.generation===obsolete&&e.stale)&&performance.now()<end)await new Promise(r=>setTimeout(r,25));
        requireCheck(fidgetEvents.some(e=>e.generation===obsolete&&e.stale),'old worker response not observed as stale');
        requireCheck(!fidgetEvents.some(e=>e.generation===obsolete&&e.ok),'obsolete response accepted');
        requireCheck(c.ack<5000&&ack<5000,'owner input blocked on Fidget render');
        progressObserver=null;
        return {verified:true,textBackend,staleDropped:true,obsolete,inputAckMs:c.ack,undoAckMs:ack,events:fidgetEvents,timing:window.editor.timing};
    }
    try{
        if(cube){
            const requests=frame.field.requested,d=await edit('knurl density',5,8);
            await window.editor.waitReady();const settled=performance.now()-d.start,b=await actual();
            requireCheck(b.q.paths===30&&b.q.graphHash===base.q.graphHash&&b.hash===base.hash,'density changed analytic geometry or wrong true path count');
            requireCheck(frame.field.requested===requests,'independent analytic request was redundantly rendered');
            requireCheck(d.progressFrames===0,'unexpected Lean progressive pass while Fidget active');
            trials.push({edit:'density',ack:d.ack,first:d.first,settled,undoAck:await restore()});
        }
        // Material now: prior actual Fidget geometry remains base (density edit did not rerender).
        const m=await edit('material','Aluminum 6061','Brass C360');await window.editor.waitReady();
        const mSettled=performance.now()-m.start,mat=await actual();
        requireCheck(mat.q.material==='Brass C360'&&mat.q.graphHash===base.q.graphHash&&mat.q.rgb!==base.q.rgb&&mat.hash!==base.hash&&mat.event.cacheHit,
          'material-only edit failed exact geometry cache/recolor');
        requireCheck(m.progressFrames===0,'redundant Lean progressive material render');
        trials.push({edit:'material',ack:m.ack,first:m.first,settled:mSettled,undoAck:await restore()});
        const c=await edit(sizeLabel,initialSize,cube?36:32);await window.editor.waitReady();const settled=performance.now()-c.start,after=await actual();
        requireCheck(after.q.graphHash!==base.q.graphHash&&after.q.scaleBits!==base.q.scaleBits&&after.hash!==base.hash&&!after.event.cacheHit,
          'dimension edit did not render actual new geometry/view');
        requireCheck(c.progressFrames===0,'redundant Lean progressive dimension render');
        const changed=await send([],'export');requireCheck(changed.document!==original.document&&changed.dirty,'actual authored graph did not change');
        if(window.editor.harnessPause){window.editor.testStage='after-edit';await new Promise(r=>window.editor.resumeProbe=r)}
        trials.push({edit:'size',ack:c.ack,first:c.first,settled,undoAck:await restore()});
        requireCheck(trials.every(t=>t.ack<5000&&t.undoAck<5000),'owner input blocked on Fidget');
        return {verified:true,textBackend,exactGidUndo:true,semanticKeyVerified:true,backend:'Fidget CPU browser Wasm',base,after,trials,events:fidgetEvents,timing:window.editor.timing};
    }finally{progressObserver=null}
}
if(fidgetStudy)window.editor.probe=fidgetProbe;
