// Actual editor verification of the supported exact-F64 browser backend,
// not a synthetic fixture request. Every settled pixel is compared to the
// genuine current typed Lean reference after recording visible timings.
function analyticRaster(label){
    if(!held)return null;
    const items=allShapes(held.scene);
    const labels=items.filter(({shape:s})=>s[0]==='text'&&s[6].includes(label));
    for(const t of labels){
        const x=t.x+t.shape[1],y=t.y+t.shape[2];
        const near=items.filter(({shape:s,x:gx,y:gy})=>
            s[0]==='raster'&&s[5]===96&&s[6]===96&&
            x>=gx+s[1]&&x<=gx+s[1]+s[3]&&y>=gy+s[2]&&y<=gy+s[2]+s[4]);
        if(near.length===1){const s=near[0].shape;return{cols:s[5],rows:s[6],hex:s[7]}}
    }
    return null;
}
const EXACT_LABEL='Exact F64 · browser kernel';
const PURE_LABEL='Pure Lean fallback';
const exactLabel=()=>window.editor.texts().some(t=>t.text.includes(EXACT_LABEL));
const pureLabel=()=>window.editor.texts().some(t=>t.text.includes(PURE_LABEL));
async function exactF64Probe(){
    await window.editor.waitReady();
    const cube=docName==='fidget-cube',expectCorrupt=qp.get('expectFallback')==='1';
    const supported=cube&&!expectCorrupt;
    const actual=async(expected)=>{
        requireCheck(frame.field?.backend==='exact-f64','wrong explicit backend mode');
        requireCheck(!fidgetImage()&&!fidgetLabel(),'unexpected F32 renderer substitution');
        requireCheck(expected?exactLabel()&&!pureLabel():!exactLabel()&&pureLabel(),'wrong final analytic backend label');
        const im=analyticRaster(expected?EXACT_LABEL:PURE_LABEL);
        requireCheck(im,'actual labelled 96×96 analytic raster missing/ambiguous');
        const hash=await imageHash(im);
        const q=await send([],'checkFidgetRequest');
        requireCheck(q.verified&&q.resolution===512,'typed authored analytic request invalid');
        const graphHash=await bytesHash(new TextEncoder().encode(q.graph));
        // Independent original Lean/CAD numerical reference, not the worker's
        // own comparator. This intentionally occurs AFTER visible timing.
        const start=performance.now(),ref=await send([],'checkExactReference'),referenceMs=performance.now()-start;
        requireCheck(ref.resolution===96&&ref.rgba===im.hex,'final actual analytic paint differs from Lean reference');
        requireCheck(!(frame.progressive||[]).length,'settled image still provisional');
        if(expected){
            const e=fidgetEvents.findLast(e=>e.ok&&e.backend==='exact-f64'&&e.resolution===96&&
                e.requestedResolution===512&&e.hash===hash&&e.graphHash===graphHash&&e.sizeBits===q.sizeBits&&
                e.material===q.material&&e.scaleBits===q.scaleBits&&e.rgb===q.rgb);
            requireCheck(e&&frame.field.accepted>0,'actual labelled pixels not the matching accepted exact worker result');
            return {hash,q:{...q,graph:undefined,graphHash},event:e,referenceMs};
        }
        requireCheck(fidgetEvents.some(e=>e.ok===false&&e.backend==='exact-f64'),'worker fallback was not observed');
        requireCheck(!fidgetEvents.some(e=>e.ok&&e.backend==='exact-f64')&&frame.field.accepted===0,
          'unsupported/corrupt exact worker was incorrectly accepted');
        return {hash,q:{...q,graph:undefined,graphHash},referenceMs};
    };
    const original=await send([],'export'),base=await actual(supported);
    if(expectCorrupt){
        requireCheck(fidgetEvents.some(e=>e.ok===false&&e.error.includes('SHA-256')),'corrupt exact worker did not fail closed');
        return {verified:true,textBackend,exactFallback:true,corruptRejected:true,base,events:fidgetEvents,timing:window.editor.timing};
    }
    if(!cube){
        const typed=await send([],'checkFidgetRequest');
        requireCheck(/(^|\n)cos /.test(typed.graph),'unsupported genuine orbital cosine not exercised');
    }
    const label=supported?EXACT_LABEL:PURE_LABEL;
    const sizeLabel=cube?'size · mm':'diameter · mm',size=cube?30:28;
    const edit=async(name,old,next)=>{
        let t;try{t=literal(name,old)}catch(e){if(typeof old!=='string')throw e;t=literal(name,'"'+old+'"')}
        const previous=analyticRaster(label)?.hex,start=performance.now();
        let first=null,progressFrames=0;
        progressObserver=r=>{
            if((r.progressive||[]).length)progressFrames++;
            const im=analyticRaster(label);
            if(im&&im.hex!==previous)first??=performance.now()-start;
        };
        try{
            const x=t.x+3,y=t.y-t.size/2;
            await send([...E.press(x,y,0,true),...E.press(x,y,0,false)]);
            await send([...E.key(97,true,2),...E.key(97,false,2),...E.text(String(next)),...E.key(13,true,0),...E.key(13,false,0)]);
            return {start,ack:performance.now()-start,get first(){return first},get progressFrames(){return progressFrames}};
        }catch(e){progressObserver=null;throw e}
    };
    const undo=async()=>{
        const begin=performance.now();
        await send([...E.key(122,true,2),...E.key(122,false,2)]);
        return performance.now()-begin;
    };
    const restore=async()=>{
        const ack=await undo();await window.editor.waitReady();
        const restored=await send([],'export'),a=await actual(supported);
        requireCheck(restored.document===original.document&&a.hash===base.hash,'exact canonical GID or analytic bytes failed undo');
        return ack;
    };
    if(Number(qp.get('exactDelay'))>0){
        requireCheck(supported,'stale test requires supported field');
        const bits=new DataView(new ArrayBuffer(8));bits.setFloat64(0,36,true);
        const changedSizeBits=bits.getBigUint64(0,true).toString();
        const c=await edit(sizeLabel,size,36),deadline=performance.now()+60000;
        const debug=()=>JSON.stringify({field:frame?.field,events:fidgetEvents}).slice(-5000);
        const heldTicket=()=>fidgetEvents.findLast(e=>e.held&&e.backend==='exact-f64'&&
            e.session===frame.field.session&&e.generation===frame.field.generation&&
            BigInt(e.serial)>BigInt(base.event.serial)&&e.sizeBits===changedSizeBits);
        while(!heldTicket()&&performance.now()<deadline){
            if(!frame.busy)throw Error('No held actual changed-size analytic result '+debug());
            await new Promise(r=>setTimeout(r,20));
        }
        const obsolete=heldTicket();
        requireCheck(obsolete,'actual computed changed-size result was not held '+debug());
        const same=e=>e.session===obsolete.session&&e.generation===obsolete.generation&&e.serial===obsolete.serial;
        const ack=await undo(),cut=performance.now();
        requireCheck(frame.field.generation!==obsolete.generation,'actual undo did not supersede held ticket '+debug());
        await window.editor.waitReady();
        const restored=await send([],'export'),after=await actual(true);
        requireCheck(restored.document===original.document&&after.hash===base.hash,'rapid undo failed exact GID or Lean parity');
        while(!fidgetEvents.some(e=>same(e)&&e.stale)&&performance.now()<cut+5000)
            await new Promise(r=>setTimeout(r,25));
        requireCheck(fidgetEvents.some(e=>same(e)&&e.stale),'held exact result not observed stale '+debug());
        requireCheck(!fidgetEvents.some(e=>same(e)&&e.ok),'obsolete exact ticket delivered '+debug());
        requireCheck(c.ack<5000&&ack<5000,'input blocked on analytic worker');
        progressObserver=null;
        return {verified:true,textBackend,staleDropped:true,deliberateOwnerDelay:true,obsolete,
            inputAckMs:c.ack,undoAckMs:ack,exactGidUndo:true,base,after,events:fidgetEvents,timing:window.editor.timing};
    }
    const trials=[];
    try{
        if(cube){
            requireCheck(base.q.paths===18,'default true CNC path count');
            const requests=frame.field.requested,d=await edit('knurl density',5,8);
            await window.editor.waitReady();const settled=performance.now()-d.start,after=await actual(true);
            requireCheck(after.q.paths===30&&after.q.graphHash===base.q.graphHash&&after.hash===base.hash,'density changed analytic field or wrong true paths');
            requireCheck(frame.field.requested===requests,'independent analytic request recomputed');
            requireCheck(d.progressFrames===0,'unnecessary Lean progressive analytic render');
            trials.push({edit:'density',ack:d.ack,first:d.first,settled,referenceMs:after.referenceMs,undoAck:await restore()});
            const m=await edit('material','Aluminum 6061','Brass C360');
            await window.editor.waitReady();const mSettled=performance.now()-m.start,mat=await actual(true);
            requireCheck(mat.q.material==='Brass C360'&&mat.q.graphHash===base.q.graphHash&&mat.q.rgb!==base.q.rgb&&
                mat.hash!==base.hash&&mat.event.cacheHit,'material edit did not use same compiled exact graph');
            requireCheck(m.progressFrames===0,'redundant Lean progressive material render');
            trials.push({edit:'material',ack:m.ack,first:m.first,settled:mSettled,referenceMs:mat.referenceMs,undoAck:await restore()});
        }
        const beforeRequests=frame.field.requested,c=await edit(sizeLabel,size,cube?36:32);
        await window.editor.waitReady();const settled=performance.now()-c.start,other=await actual(supported);
        requireCheck(other.q.graphHash!==base.q.graphHash&&other.q.sizeBits!==base.q.sizeBits&&other.hash!==base.hash,'size edit failed correct actual geometry');
        requireCheck(frame.field.requested>beforeRequests,'new edited request did not reach backend');
        if(supported)requireCheck(c.progressFrames===0&&!other.event.cacheHit,'size change did not compile actual new exact graph');
        else requireCheck(fidgetEvents.filter(e=>e.ok===false&&e.backend==='exact-f64').length>=2&&
                !fidgetEvents.some(e=>e.error?.includes('disabled after host')),'unsupported field did not remain request-local fallback');
        const changed=await send([],'export');requireCheck(changed.document!==original.document&&changed.dirty,'actual authored GID did not change');
        if(window.editor.harnessPause){window.editor.testStage='after-edit';await new Promise(r=>window.editor.resumeProbe=r)}
        trials.push({edit:'size',ack:c.ack,first:c.first,settled,referenceMs:other.referenceMs,undoAck:await restore()});
        requireCheck(trials.every(t=>t.ack<5000&&t.undoAck<5000),'owner input acknowledgment unexpectedly blocked');
        return {verified:true,textBackend,explicitBackend:'exact-f64',supported,unsupportedFallback:!supported,
            exactFinalPaint:true,exactGidUndo:true,base,other,trials,events:fidgetEvents,timing:window.editor.timing};
    }finally{progressObserver=null}
}
if(exactStudy)window.editor.probe=exactF64Probe;
