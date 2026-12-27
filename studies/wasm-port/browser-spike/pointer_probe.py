"""CI-only physical Chromium pointer/wheel regression for the real math editor.

Run after the existing math and optional Unicode probe restored the document.
No model state is set by this helper: input is from Playwright's actual mouse
and keyboard; the existing read/export harness only observes the outcome.
"""
from pathlib import Path
import hashlib
import struct
import time


def _wait_value(page, literal, result):
    page.wait_for_function(
        """({literal,result}) => {
            const e=window.editor;
            if(e?.failed)throw Error(e.failed);
            if(!e?.ready||e.frame?.busy)return false;
            const ts=e.texts();
            return ts.some(t=>t.text===literal)&&
                   ts.some(t=>t.text.includes(result));
        }""",
        arg={'literal':str(literal),'result':str(result)},timeout=90000)


def _export(page):
    return page.evaluate("()=>window.editor.send([],'export')")


def _target(page):
    # Same literal as mathProbe; convert actual scene coordinates into CSS.
    hit=page.evaluate("""() => {
        const cv=document.querySelector('#cv'),r=cv.getBoundingClientRect();
        const t=window.editor.texts().find(t=>t.text==='10'&&
            t.x>=0&&t.x<cv.width&&t.y>=0&&t.y<cv.height);
        if(!t)throw Error('visible math literal 10 absent');
        return {x:r.left+(t.x+3)*r.width/cv.width,
                y:r.top+(t.y-t.size/2)*r.height/cv.height,
                sx:r.width/cv.width,sy:r.height/cv.height};
    }""")
    assert hit['sx']>0 and hit['sy']>0,hit
    return hit


def _drag(page, path):
    t=_target(page)
    page.mouse.move(t['x'],t['y'])
    # Observe the real Pointer Events capture lifecycle without a fake event.
    page.evaluate("""() => {
        const cv=document.querySelector('#cv');
        window.__pointerCaptureEvidence={got:0,lost:0};
        const evidence=window.__pointerCaptureEvidence;
        cv.addEventListener('gotpointercapture',()=>evidence.got++,{once:true});
        cv.addEventListener('lostpointercapture',()=>evidence.lost++,{once:true});
    }""")
    page.keyboard.down('Control')
    try:
        page.mouse.down(button='left')
        try:
            for dx,dy in path:
                page.mouse.move(t['x']+dx*t['sx'],t['y']+dy*t['sy'])
        finally:
            page.mouse.up(button='left')
    finally:
        page.keyboard.up('Control')
    return page.evaluate("window.__pointerCaptureEvidence")


def _wheel(page):
    # Observe the actual worker call while forwarding it unchanged. Chromium
    # sends pixel-mode wheel input; 80 CSS px is 2 core scroll units, not 80.
    page.evaluate("""() => {
        const original=Worker.prototype.postMessage,packets=[];
        window.__wheelEvidence={original,packets};
        Worker.prototype.postMessage=function(msg,...rest){
            if(msg?.op==='step'&&typeof msg.arg==='string'){
                const query=JSON.parse(msg.arg);
                if(query.op==='events'&&query.words?.[1]===5)
                    packets.push(query.words);
            }
            return original.call(this,msg,...rest);
        };
    }""")
    try:
        page.mouse.wheel(0,80)
        page.wait_for_function("window.__wheelEvidence.packets.length>0",timeout=10000)
        packets=page.evaluate("window.__wheelEvidence.packets")
        assert len(packets)==1 and len(packets[0])==10,packets
        words=packets[0]
        dx=struct.unpack('>d',struct.pack('>II',*words[6:8]))[0]
        dy=struct.unpack('>d',struct.pack('>II',*words[8:10]))[0]
        assert words[:2]==[9,5] and dx==0 and dy==-2,(words,dx,dy)
        return {'pixelDeltaY':80,'coreDeltaY':dy}
    finally:
        # Do not keep protocol instrumentation in the page.
        page.evaluate("""() => {
            Worker.prototype.postMessage=window.__wheelEvidence.original;
            delete window.__wheelEvidence;
        }""")


def pointer_probe(page,out,prefix):
    out=Path(out);initial=_export(page)
    assert initial['document'] and not initial['dirty'], 'math probe must be restored'
    _wait_value(page,10,165)
    results=[]
    # Both paths end 16 logical px right of the press. The second passes
    # through a coarser precision band (24 px above): Scrub.travel's
    # ordered vertical gain and monotonic snapping produce 20, not 14.
    for name,path,value,result in [
        ('straight',[(4,0),(8,0),(12,0),(16,0)],14,455),
        ('bent',[(4,0),(4,-24),(8,-24),(8,0),(16,0)],20,1330),
    ]:
        start=time.monotonic();capture=_drag(page,path)
        assert capture=={'got':1,'lost':1},capture
        _wait_value(page,value,result)
        changed=_export(page)
        assert changed['dirty'] and changed['document']!=initial['document'],name
        assert '0x'+value.to_bytes(8,'little').hex() in changed['document'],name
        page.screenshot(path=str(out/(prefix+'-pointer-'+name+'.png')))
        page.keyboard.press('Control+z')
        _wait_value(page,10,165)
        restored=_export(page)
        assert restored['document']==initial['document'] and not restored['dirty'],name
        results.append({'name':name,'path':path,'value':value,'result':result,
            'capture':capture,'exactUndo':True,
            'changedSha256':hashlib.sha256(changed['document'].encode()).hexdigest(),
            'elapsedMs':round((time.monotonic()-start)*1000)})
    page.screenshot(path=str(out/(prefix+'-pointer-undo.png')))
    wheel=_wheel(page)
    restored=_export(page)
    assert restored['document']==initial['document'] and not restored['dirty']
    # Return to the prior page position for subsequent gallery checks.
    page.mouse.wheel(0,-80)
    return {'verified':True,'initialSha256':hashlib.sha256(initial['document'].encode()).hexdigest(),
            'paths':results,'wheel':wheel}
