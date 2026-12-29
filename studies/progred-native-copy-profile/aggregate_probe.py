#!/usr/bin/env python3
"""Whitelisted aggregate copy metrics only; never output raw PC, paths or logs."""
import json,pathlib,re,statistics,sys
work=pathlib.Path(sys.argv[1])
out=pathlib.Path(sys.argv[2])
metric=re.compile(r"COPYPROBE id=(\d+) name=([a-z0-9-]+) mode=(\d+) res=(\d+) us=(\d+) setup_us=(\d+) raster_us=(\d+) first_partial_us=(\d+) hits=(\d+) misses=(\d+) changed=(\d+)")
site=re.compile(r"PP_SITE (\d+) (\d+) (\d+) (\d+) (\S+) "+" ".join(["(\d+)"]*10))
end=re.compile(r"PP_END (\d+) (\d+) (\d+) (\d+) (\d+)")
expected={1:"local-edit-160",2:"warm-near-160",3:"cold-start-160",4:"local-edit-256",5:"future-insert-256",6:"future-delete-256"}
def group(symbol):
    # dladdr can name a nearby exported function; label these only as
    # observed caller groups. Exact counts are by runtime helper type.
    for key,tag in (("IdealRevision_Packed","packed"),("IdealTimeline_Entry","entry"),("IdealTimeline_render","render"),("ProgressiveRaster","progressive"),("IdealTimeline","timeline"),("IdealRevision","revision")):
        if key in symbol:
            return tag
    return "unresolved-or-other"
def read(label,which,wrapped):
    rows={}
    stdout=(work/f"{label}.{which}.private.out").read_text()
    for line in stdout.splitlines():
        if not line.startswith("COPYPROBE "): continue
        m=metric.fullmatch(line)
        if not m: raise ValueError("metric shape")
        rid=int(m[1]); name=m[2]
        mode,res,us,setup,raster,first,hits,misses,changed=map(int,m.groups()[2:])
        if rid in rows or expected.get(rid//10)!=name or res!=(160 if rid//10<=3 else 256) or hits+misses!=res*res or us<=0 or setup+raster>us+2 or first>us:
            raise ValueError("metric account")
        rows[rid]=dict(name=name,mode=mode,res=res,us=us,setup_us=setup,raster_us=raster,first_partial_us=first,hits=hits,misses=misses,changed=changed)
    if stdout.splitlines().count("PASS actual renderer copy diagnostics and independent raw/RGBA")!=1:
        raise ValueError("missing raw parity gate")
    ids={10*x+i for x in expected for i in (range(4) if wrapped else range(1))}
    if set(rows)!=ids or any(rows[x]["mode"]!=(int(x%10 in (1,2)) if wrapped else 0) for x in rows):
        raise ValueError("missing cases")
    counts={x:[] for x in rows}; ended=set()
    for line in (work/f"{label}.{which}.private.err").read_text().splitlines():
        if line.startswith("PP_SITE "):
            m=site.fullmatch(line)
            if not m: raise ValueError("site shape")
            rid,kind,op,offset=map(int,m.groups()[:4]); sym=m[5]
            calls,shared,exclusive,copies,copybytes,allocbytes,lo,hi,invalid,mismatches=map(int,m.groups()[5:])
            if rid not in rows or rid in ended or rows[rid]["mode"]!=1 or kind not in (1,2,3) or op not in (1,2,3,4) or calls!=shared+exclusive or copies>calls or allocbytes<copybytes or lo>hi or invalid or mismatches:
                raise ValueError("site account or actual/predicted copy mismatch")
            counts[rid].append(dict(kind=kind,op=op,caller=group(sym),calls=calls,shared=shared,copies=copies,copybytes=copybytes,allocbytes=allocbytes))
        elif line.startswith("PP_END "):
            m=end.fullmatch(line)
            if not m: raise ValueError("end shape")
            rid,mode,sites,dropped,foreign=map(int,m.groups())
            if rid not in rows or rid in ended or rows[rid]["mode"]!=mode or sites!=len(counts[rid]) or dropped or foreign or (mode==0 and sites):
                raise ValueError("incomplete/split-thread instrumentation")
            ended.add(rid)
    if set(rows)!=ended: raise ValueError("missing end counters")
    for rid,row in rows.items():
        bytype={}
        for x in counts[rid]:
            key=(x["kind"],x["op"],x["caller"])
            agg=bytype.setdefault(key,dict(kind=key[0],op=key[1],caller_group=key[2],calls=0,shared=0,copies=0,copybytes=0,allocbytes=0))
            for k in ("calls","shared","copies","copybytes","allocbytes"): agg[k]+=x[k]
        row["counts"]=list(bytype.values())
        if wrapped and row["mode"] and not row["counts"]: raise ValueError("no observed emitted helper calls")
    return rows
def main():
    result={}
    inspection={}
    for label in ("baseline","packed","structural"):
        # Local C contexts are not exported. Count actual static helper
        # call sites and ownership-operation context for public modules.
        before=json.loads((work/f"{label}.emitted-before.private.json").read_text())
        after=json.loads((work/f"{label}.emitted-after.private.json").read_text())
        if before!=after:
            raise ValueError("actual emitted C changed")
        relevant={"IdealTimelineRender.c","IdealRevision.c","IdealTimeline.c","ProgressiveRaster.c"}
        modules=[]
        for entry in before:
            if entry["module"] not in relevant:
                continue
            helpers={}
            rc_contexts=0
            direct_copies=0
            for s in entry["sites"]:
                helper=s["helper"]
                helpers[helper]=helpers.get(helper,0)+1
                if helper.startswith("lean_copy_"): direct_copies+=1
                if any("lean_inc" in line or "lean_dec" in line or "lean_is_exclusive" in line for line in s["prior_context"]):
                    rc_contexts+=1
            modules.append(dict(module=entry["module"],helper_sites=helpers,rc_context_sites=rc_contexts,direct_copy_sites=direct_copies))
        if not any(x["module"]=="IdealTimelineRender.c" and x["helper_sites"] for x in modules):
            raise ValueError("missing actual emitted renderer sites")
        inspection[label]=modules
        controls=read(label,"control",False)
        wrapped=read(label,"wrapped",True)
        cases=[]
        for baseid,name in expected.items():
            ref=controls[baseid*10]
            obs=[wrapped[baseid*10+i] for i in range(4)]
            for r in obs:
                if (r["hits"],r["misses"],r["changed"])!=(ref["hits"],ref["misses"],ref["changed"]):
                    raise ValueError("control and wrapped workload differ")
            off=[x["us"] for x in obs if not x["mode"]]
            on=[x for x in obs if x["mode"]]
            cases.append(dict(name=name,uninstrumented=ref,wrapped_off_us=off,
                              control_ratio=statistics.median(off)/ref["us"],
                              timing_overhead_flag=statistics.median(off)>max(1.10*ref["us"],ref["us"]+3000),
                              instrumented=on))
        result[label]=cases
    summary=dict(schema=1,correctness_passed=True,
                 counting_scope="actual direct emitted helper calls in wrapped Progred modules; not whole runtime allocator or uninstrumented operation count",
                 bytes="logical copied input payload and new destination capacity, not total allocation incl headers/refcount traffic",
                 caller_group="observed return-address symbol grouping; local generated C inspection required for field attribution",
                 version_order=["baseline","packed","structural"],
                 order_caveat="sequential versions on same host, ABBA within each case; timings may reflect thermal or host load drift",
                 emitted_c_identical_between_control_and_wrapped=True,static_emitted_inspection=inspection,
                 result=result)
    out.write_text(json.dumps(summary,sort_keys=True,indent=2)+"\n")
try:
    main()
except (ValueError,OSError,TypeError,KeyError):
    out.write_text(json.dumps(dict(schema=1,correctness_passed=False,stage="diagnostic-aggregate"))+"\n")
    raise SystemExit(2)
