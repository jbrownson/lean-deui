#!/usr/bin/env python3
"""Reduce actual browser regression profile events, not inferred geometry."""
import argparse, json, re, statistics
from pathlib import Path
from collections import defaultdict

ap=argparse.ArgumentParser()
ap.add_argument("evidence",type=Path)
ap.add_argument("out",type=Path)
a=ap.parse_args()
r=json.loads(a.evidence.read_text())
if not r.get("verified"): raise SystemExit("CNC regression failed")
if r.get("backend")!="pure Lean reference fallback": raise SystemExit("unexpected backend")
repeats=r["repeats"]
assert len(repeats)==6 and all(x["verified"] for x in repeats), "six actual validated repeated edits required"
assert sorted((x["kind"],x["index"]) for x in repeats)==[(k,i) for k in ["density","size"] for i in [1,2,3]]
assert r["initialCnc"]["verified"] and r["initialCnc"]["paths"]==18
assert r["editedCnc"]["verified"] and r["editedCnc"]["paths"]==30
assert r["finalTyped"]["verified"] and r["finalTyped"]["paths"]==18
assert r["initial"]==r["restored"] and r["initialImages"]==r["undoImages"]
assert r["initialImages"]!=r["editedImages"] and r["dirtyAfter"] and not r["dirtyUndo"]

def stats(xs):
    if not xs: return {"count":0}
    ys=sorted(xs)
    # Nearest-rank observed p95; small sample counts explicitly shown.
    p95=ys[max(0,(95*len(ys)+99)//100-1)]
    return {"count":len(ys),"minMs":min(ys),"medianMs":statistics.median(ys),"p95Ms":p95,"maxMs":max(ys)}

def parse(s):
    prefix,phase,label,b,e,detail=s.split("|",5)
    if prefix!="WASM DEBUG PROFILE": raise ValueError(s)
    start,end=int(b),int(e)
    if end<start: raise ValueError("nonmonotonic within event")
    kv=dict(x.split("=",1) for x in detail.split(";") if "=" in x)
    return {"phase":phase,"label":label,"begin":start,"end":end,"ms":end-start,"detail":kv,"rawDetail":detail}

records=[parse(s) for s in r["layerProfile"]]
assert records, "no actual profile output reached owner"
host=r["hostProfile"]; phases=r["profilePhases"]
expected={"cold"}|{f"{k}-{action}-{i}" for k in ["density","size"] for action in ["edit","undo"] for i in [1,2,3]}
assert set(p["name"] for p in phases)==expected and len(phases)==len(expected), "missing/duplicate actual phase"
assert any(e["phase"]=="layer-end" for e in records), "missing actual layer timings"

def analytic_name(s):return "analytic field view" in s.lower()

def summarize(p):
    i,j=p["recordFrom"],p["recordTo"]; h0,h1=p["hostFrom"],p["hostTo"]
    assert 0<=i<=j<=len(records) and 0<=h0<=h1<=len(host)
    rows=records[i:j]; ops=host[h0:h1]
    by=defaultdict(list);nested=defaultdict(lambda:defaultdict(list)); active=None; warnings=[]
    for e in rows:
        phase,label=e["phase"],e["label"]
        if phase=="layer-begin":
            if active is not None: warnings.append("layer begin before prior end: "+active)
            active=label
        elif phase=="layer-end":
            hit=e["detail"].get("hit")
            if hit not in ("true","false"):warnings.append("missing cache flag: "+label)
            if active!=label:warnings.append("unpaired layer end: "+label)
            by[(label,hit)].append(e["ms"]);active=None
        elif phase in ("typed","analytic") and active is not None:
            nested[active][phase].append(e["ms"])
    if active is not None:warnings.append("phase ended before layer returned: "+active)
    analytic_hits=sum(len(xs) for (label,hit),xs in by.items() if analytic_name(label) and hit=="true")
    analytic_misses=sum(len(xs) for (label,hit),xs in by.items() if analytic_name(label) and hit=="false")
    render_calls=sum(e["phase"]=="analytic" for e in rows)
    return {**p,"layerStats":[{"label":k[0],"hit":k[1],**stats(xs)} for k,xs in sorted(by.items(),key=lambda v:str(v[0]))],
        "nestedStages":{label:{key:stats(xs) for key,xs in kind.items()} for label,kind in nested.items()},
        "stageStats":{k:stats([e["ms"] for e in rows if e["phase"]==k]) for k in ["convert","typed","analytic","project","evaluate","pass"]},
        "analyticHits":analytic_hits,"analyticMisses":analytic_misses,"analyticFulfillCalls":render_calls,
        "hostWorkerMs":stats([o["workerMs"] for o in ops if o["kind"]=="worker" and o["workerMs"] is not None]),
        "hostRoundtripMs":stats([o["roundtripMs"] for o in ops if o["kind"]=="worker"]),
        "sceneApplyDrawMs":stats([o["applyAndDrawMs"] for o in ops if o["kind"]=="scene"]),
        "associationWarnings":warnings}

groups=[summarize(p) for p in phases]
density=[p for p in groups if p["name"].startswith("density-edit-")]
size=[p for p in groups if p["name"].startswith("size-edit-")]
# Do not fail merely because a predicted cache hit is absent: that is useful
# evidence. Fail if the intended analytic layer could not be identified at all,
# or size never triggered actual renderer despite the verified changed field.
assert any(p["analyticHits"]+p["analyticMisses"] for p in groups), "analytic layer label not observed"
assert any(p["analyticFulfillCalls"] for p in size), "changed size never invoked analytic effect"
warnings=[]
if any(p["analyticFulfillCalls"] for p in density):warnings.append("Density edit unexpectedly invoked analytic renderer; inspect exact request comparison.")
if not all(p["analyticHits"] for p in density):warnings.append("Not all density edits observed explicit analytic hits; inspect layer logs.")
summary={"verified":True,"backend":r["backend"],"caseCounts":{"density":3,"size":3},"timing":r["timing"],
    "warm":{"densityEdit":stats([x["editMs"] for x in repeats if x["kind"]=="density"]),
            "densityUndo":stats([x["undoMs"] for x in repeats if x["kind"]=="density"]),
            "sizeEdit":stats([x["editMs"] for x in repeats if x["kind"]=="size"]),
            "sizeUndo":stats([x["undoMs"] for x in repeats if x["kind"]=="size"])},
    "phases":groups,"warnings":warnings,
    "notes":"Nested stage durations and outer layer/pass durations overlap; do not sum them. Hit flag includes profiling duplicate lookup; one browser run, three warm edits per case."}
a.out.parent.mkdir(parents=True,exist_ok=True);a.out.write_text(json.dumps(summary,indent=2)+"\n")
print(json.dumps({"warm":summary["warm"],"warnings":warnings},indent=2))
for p in groups:
    print(f'{p["name"]}: elapsed={p["elapsedMs"]:.1f}ms analytic hit/miss/calls={p["analyticHits"]}/{p["analyticMisses"]}/{p["analyticFulfillCalls"]}')
    for l in p["layerStats"]:
        print(f'  {l["label"]} hit={l["hit"]} n={l["count"]} median={l["medianMs"]:.1f}ms')
print("Full profile:",a.out)
