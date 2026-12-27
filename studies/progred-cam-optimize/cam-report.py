#!/usr/bin/env python3
"""Check actual semantic memo counters and report observed warmed workload.
Distinct diameters 36,34,38 deliberately miss. Default 30 retained for undo.
"""
import argparse,json,statistics
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument("evidence",type=Path);p.add_argument("profile",type=Path);p.add_argument("out",type=Path)
a=p.parse_args()
r=json.loads(a.evidence.read_text());profile=json.loads(a.profile.read_text())
assert r["verified"] and profile["verified"] and r["finalTyped"]["verified"],"regression failed"
assert r["backend"]=="pure Lean reference fallback","unexpected renderer"
rows=r["repeats"];assert len(rows)==6 and all(x["verified"] for x in rows)
sizes=[x["size"] for x in rows if x["kind"]=="size"]
assert sorted(sizes)==[34,36,38],"distinct real size misses not exercised"
for x in rows:
    before,after,undo=x["memoBefore"],x["memoAfter"],x["memoUndo"]
    assert all(0<=m["entries"]<=2 for m in (before,after,undo))
    if x["kind"]=="density":assert after["misses"]==before["misses"] and after["hits"]>before["hits"],"density should reuse semantic preview"
    else:assert after["misses"]>before["misses"],"new diameter must recalculate"
    assert undo["misses"]==after["misses"] and undo["hits"]>after["hits"],"undo must reuse memo"
def med(k,action):return statistics.median(x[action+"Ms"] for x in rows if x["kind"]==k)
# Independent records from the actual effect, including misses that took the
# normal CAD computation. Exact cache state checks above are stronger than
# merely matching a log or timing threshold.
phase_cam=[]
for phase in profile["phases"]:
    for l in phase["layerStats"]:
        if "cam preview" in l["label"].lower():
            phase_cam.append({"phase":phase["name"],**l})
events=[s for s in r["layerProfile"] if s.startswith("WASM DEBUG PROFILE|machining-semantic|")]
assert any("hit=true" in s for s in events) and any("hit=false" in s for s in events),"missing real semantic effect timing"
result={"verified":True,"timingMedianMs":{k+action:med(k,action) for k in ("density","size") for action in ("edit","undo")},
        "repeats":rows,"actualCamLayers":phase_cam,"semanticEffectEvents":events,
        "notes":"Same exact guard and authored geometry; density and undo may hit while syntax cache misses. True size misses use 36/34/38, compare 36 first against prior 36 baseline, not a numerical median across different sizes. No causal speed claim without measured results."}
a.out.write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps(result,indent=2))
