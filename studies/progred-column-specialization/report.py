#!/usr/bin/env python3
"""Validate and summarize actual checked field-grid/plan/G-code parity."""
import argparse,json,statistics
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument("evidence",type=Path);p.add_argument("out",type=Path);a=p.parse_args()
text=a.evidence.read_text()
try:r=json.loads(text)
except json.JSONDecodeError:
    for line in reversed(text.splitlines()):
        try:
            x=json.loads(line)
            if isinstance(x,dict) and x.get("backend")=="exact Lean Float column specialization":r=x;break
        except json.JSONDecodeError:continue
    else:raise SystemExit("native log missing final benchmark result")
assert r["verified"] and r["backend"]=="exact Lean Float column specialization"
assert r["raysChecked"]==960 and r["badGridsChecked"]==48
assert [c["size"] for c in r["cases"]]==[30,36]
results=[]
for c in r["cases"]:
    assert c["gridBitwise"] and c["planBitwise"] and c["reviewGcodeIdentical"]
    assert c["gridSamples"]>0 and c["rowCount"]>0
    assert len(c["originalMs"])==len(c["specializedMs"])==2
    base=statistics.median(c["originalMs"]);fast=statistics.median(c["specializedMs"])
    assert base>0 and fast>0
    results.append({**c,"originalMedianMs":base,"specializedMedianMs":fast,
                    "speedup":base/fast,"latencyReductionPct":100*(base-fast)/base})
out={"verified":True,"backend":r["backend"],"raysChecked":r["raysChecked"],
     "badGridsChecked":r["badGridsChecked"],"cases":results,
     "note":"AB/BA grid-only timings, two warm runs per variant; compare each case within each CI runner. Native and Wasm on different runners. Kernel proof validates constant folding; sampled bitwise parity and checked error tests validate runtime guard, not physical CNC."}
a.out.write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps(out,indent=2))
