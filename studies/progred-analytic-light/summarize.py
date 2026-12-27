#!/usr/bin/env python3
from pathlib import Path
import json, re, sys

out = Path(sys.argv[1])
def parse(name):
    s = (out / (name + ".log")).read_text(encoding="utf-8")
    assert "exact raster, GID, G-code and generation passed." in s, name
    material = re.findall(r"Actual material settle=(\d+)ms material undo=(\d+)ms", s)
    size = re.findall(r"Actual size settle=(\d+)ms size undo=(\d+)ms", s)
    assert len(material) == len(size) == 1, name
    if name == "candidate":
        assert "Analytic complete-light exact keys, MRU, invalid/odd requests, cancellation and native priority checked." in s
        assert "two analytic light hits, no misses" in s
        assert "one analytic miss then exact hit" in s
    return dict(zip(("materialSettledMs", "materialUndoMs", "sizeSettledMs", "sizeUndoMs"),
                    [int(x) for x in (*material[0], *size[0])]))

baseline, candidate = parse("baseline"), parse("candidate")
summary = {
    "verified": True,
    "snapshot": "89ffc673851cd81ad5786d1dc556b98c98fae451",
    "backend": "actual native editor, pure Lean fallback",
    "sameAuthoredFixture": True,
    "exactReferenceRasterGidTypedGcode": True,
    "completeLightingOnly": True,
    "twoEntryMRU": True,
    "baseline": baseline,
    "candidate": candidate,
    "speedup": {k: (round(baseline[k]/v, 3) if v else None) for k,v in candidate.items()},
    "timingScope": "sequential actual editor events through Outside, after startup; independent reference checks outside timed intervals; single runner and pass, not a portable absolute benchmark",
}
print(json.dumps(summary, indent=2))
(out / "summary.json").write_text(json.dumps(summary, indent=2)+"\n", encoding="utf-8")
