#!/usr/bin/env python3
"""Checked exact isolated column specialization overlay."""
import json,sys,hashlib
from pathlib import Path
if len(sys.argv)!=3 or sys.argv[1] not in ("native","wasm"):
    raise SystemExit("usage: apply-column.py native|wasm <isolated root>")
mode,root=sys.argv[1],Path(sys.argv[2]).resolve()
here=Path(__file__).resolve().parent
if mode=="native":
    assert root.name=="column-native-work" and (root/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.34.0"
    dest=root
else:
    assert root.name=="wasm-port" and "column-ci-work" in root.parts
    assert (root/"project/wasm-profile").read_text().strip()=="current"
    assert (root/"project/wasm-source-tree").read_text().strip()=="1851adfb481cc920e6ff5d1ddb30f2be663415c3"
    dest=root/"project"
table=json.loads((here/(mode+"-transforms.json")).read_text())
pending={}
for e in table:
    p=(root/e["file"]).resolve()
    if root not in p.parents:raise SystemExit("bad transform path")
    text=pending.get(p)
    if text is None:text=p.read_text()
    n=text.count(e["old"])
    if n!=1:raise SystemExit(f'{p.relative_to(root)}: expected 1 context, got {n}: {e["old"][:120]!r}')
    pending[p]=text.replace(e["old"],e["next"],1)
for name in ("ColumnSpecialization.lean","ColumnBench.lean"):
    p=dest/"Progred"/name
    if p.exists():raise SystemExit("unexpected existing module: "+str(p))
    pending[p]=(here/name).read_text()
if mode=="native":
    p=root/"Spike/ColumnBenchMain.lean"
    if p.exists():raise SystemExit("unexpected native benchmark")
    pending[p]=(here/"ColumnBenchMain.lean").read_text()
for p,s in pending.items():
    p.write_text(s)
    print(hashlib.sha256(p.read_bytes()).hexdigest(),p.relative_to(root))
print("Applied",len(table),"checked column transforms and exact new modules")
