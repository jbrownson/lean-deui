#!/usr/bin/env python3
"""Checked staged source-only CAM memo experiment.
native: exact archived native c6f3f22 source. wasm: exact current prepared
editor after the already verified c51 profiling overlay. Never edit live repo.
"""
import hashlib,json,sys
from pathlib import Path
if len(sys.argv)!=3 or sys.argv[1] not in ("native","wasm"):
    raise SystemExit("usage: apply-cam.py native|wasm <isolated root>")
mode,root=sys.argv[1],Path(sys.argv[2]).resolve()
here=Path(__file__).resolve().parent
if mode=="native":
    assert root.name=="cam-native-work", "refusing nonisolated source"
    assert (root/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.34.0"
else:
    assert root.name=="wasm-port" and "profile-ci-work" in root.parts, "refusing nonisolated source"
    assert (root/"project/wasm-source-tree").read_text().strip()=="1851adfb481cc920e6ff5d1ddb30f2be663415c3"
    assert (root/"project/wasm-profile").read_text().strip()=="current"
table=json.loads((here/(mode+"-transforms.json")).read_text())
todo={}
for e in table:
    p=(root/e["file"]).resolve()
    if root not in p.parents:raise SystemExit("bad transform path")
    source=todo.get(p)
    if source is None:source=p.read_text()
    n=source.count(e["old"])
    if n!=1:raise SystemExit(f'{p.relative_to(root)}: expected 1 context, got {n}: {e["old"][:160]!r}')
    todo[p]=source.replace(e["old"],e["next"],1)
if mode=="native":
    p=root/"Spike/CAMMemoCheck.lean"
    if p.exists():raise SystemExit("unexpected existing native test")
    todo[p]=(here/"CAMMemoCheck.lean").read_text()
for p,source in todo.items():
    p.write_text(source)
    print(hashlib.sha256(p.read_bytes()).hexdigest(),p.relative_to(root))
print(f"Applied {len(table)} checked {mode} CAM memo transforms to {len(todo)} files")
