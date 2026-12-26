#!/usr/bin/env python3
"""Exact study-only profile overlay, applied *after* prepare-project.sh.
No native/editor production file is modified. All replacements are checked
before any write; a stale context fails closed rather than patching blindly.
"""
import json, sys, hashlib
from pathlib import Path

if len(sys.argv)!=2:
    raise SystemExit("usage: profile-layers.py <isolated wasm-port study>")
root=Path(sys.argv[1]).resolve()
project=root/"project"
assert (project/"wasm-profile").read_text().strip()=="current", "current profile only"
assert (project/"wasm-source-tree").read_text().strip()=="1851adfb481cc920e6ff5d1ddb30f2be663415c3", "wrong native source tree"
assert root.name=="wasm-port" and "profile-ci-work" in root.parts, "refuse non-isolated checkout"
table=json.loads((Path(__file__).with_name("transforms.json")).read_text())
pending={}
for entry in table:
    name,old,new=entry["file"],entry["old"],entry["next"]
    path=(root/name).resolve()
    if root not in path.parents: raise SystemExit("invalid overlay path: "+name)
    source=pending.get(path)
    if source is None: source=path.read_text()
    n=source.count(old)
    if n!=1:
        raise SystemExit(f"{name}: expected exactly one transform context, got {n}: {old[:160]!r}")
    pending[path]=source.replace(old,new,1)
# Only after all old contexts match.
for path,source in pending.items():
    path.write_text(source)
    print(hashlib.sha256(path.read_bytes()).hexdigest(),path.relative_to(root),flush=True)
print("Applied",len(table),"checked profile transforms to",len(pending),"isolated files",flush=True)
