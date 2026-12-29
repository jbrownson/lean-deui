#!/usr/bin/env python3
"""Local-only inspection of actual emitted C, unchanged across builds."""
import hashlib,json,pathlib,re,sys
root=pathlib.Path(sys.argv[1])
out=pathlib.Path(sys.argv[2])
if not root.is_dir():
    raise SystemExit("actual Lake emitted C directory missing")
helpers=re.compile(r"\b(lean_(?:(?:array|byte_array|float_array)_(?:set|uset|fset|push)|copy_(?:expand_array(?:_nonlinear)?|byte_array|float_array|sarray)))\s*\(")
definition=re.compile(r"^(?:LEAN_EXPORT|static)\s+[^()]+\s+([a-zA-Z0-9_]+)\([^;]*\)\s*\{")
files=[]
for p in sorted(root.rglob("*.c")):
    raw=p.read_bytes()
    lines=raw.decode("utf-8").splitlines()
    sites=[]
    fn=None
    for i,line in enumerate(lines):
        m=definition.match(line)
        if m:
            fn=m[1]
        if fn is None:
            continue
        for h in helpers.finditer(line):
            # The official emitter declares externs before definitions.
            # Keep exact preceding RC/reset/reuse context local.
            sites.append(dict(function=fn,line=i+1,helper=h[1],prior_context=lines[max(0,i-7):i+1]))
    files.append(dict(module=str(p.relative_to(root)),sha256=hashlib.sha256(raw).hexdigest(),sites=sites))
if not files or not any(f["module"]=="IdealTimelineRender.c" and f["sites"] for f in files):
    raise SystemExit("actual renderer emitted copy/update helper sites not found; inspect, do not infer coverage")
out.write_text(json.dumps(files,sort_keys=True,separators=(",",":"))+"\n")
