#!/usr/bin/env python3
import hashlib,json,pathlib,subprocess,sys
root=pathlib.Path(sys.argv[1])
p=root/"browser-spike/fidget-assets"
m=json.loads((p/"manifest.json").read_text())
host=subprocess.check_output(["git","-C",str(root),"rev-parse","HEAD"],text=True).strip()
assert host in ("434ed95392d424e78f3434c80c2785277b564865","4d62c0a9edb17eb30c3af712b672e0b625ef86ef")
assert m["format"]==1 and m["source"]==host and m["exactWorkerSource"]=="4d62c0a9edb17eb30c3af712b672e0b625ef86ef"
assert m["exactSource"]=="31ef3bca621bd66b1dfd9397891ec706f514510f"
assert m["exact"]["bytes"]==21380 and m["exact"]["sha256"]=="640c4c5769d8272580006a45d35dac2edc728c14a1aa66a07fdc624dfd3eef0b"
entries=[("exact","exact-f64-worker.mjs",1000000)]
if any(k in m for k in ("worker","glue","wasm")):
    assert all(k in m for k in ("worker","glue","wasm"))
    entries += [("worker","fidget-worker.mjs",1000000),("glue","geometry_spike.js",2000000),("wasm","geometry_spike_bg.wasm",16000000)]
for k,name,limit in entries:
    d=m[k];b=(p/name).read_bytes()
    assert d["path"]=="/browser-spike/fidget-assets/"+name
    assert 0<len(b)==d["bytes"]<=limit
    assert hashlib.sha256(b).hexdigest()==d["sha256"],name
    print(k,len(b),d["sha256"])
# Manifest used by the actual owner is embedded; canonical compare accounting
# for sorting of manifest file vs insertion order. Match one exact declaration.
worker=(root/"browser-spike/worker.js").read_text()
prefix="const FIELD_ASSETS="
assert worker.count(prefix)==1
literal=worker.split(prefix,1)[1].split(";\n",1)[0]
assert json.loads(literal)==m
print("Exact asset descriptors embedded in owner worker; owner sha256",hashlib.sha256(worker.encode()).hexdigest())
