#!/usr/bin/env python3
import hashlib,json,pathlib,sys
root=pathlib.Path(sys.argv[1])
p=root/"browser-spike/fidget-assets"
m=json.loads((p/"manifest.json").read_text())
assert m["format"]==1 and m["source"]=="434ed95392d424e78f3434c80c2785277b564865"
for k,name,limit in (("worker","fidget-worker.mjs",1000000),("glue","geometry_spike.js",2000000),("wasm","geometry_spike_bg.wasm",16000000)):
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
