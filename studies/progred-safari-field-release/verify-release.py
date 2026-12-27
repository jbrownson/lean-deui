#!/usr/bin/env python3
"""Fetch one pinned GitHub Actions production release; never modify its bytes."""
import hashlib,json,pathlib,re,stat,subprocess,sys,zipfile
from pathlib import Path
pin=json.loads(Path(sys.argv[1]).read_text())
work=Path(sys.argv[2]);work.mkdir(exist_ok=False)
assert pin["repository"]=="jbrownson/lean-deui"
assert pin["runId"]==52060140617
assert type(pin["artifactId"]) is int and pin["artifactId"]>0
assert type(pin["zipBytes"]) is int and 0<pin["zipBytes"]<1024**3
for k in ("zipSha256","manifestSha256"):
    assert re.fullmatch("[0-9a-f]{64}",pin[k]),("missing/invalid pin",k)
assert pin["artifactName"]=="progred-field-static-release"
api=f"repos/{pin['repository']}/actions/artifacts/{pin['artifactId']}"
metadata=json.loads(subprocess.check_output(["gh","api",api]))
assert metadata["id"]==pin["artifactId"] and metadata["name"]==pin["artifactName"]
assert metadata["workflow_run"]["id"]==pin["runId"] and metadata["workflow_run"]["head_sha"]=="e1ec7f5c7c7c62206b0c69dfa7f0dd83c3b7736f" and not metadata["expired"]
assert metadata["size_in_bytes"]==pin["zipBytes"] and metadata["digest"]=="sha256:"+pin["zipSha256"],metadata
p=work/"release.zip"
with p.open("wb") as f:
    subprocess.run(["gh","api",api+"/zip"],stdout=f,check=True)
def sha(p):
    h=hashlib.sha256()
    with p.open("rb") as f:
        while b:=f.read(1024*1024):h.update(b)
    return h.hexdigest()
assert p.stat().st_size==pin["zipBytes"] and sha(p)==pin["zipSha256"],"downloaded ZIP mismatches exact pin"
root=work/"release"
with zipfile.ZipFile(p) as z:
    seen=set()
    for entry in z.infolist():
        rel=pathlib.PurePosixPath(entry.filename)
        assert not rel.is_absolute() and ".." not in rel.parts and "\\" not in entry.filename
        assert not stat.S_ISLNK(entry.external_attr>>16) and entry.filename not in seen
        seen.add(entry.filename)
    z.extractall(root)
base=root/"wasm-v1"
config=(base/"browser-spike/release-config.js").read_text()
assert config.startswith("self.PROGRED_RELEASE=") and config.rstrip().endswith(";")
c=json.loads(config[len("self.PROGRED_RELEASE="):].strip().removesuffix(";"))
assert c["sha256"]==pin["manifestSha256"]
assert c["path"]=="runtime/manifest-"+c["sha256"][:24]+".json"
manifest=base/c["path"]
assert sha(manifest)==pin["manifestSha256"]
m=json.loads(manifest.read_text())
assert m["version"]==c["version"]==pin["version"]
assert m["format"]==2 and m["profile"]==c["profile"]=="current"
assert m["ciHarness"] is False and c["ciHarness"] is False
assert m["wasmInput"]==c["wasmInput"]=="verified-bytes"
assert m["textBackend"]==c["textBackend"]=="browser"
assert m["domainFixtures"] is True and m["sourceReader"] is True
assert m["liveSwitch"] is True and c["liveSwitch"] is True
assert m["idealSweep"] is True and c["idealSweep"] is True
assert c["fixtures"]==[f["id"] for f in m["fixtures"]]
assert c["rendererModes"]==m["rendererModes"]==["exact-f64","fidget","lean"]
assert c["defaultRenderer"]==m["defaultRenderer"]=="exact-f64"
assert c["fixtures"]==["odd-squares","fidget-cube","nonogram","evidence","programmable-slice","editor-source","woven-orb","fidget-cube-ideal","fidget-cube-ideal-160"]
assert set(m["fieldAssets"])=={"exact","worker","glue","wasm"}
assets=[*m["fieldAssets"].values(),m["idealAsset"],m["script"],m["textCore"],*m["fonts"],*m["fixtures"],*m["wasmGzip"]["parts"],*m["modules"]["parts"]]
for a in assets:
    assert re.fullmatch(r"runtime/[A-Za-z0-9._-]+",a["path"])
    f=base/a["path"]
    assert f.stat().st_size==a["bytes"] and sha(f)==a["sha256"],a["path"]
glue=(base/m["script"]["path"]).read_text()
worker=(base/"browser-spike/worker.js").read_text()
loader=(base/"browser-spike/chunk-stream.js").read_text()
assert re.search(r'\bwasmBinary\s*=\s*Module(?:\["wasmBinary"\]|\.wasmBinary)',glue)
assert re.search(r'\binstantiateAsync\(\s*wasmBinary\s*,\s*wasmBinaryFile\s*,',glue)
assert "progredVerifiedWasm" not in glue and "progredVerifiedWasm" not in worker
assert "_progred_switch_with_backend" in glue and "_progred_switch_with_backend" in worker
assert "_progred_ideal_configure" in glue and "_progred_ideal_configure" in worker
assert "wasmBinary:runtime.takeWasm().buffer" in worker and "verified-wasm-bytes-only.wasm" in worker
assert "URL.createObjectURL" not in loader and "new Blob(" not in loader
assert not (base/"runtime/verified-wasm-bytes-only.wasm").exists()
result={"pin":pin,"actualVersion":m["version"],"wasmInput":m["wasmInput"],"wasmRaw":m["wasmRaw"],"assetCount":len(assets),"verified":True}
(work/"provenance.json").write_text(json.dumps(result,indent=2))
print(json.dumps(result,indent=2))
