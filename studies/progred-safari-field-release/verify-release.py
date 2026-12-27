#!/usr/bin/env python3
"""Fetch one pinned GitHub Actions production release; never modify its bytes."""
import hashlib,json,pathlib,re,stat,subprocess,sys,zipfile
from pathlib import Path
pin=json.loads(Path(sys.argv[1]).read_text())
work=Path(sys.argv[2]);work.mkdir(exist_ok=False)
assert pin["repository"]=="jbrownson/lean-deui"
assert pin["runId"]==52077537261
assert pin["headSha"]=="f70b1edae2d8f47b625d5b4962a9331677236462"
assert type(pin["artifactId"]) is int and pin["artifactId"]>0
assert type(pin["zipBytes"]) is int and 0<pin["zipBytes"]<1024**3
for k in ("zipSha256","manifestSha256"):
    assert re.fullmatch("[0-9a-f]{64}",pin[k]),("missing/invalid pin",k)
assert pin["artifactName"]=="progred-v11-static-release"
api=f"repos/{pin['repository']}/actions/artifacts/{pin['artifactId']}"
metadata=json.loads(subprocess.check_output(["gh","api",api]))
assert metadata["id"]==pin["artifactId"] and metadata["name"]==pin["artifactName"]
assert metadata["workflow_run"]["id"]==pin["runId"] and metadata["workflow_run"]["head_sha"]==pin["headSha"] and not metadata["expired"]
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
assert m["columnPreview"] is True and c["columnPreview"] is True
assert m["sourceLibrary"]==c["sourceLibrary"]
library=m["sourceLibrary"]
assert hashlib.sha256(json.dumps(library,sort_keys=True,separators=(",",":"),ensure_ascii=False).encode()).hexdigest()==pin["sourceLibrarySha256"],"Release source metadata differs from exact native fixture artifact"
assert library["format"]==1 and library["sourceCommit"]=="1c30609006e8c4f6db0e87a42b276d66f58c4ec5"
assert library["schema"]=="imported-source-snapshot" and library["proofCheckedInBrowser"] is False and library["gidLayout"]=="compact"
modules=[("editor-source-lean-data","Progred/LeanData.lean","40160135be97376b9df18863667546ec7ccbeb6f",13098,"051a03e959ddad63047f1b92a48db1fd069479c844b77b710ca7a88e27ccea85"),("editor-source-projection-fields","Progred/ProjectionFields.lean","65a1dfa6bbe82ad4e36d06ebe2e6342a7b211519",13254,"4c1feff4ef370339b8a5dc7996748cf782993565f7b657f4b55ec6a0b433bdde"),("editor-source-display","Progred/Display.lean","ace303b8a04fb77e7d4ca42bcae04f6cf55f82fe",30923,"a30c19fc099159a61178858c3d393aea40986c0f121e0181666925e7a11d9025")]
assert [(r["id"],r["file"],r["sourceBlob"],r["sourceBytes"],r["sourceSha256"]) for r in library["modules"]]==modules
assert c["fixtures"]==["odd-squares","fidget-cube","nonogram","evidence","programmable-slice","editor-source","woven-orb","fidget-cube-ideal","fidget-cube-ideal-160"]+[r[0] for r in modules]
by_id={r["id"]:r for r in m["fixtures"]}
for r in library["modules"]:
    f=by_id[r["id"]]
    assert f["sha256"]==r["gidSha256"] and f["bytes"]==r["gidBytes"] and 0<r["gidBytes"]<=2*1024*1024
    assert 0<r["sourceBytes"]<=128*1024 and r["gidBytes"]<r["canonicalGidBytes"]<=16*1024*1024
    for k in ("gidSha256","canonicalGidSha256","sourceSha256","outlineSha256"):
        assert re.fullmatch("[0-9a-f]{64}",r[k])
    assert r["sameModuleReferences"]>0 and r["referenceBlocks"]<=r["blocks"]
assert 0<m["columnAsset"]["bytes"]<2*1024*1024
assert set(m["fieldAssets"])=={"exact","worker","glue","wasm"}
assets=[*m["fieldAssets"].values(),m["idealAsset"],m["columnAsset"],m["script"],m["textCore"],*m["fonts"],*m["fixtures"],*m["wasmGzip"]["parts"],*m["modules"]["parts"]]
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
for extern in ("_progred_columns_configure","_progred_columns_copy_origins","_progred_columns_ingest","_progred_columns_accept","_progred_columns_take_origins"):
    assert extern in glue,extern
for extern in ("_progred_columns_configure","_progred_columns_copy_origins","_progred_columns_ingest"):
    assert extern in worker,extern
assert "sourceOutline" in worker and "sourceFocus" in worker and "sourceBack" in worker
assert "wasmBinary:runtime.takeWasm().buffer" in worker and "verified-wasm-bytes-only.wasm" in worker
assert "URL.createObjectURL" not in loader and "new Blob(" not in loader
assert not (base/"runtime/verified-wasm-bytes-only.wasm").exists()
# The independent actual Chromium column oracle is the exact same-run evidence
# artifact, not a reconstructed expectation or a different build.
ep=pin["evidence"]
assert ep["artifactName"]=="wasm-v11-release-evidence"
assert type(ep["artifactId"]) is int and ep["artifactId"]>0 and type(ep["zipBytes"]) is int and 0<ep["zipBytes"]<2*1024**3
assert re.fullmatch("[0-9a-f]{64}",ep["zipSha256"])
eapi=f"repos/{pin['repository']}/actions/artifacts/{ep['artifactId']}"
emeta=json.loads(subprocess.check_output(["gh","api",eapi]))
assert emeta["id"]==ep["artifactId"] and emeta["name"]==ep["artifactName"] and not emeta["expired"]
assert emeta["workflow_run"]["id"]==pin["runId"] and emeta["workflow_run"]["head_sha"]==pin["headSha"]
assert emeta["size_in_bytes"]==ep["zipBytes"] and emeta["digest"]=="sha256:"+ep["zipSha256"]
e=work/"combined-evidence.zip"
with e.open("wb") as f:subprocess.run(["gh","api",eapi+"/zip"],stdout=f,check=True)
assert e.stat().st_size==ep["zipBytes"] and sha(e)==ep["zipSha256"]
with zipfile.ZipFile(e) as z:
    paths=[i.filename for i in z.infolist()]
    assert len(set(paths))==len(paths)
    matches=[i for i in z.infolist() if i.filename=="column-audit/column-audit-evidence.json"]
    assert len(matches)==1 and 0<matches[0].file_size<=32*1024**2 and not stat.S_ISLNK(matches[0].external_attr>>16)
    audit_bytes=z.read(matches[0])
audit=json.loads(audit_bytes)
assert audit["releaseVersion"]==m["version"] and audit["verified"] and audit["wholeRasterPolylineGcodeGidParity"]
assert audit["results"]["column-stale"]["exactGidUndo"] and all(audit["results"][k]["fallbackExact"] for k in ("column-echo","column-bracket","column-corrupt"))
(work/"column-audit-evidence.json").write_bytes(audit_bytes)
result={"pin":pin,"actualVersion":m["version"],"wasmInput":m["wasmInput"],"wasmRaw":m["wasmRaw"],"assetCount":len(assets),"columnAuditSha256":hashlib.sha256(audit_bytes).hexdigest(),"verified":True}
(work/"provenance.json").write_text(json.dumps(result,indent=2))
print(json.dumps(result,indent=2))
