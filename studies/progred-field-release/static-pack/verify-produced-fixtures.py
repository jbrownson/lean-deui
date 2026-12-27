"""Verify the runtime package is actually carrying this build's GID bytes.

The loader already verifies every content hash and rejects tampering.
This additional acceptance binds both static pack variants to the exact
raw editor fixtures which were elaborated and edited in this CI run.
"""
from hashlib import sha256
import json
from pathlib import Path
import sys

project, root = (Path(p) for p in sys.argv[1:])
profile = (project / "wasm-profile").read_text().strip()
marker=project/"wasm-domain-fixtures"
domains=marker.exists() and marker.read_text().strip()=="1"
source_marker=project/"wasm-source-reader"
source_reader=source_marker.exists() and source_marker.read_text().strip()=="1"
assert not source_reader or domains
expected = ["odd-squares"] + (["fidget-cube"] if profile == "current" else []) + (["nonogram","evidence","programmable-slice"] if domains else []) + (["editor-source"] if source_reader else [])
assert profile=='current' and domains and source_reader
expected.extend(['woven-orb','fidget-cube-ideal','fidget-cube-ideal-160'])
assert (project / "wasm-production-overlay.json").exists() == (profile == "current")
manifests = list((root / "wasm-v1/runtime").glob("manifest-*.json"))
assert len(manifests) == 1
manifest = json.loads(manifests[0].read_bytes())
assert manifest["profile"] == profile
assert manifest.get("domainFixtures",False)==domains
assert manifest.get("sourceReader",False)==source_reader
assert [f["id"] for f in manifest["fixtures"]] == expected
for item in manifest["fixtures"]:
    raw = (project / "examples" / (item["id"] + ".gid")).read_bytes()
    static = (root / "wasm-v1" / item["path"]).read_bytes()
    assert raw == static
    assert len(raw) == item["bytes"]
    assert sha256(raw).hexdigest() == item["sha256"]
    print("PASS exact", item["id"], item["sha256"])
