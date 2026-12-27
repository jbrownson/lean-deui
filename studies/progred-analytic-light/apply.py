#!/usr/bin/env python3
"""Apply audited unique replacements only to the exact pinned git blobs."""
from pathlib import Path
import hashlib
import json
import sys

BASE = {
    "Progred/ProgressiveRaster.lean": "5fa8dd94dd8753c37f67b910c4d35256e9aef971",
    "Progred/NativeField.lean": "bdb7466c9f22e4188c2d044711dead6eb762fbc1",
    "Progred/Outside.lean": "8d84563076527e5942e47c8f49d3fd82ab9fdc05",
    "Spike/ProgressiveInputCheck.lean": "ba5bce13ca89f9894f39ca671257ba31ac961517",
}

def blob_sha(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode("ascii") + data).hexdigest()

project = Path(sys.argv[1])
transforms = json.loads(Path(sys.argv[2]).read_text(encoding="utf-8"))
pending = {}
for t in transforms:
    name = t["file"]
    assert name in BASE, name
    if name not in pending:
        path = project / name
        data = path.read_bytes()
        assert blob_sha(data) == BASE[name], f"Wrong pinned blob: {name}"
        pending[name] = data.decode("utf-8")
    old, new = t["old"], t["next"]
    assert pending[name].count(old) == 1, f"Nonunique/missing anchor: {name}:{old[:96]}"
    pending[name] = pending[name].replace(old, new)
for name, content in pending.items():
    data = content.encode("utf-8")
    (project / name).write_bytes(data)
    print(f"{hashlib.sha256(data).hexdigest()}  {name}")
print(f"Applied {len(transforms)} exact transforms to {len(pending)} pinned files")
