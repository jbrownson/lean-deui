"""Exact current-profile native projection UI migration.

The archived base was verified by prepare-project.sh. Check the committed
transform bytes and the complete resulting native source before writing.
No baseline migration, unpinned copy, or modification to the checkout.
"""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

repo, project = (Path(p).resolve() for p in sys.argv[1:])
base = "c6f3f2252dfd396efe005465c267bc69faa5a5b8"
name = "Progred/Cards.lean"
transforms_name = "studies/wasm-port/recovery/projection-ui-transforms.json"

def git(*args):
    return subprocess.check_output(["git", "-C", str(repo), *args])

transform_bytes = git("show", "HEAD:" + transforms_name)
assert transform_bytes == (repo / transforms_name).read_bytes()
transforms = json.loads(transform_bytes)
assert len(transforms) == 6 and all(t["file"] == name for t in transforms)
assert git("rev-parse", base + ":" + name).decode().strip() == "ead83c24d494e91edff03ee0c1c13374422492c5"
source = (project / name).read_bytes()
assert source == git("show", base + ":" + name), "Wrong archived projection source"
for t in transforms:
    old, new = t["old"].encode(), t["next"].encode()
    assert source.count(old) == 1, "Projection UI transform anchor differs"
    source = source.replace(old, new, 1)
# Apply the subsequently checked pure typed-append card to the exact
# original projection migration before comparing to native HEAD.
append_ui_snapshot = "4ed1639920a000fea98a37f7b0969a14301f680a"
append_ui_path = "studies/wasm-port/recovery/production-native-append-ui-transforms.json"
append_ui_bytes = git("show", "HEAD:" + append_ui_path)
assert append_ui_bytes == (repo / append_ui_path).read_bytes()
append_ui = json.loads(append_ui_bytes)
assert append_ui["snapshot"] == append_ui_snapshot
entries = [t for t in append_ui["files"] if t["path"] == name]
assert len(entries) == 1
entry = entries[0]
from hashlib import sha1
def blob(data):
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
assert git("rev-parse", append_ui_snapshot + ":" + name).decode().strip() == entry["base_blob_sha"]
assert source == git("show", append_ui_snapshot + ":" + name), "Wrong pre-append Cards source"
assert blob(source) == entry["base_blob_sha"]
for t in entry["transforms"]:
    old, new = t["old"].encode(), t["next"].encode()
    assert source.count(old) == 1, "Typed append card transform anchor differs"
    source = source.replace(old, new, 1)
assert blob(source) == entry["new_blob_sha"]
assert source == git("show", "HEAD:" + name) == (repo / name).read_bytes(), "Native projection source differs"
manifest = {
    "base": base,
    "productionCommit": git("rev-parse", "HEAD").decode().strip(),
    "transformsSha256": sha256(transform_bytes).hexdigest(),
    "nativeAppendUITransforms": sha256(append_ui_bytes).hexdigest(),
    "files": {name: sha256(source).hexdigest()},
}
(project / name).write_bytes(source)
(project / "wasm-projection-overlay.json").write_text(
    json.dumps(manifest, sort_keys=True, indent=2) + "\n", encoding="utf-8")
print(manifest["files"][name], name)
