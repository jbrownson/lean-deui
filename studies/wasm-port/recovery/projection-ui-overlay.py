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
assert source == git("show", "HEAD:" + name) == (repo / name).read_bytes(), "Native projection source differs"
manifest = {
    "base": base,
    "productionCommit": git("rev-parse", "HEAD").decode().strip(),
    "transformsSha256": sha256(transform_bytes).hexdigest(),
    "files": {name: sha256(source).hexdigest()},
}
(project / name).write_bytes(source)
(project / "wasm-projection-overlay.json").write_text(
    json.dumps(manifest, sort_keys=True, indent=2) + "\n", encoding="utf-8")
print(manifest["files"][name], name)
