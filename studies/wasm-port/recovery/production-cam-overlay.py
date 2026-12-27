"""Apply only the proven native memo delta to the pinned current Wasm base.

The archived c6 source has already passed exact Git tree verification.
The tested migration is read from an immutable repository commit rather
than a mutable profiling script. A byte comparison to the real production
checkout prevents an accidental stale or divergent Wasm implementation.
Never touches the native checkout, and never runs on the historical profile.
"""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

repo, project = (Path(p).resolve() for p in sys.argv[1:])
tested = "4e272fc378282eefa3928f8b564be0b90df5271d"
base = "c6f3f2252dfd396efe005465c267bc69faa5a5b8"
expected = {"Progred/Prelude.lean", "Progred/Builtin.lean",
            "Progred/Skinny.lean", "Progred/Outside.lean",
            "examples/fidget-cube.gid"}

def git(*args):
    return subprocess.check_output(["git", "-C", str(repo), *args])

transforms = json.loads(git("show", tested + ":studies/progred-cam-optimize/native-transforms.json"))
assert {t["file"] for t in transforms} == expected | {"lakefile.lean"}
updated = {}
for t in transforms:
    name = t["file"]
    if name == "lakefile.lean":
        continue  # the 32-bit source archive does not include Lake
    if name not in updated:
        old = (project / name).read_bytes()
        assert old == git("show", base + ":" + name), "Wrong archived source: " + name
        updated[name] = old
    old, new = t["old"].encode("utf-8"), t["next"].encode("utf-8")
    assert updated[name].count(old) == 1, "Unexpected source: " + name
    updated[name] = updated[name].replace(old, new, 1)

# Validate the entire transaction before writing any changed file.
for name, result in updated.items():
    production = git("show", "HEAD:" + name)
    assert result == production == (repo / name).read_bytes(), "Production memo differs: " + name
manifest = {
    "base": base, "testedMigration": tested,
    "productionCommit": git("rev-parse", "HEAD").decode().strip(),
    "files": {name: sha256(result).hexdigest() for name, result in sorted(updated.items())}
}
for name, result in updated.items():
    (project / name).write_bytes(result)
    print(manifest["files"][name], name)
(project / "wasm-production-overlay.json").write_text(
    json.dumps(manifest, sort_keys=True, indent=2) + "\n", encoding="utf-8")
