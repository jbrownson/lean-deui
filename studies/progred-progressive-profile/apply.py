"""Isolated experiment only. Never run against production checkout."""
from pathlib import Path
import json, shutil, sys
mode, directory = sys.argv[1:]
root = Path(directory).resolve()
here = Path(__file__).resolve().parent
if mode == "native":
    assert (root / "lakefile.lean").exists()
    assert not (root / "Progred/ProgressiveBench.lean").exists()
    shutil.copyfile(here / "ProgressiveBench.lean", root / "Progred/ProgressiveBench.lean")
    shutil.copyfile(here / "ProgressiveBenchMain.lean", root / "Spike/ProgressiveBenchMain.lean")
    with (root / "lakefile.lean").open("a") as f:
        f.write("\nlean_exe progressive_bench where\n  root := `Spike.ProgressiveBenchMain\n  supportInterpreter := true\n")
elif mode == "wasm":
    assert (root / "project/wasm-profile").read_text().strip() == "current"
    assert (root / "project/wasm-text-backend").read_text().strip() == "browser"
    assert not (root / "project/Progred/ProgressiveBench.lean").exists()
    shutil.copyfile(here / "ProgressiveBench.lean", root / "project/Progred/ProgressiveBench.lean")
    for t in json.loads((here / "wasm-transforms.json").read_text()):
        p = root / t["file"]
        s = p.read_text()
        assert s.count(t["old"]) == 1, "Unexpected source: " + t["file"]
        p.write_text(s.replace(t["old"], t["next"], 1))
else:
    raise ValueError(mode)
