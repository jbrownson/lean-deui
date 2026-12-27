#!/usr/bin/env python3
"""Build optional implementation source-library fixtures from real native Lean.

Run in a native checkout with the pinned verified toolchain and built
progred_lean/source_library_probe. Each selected source matches a tracked
commit. GID snapshots are imported and checked by the actual normal Lean
frontend, then byte-exported and navigated through the native editor.
No module is embedded in Wasm and no fixture is downloaded until selected.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

MODULES = [
    ("editor-source-lean-data", "Progred/LeanData.lean", "LeanData · source graph",
     ("inductive Piece", "theorem checked_bytes", "def theoremSignature?")),
    ("editor-source-projection-fields", "Progred/ProjectionFields.lean", "ProjectionFields · layout laws",
     ("theorem along", "theorem projected")),
    ("editor-source-display", "Progred/Display.lean", "Display · projection vocabulary",
     ("inductive Stage", "inductive Editing", "def inLine", "inductive Node", "def Node.hasDisclosure")),
]
MAX_FIXTURE_BYTES = 16 * 1024 * 1024

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def run(repo, args, log):
    result = subprocess.run(args, cwd=repo, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log.write_bytes(result.stdout)
    require(result.returncode == 0, f"{args[0]} failed; see {log}")
    return result.stdout.decode("utf-8")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--source-commit", required=True)
    parser.add_argument("--project-dir", required=True, type=Path)
    parser.add_argument("--evidence-dir", required=True, type=Path)
    parser.add_argument("--importer", type=Path)
    parser.add_argument("--probe", type=Path)
    args = parser.parse_args()
    repo, project, evidence = (p.resolve() for p in (args.repo, args.project_dir, args.evidence_dir))
    importer = (args.importer or repo / ".lake/build/bin/progred_lean").resolve()
    probe = (args.probe or repo / ".lake/build/bin/source_library_probe").resolve()
    require(importer.is_file() and probe.is_file(), "Build the actual native importer and outline probe first.")
    commit = subprocess.check_output(["git", "-C", str(repo), "rev-parse", args.source_commit + "^{commit}"], text=True).strip()
    examples = project / "examples"
    examples.mkdir(parents=True, exist_ok=True)
    evidence.mkdir(parents=True, exist_ok=True)
    manifest = project / "source-library.json"
    require(not manifest.exists(), "Use a new generated source-library directory.")
    records = []
    for slug, file, title, expected_headings in MODULES:
        source = (repo / file).read_bytes()
        tracked = subprocess.check_output(["git", "-C", str(repo), "show", f"{commit}:{file}"])
        require(source == tracked, f"Native source differs from pinned commit: {file}")
        git_blob = subprocess.check_output(["git", "-C", str(repo), "rev-parse", f"{commit}:{file}"], text=True).strip()
        dest = examples / (slug + ".gid")
        ev = evidence / slug
        ev.mkdir(exist_ok=False)
        require(not dest.exists(), f"Fixture already exists: {dest}")
        log = run(repo, [str(importer), "import", file, str(dest), "--elaborate"], ev / "import.log")
        found = re.search(r"Imported (\d+) structured source blocks; exact byte roundtrip verified\.", log)
        refs = re.search(r"^0 raw recovery blocks; 0 parser/elaboration messages; (\d+) resolved reference occurrences\.$", log, re.M)
        require(found is not None and refs is not None, f"Import had recovery/diagnostics: {file}")
        blocks, occurrences = int(found.group(1)), int(refs.group(1))
        check = run(repo, [str(importer), "check", str(dest), "--trusted"], ev / "check.log")
        require(f"exported text elaborates: {blocks} blocks, {occurrences} resolved reference occurrences" in check,
                f"Trusted compiler check differs: {file}")
        exported = ev / "exported.lean"
        run(repo, [str(importer), "export", str(dest), str(exported)], ev / "export.log")
        require(exported.read_bytes() == source, f"Exact source export differs: {file}")
        gid = dest.read_bytes()
        require(0 < len(gid) <= MAX_FIXTURE_BYTES, f"Fixture exceeds existing runtime asset bound: {file}")
        run(repo, [str(probe), str(dest), file, str(ev)], ev / "probe.log")
        require((ev / "verified.txt").read_text().strip() == "true", f"Native navigation did not pass: {file}")
        outline = json.loads((ev / "outline.json").read_text())
        require(outline["file"] == file and outline["bytes"] == len(source) and outline["blocks"] == blocks,
                f"Real outline statistics differ: {file}")
        require(outline["proofChecked"] is False and outline["sameModuleReferences"] > 0,
                f"Outline lacks valid imported graph links: {file}")
        headings = {e["heading"] for e in outline["entries"]}
        require(all(h in headings for h in expected_headings), f"Parser-backed declaration headings absent: {file}")
        ids = {e["id"] for e in outline["entries"]}
        require(len(ids) == blocks and all(set(e["references"]) <= ids for e in outline["entries"]),
                f"An outline reference is not an actual declaration ID: {file}")
        record = {
            "id": slug, "file": file, "title": title,
            "sourceBlob": git_blob, "sourceBytes": len(source), "sourceSha256": sha(source),
            "gidBytes": len(gid), "gidSha256": sha(gid), "blocks": blocks,
            "sameModuleReferences": outline["sameModuleReferences"],
            "referenceBlocks": outline["referenceBlocks"], "resolvedImportOccurrences": occurrences,
        }
        records.append(record)
        (ev / "verified-module.json").write_text(json.dumps(record, indent=2) + "\n")
        print(json.dumps(record), flush=True)
    data = {
        "format": 1, "sourceCommit": commit,
        "schema": "imported-source-snapshot", "proofCheckedInBrowser": False,
        "modules": records,
    }
    manifest.write_text(json.dumps(data, indent=2) + "\n")
    print("Verified", len(records), "independent actual source snapshots; on-demand GID assets", flush=True)

if __name__ == "__main__":
    main()
