#!/usr/bin/env python3
"""Build explicit authoritative Progred GID modules into an already prepared
isolated artifact root. The planner decodes GID headers and verifies cached
external .olean import closure. It is not Lake, a native linker, a general
text-source scheduler, or an incremental cache. Never deletes inputs or
overwrites selected artifacts."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--cli", type=Path, required=True)
    parser.add_argument("--reference-lib", type=Path)
    parser.add_argument("--planner", type=Path, help="Optional native build of Plan.lean")
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("inputs", nargs="+")
    args = parser.parse_args()
    here = Path.cwd().resolve()
    lib = here / ".lake/build/lib/lean"
    assert lib.is_dir(), "Prepare a separate full artifact root first"
    evidence = args.evidence.resolve()
    evidence.mkdir(parents=True, exist_ok=True)
    plan_path = evidence / "plan.json"
    if plan_path.exists():
        raise SystemExit(f"Refusing existing plan: {plan_path}")
    sources = {Path(x).resolve(): sha(Path(x)) for x in args.inputs}
    if len(sources) != len(args.inputs):
        raise SystemExit("Duplicate GID source paths")
    if any(not src.is_relative_to(here) or not src.name.endswith(".lean.gid") for src in sources):
        raise SystemExit("All selected GIDs must be under the current explicit package root")

    lean = args.lean.resolve()
    cli = args.cli.resolve()
    env = dict(os.environ)
    env["PATH"] = f"{lean.parent}{os.pathsep}{env.get('PATH', '')}"
    env.pop("LEAN_SYSROOT", None)
    env.pop("LEAN_PATH", None)
    # The planner's own code is immutable. Its actual artifact checks
    # explicitly reset Lean's search path to the disposable target root.
    if args.planner:
        command = [str(args.planner.resolve()), *args.inputs]
        planner_env = env
    else:
        if not args.reference_lib:
            raise SystemExit("Provide --planner or --reference-lib")
        planner = Path(__file__).resolve().with_name("Plan.lean")
        command = [str(lean), "--run", str(planner), *args.inputs]
        planner_env = dict(env, LEAN_PATH=str(args.reference_lib.resolve()))
    import time
    started = time.monotonic()
    raw = subprocess.check_output(command, env=planner_env)
    print(f"Decoded package plan and cached import closure in {time.monotonic()-started:.3f}s", flush=True)
    plan = json.loads(raw)
    if plan.get("schema") != "ProgredGidPlan/1":
        raise SystemExit("Unsupported package plan schema")

    planned = {}
    built = set()
    for node in plan["modules"]:
        name = node["module"]
        parts = name.split(".")
        if any(not part or not all(c.isascii() and (c.isalnum() or c == "_") for c in part) for part in parts):
            raise SystemExit(f"Nonportable module name: {name}")
        if name in built:
            raise SystemExit(f"Duplicate selected module {name}")
        for edge in node["imports"]:
            if edge["selected"] and edge["module"] not in built:
                raise SystemExit(f"Invalid dependency order: {name} imports {edge['module']}")
        built.add(name)
        src = (here / node["source"]).resolve()
        expected_src = here.joinpath(*parts[:-1], parts[-1] + ".lean.gid")
        if src != expected_src or src not in sources:
            raise SystemExit(f"Wrong GID source identity for {name}")
        if src.with_suffix("").exists():
            raise SystemExit(f"Competing text source: {src.with_suffix('')}")
        artifact = (here / node["artifact"]).resolve()
        expected_artifact = lib.joinpath(*parts[:-1], parts[-1] + ".olean")
        if artifact != expected_artifact or not artifact.is_relative_to(lib):
            raise SystemExit(f"Wrong target artifact {artifact}")
        if list(artifact.parent.glob(parts[-1] + ".*")):
            raise SystemExit(f"Old selected artifacts remain for {name}; refuse overwrite")
        if sha(src) != sources[src]:
            raise SystemExit(f"GID changed while planning: {src}")
        planned[name] = (src, artifact)
        node["sourceSha256"] = sources[src]
    if set(src for src, _ in planned.values()) != set(sources):
        raise SystemExit("Package plan omitted or invented inputs")

    plan_path.write_text(json.dumps(plan, indent=2, ensure_ascii=False) + "\n")
    for node in plan["modules"]:
        name = node["module"]
        src, artifact = planned[name]
        if src.with_suffix("").exists() or sha(src) != node["sourceSha256"] or artifact.exists():
            raise SystemExit(f"Input/target changed since plan: {name}")
        artifact.parent.mkdir(parents=True, exist_ok=True)
        command = [str(cli), "compile", str(src.relative_to(here)), str(artifact.relative_to(here)), "--trusted"]
        log = evidence / (name + "-direct.log")
        started = time.monotonic()
        with log.open("x") as stream:
            subprocess.run(command, env=env, stdout=stream, stderr=subprocess.STDOUT, check=True)
        if not artifact.is_file() or "no source parser" not in log.read_text():
            raise SystemExit(f"Direct compiler evidence missing for {name}")
        print(f"{name}: {time.monotonic()-started:.3f}s; {artifact.stat().st_size} bytes, sha256={sha(artifact)}", flush=True)


if __name__ == "__main__":
    main()
