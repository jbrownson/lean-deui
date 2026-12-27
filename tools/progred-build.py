#!/usr/bin/env python3
"""Fresh, bounded mixed Lean/GID module build. No Lake/link or cache claims."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ir", ".ilean")
MODULE = re.compile(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*\Z")


def require(condition, reason):
    if not condition:
        raise RuntimeError(reason)


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def exact_file(path):
    require(path.is_file() and path.resolve() == path,
            f"Expected canonical ordinary file, not an alias: {path}")
    return path


def module_path(root, name, suffix):
    require(isinstance(name, str) and MODULE.fullmatch(name), f"Bad module identity: {name}")
    return root.joinpath(*name.split(".")[:-1], name.split(".")[-1] + suffix)


def bundle(root, name):
    base = module_path(root, name, ".olean")
    exact_file(base)
    return [exact_file(module_path(root, name, suffix))
            for suffix in SUFFIXES if module_path(root, name, suffix).exists()]


def copy_exact(src, dst, digest):
    dst.parent.mkdir(parents=True, exist_ok=True)
    require(not dst.exists(), f"Competing output: {dst}")
    shutil.copyfile(src, dst)
    require(sha(dst) == digest and sha(src) == digest, f"Input changed while copying: {src}")


def run_build(args):
    root = args.root.resolve(strict=True)
    external = args.externals.resolve(strict=True)
    lean = args.lean.resolve(strict=True)
    cli = args.cli.resolve(strict=True)
    output = args.output.absolute()
    output = output.parent.resolve(strict=True) / output.name
    require(root.is_dir() and external.is_dir(), "Expected source and external artifact directories")
    require(not output.exists() and not output.is_symlink(), f"Output already exists: {output}")
    # Refuse publishing build intermediates anywhere inside authoritative source.
    require(not output.is_relative_to(root) and not output.is_relative_to(external),
            "Output must be outside source and external artifact roots")
    env = dict(os.environ)
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SYSROOT", None)
    env.pop("LEAN_SRC_PATH", None)
    env["PATH"] = str(lean.parent) + os.pathsep + env.get("PATH", "")
    compiler = subprocess.check_output([str(lean), "--version"], env=env, text=True).strip()
    sysroot = Path(subprocess.check_output([str(lean), "--print-prefix"], env=env,
                                         text=True).strip()).resolve(strict=True)
    builtin = (sysroot / "lib/lean").resolve(strict=True)
    tool_hashes = {"lean": sha(lean), "progred_lean": sha(cli)}
    # Freeze caller-provided artifact bytes before planning their headers.
    # The compiler sysroot is a trusted immutable toolchain, with its
    # actually reached artifact bundles also recorded below.
    external_before = {f: sha(exact_file(f)) for f in external.rglob("*")
                       if f.is_file() and f.name.endswith(SUFFIXES)}
    inputs = {}
    for rel in args.inputs:
        path = root / rel
        exact_file(path)
        require(path.is_relative_to(root) and path not in inputs, f"Duplicate/outside input: {rel}")
        require(path.name.endswith((".lean", ".lean.gid")), f"Unknown input kind: {path}")
        inputs[path] = sha(path)

    # Exclusive lock for competing invocations of this driver. Build in a
    # sibling temporary directory, on the same filesystem as the publication.
    lock = output.parent / ("." + output.name + ".lock")
    lock.mkdir()
    stage = None
    try:
        require(not output.exists(), f"Output already exists: {output}")
        stage = Path(tempfile.mkdtemp(prefix="." + output.name + ".stage-", dir=output.parent))
        plan_start = time.monotonic()
        raw = subprocess.check_output([str(cli), "mixed-plan", str(root), str(external),
                                       "--trusted", *map(str, inputs)], cwd=stage, env=env)
        plan = json.loads(raw)
        require(plan.get("schema") == "ProgredMixedPlan/1"
                and plan["compiler"] in compiler and bool(plan["githash"]) and plan["githash"] in compiler
                and Path(plan["builtin"]) == builtin, "Planner and stock compiler identity differ")
        planned = set()
        names = set()
        for node in plan["modules"]:
            name = node["module"]
            path = Path(node["source"])
            kind = node["kind"]
            require(kind in ("gid", "text") and name not in names and path not in planned,
                    "Invalid or duplicate planned module")
            text = module_path(root, name, ".lean")
            gid = module_path(root, name, ".lean.gid")
            require(path == (gid if kind == "gid" else text) and path in inputs
                    and not (text.exists() and gid.exists()), f"Wrong authority: {name}")
            names.add(name)
            planned.add(path)
        require(planned == set(inputs), "Plan omitted or invented selected inputs")
        externals = {}
        for item in plan["externals"]:
            name = item["module"]
            require(name not in externals and name not in names, f"Duplicate external: {name}")
            base = builtin if item["sysroot"] else external
            require(Path(item["artifact"]) == module_path(base, name, ".olean"),
                    f"Unexpected resolved external: {name}")
            externals[name] = (base, item)
        built = set()
        for node in plan["modules"]:
            for imp in node["imports"]:
                require(imp["module"] in built or imp["module"] in externals,
                        f"Unresolved or out-of-order dependency: {node['module']} -> {imp['module']}")
            built.add(node["module"])
        for name, (_, item) in externals.items():
            for imp in item["imports"]:
                require(imp["module"] in externals, f"External depends on selected/missing module: {name}")
        # Manifest every selected input, every actually reachable external
        # module file, and the two compiler executables. External roots are
        # trusted coherent snapshots, not evidence that arbitrary bytes were
        # previously compiled together.
        frozen = dict(inputs)
        for name, (base, item) in externals.items():
            item["files"] = {}
            for f in bundle(base, name):
                digest = sha(f)
                if not item["sysroot"]:
                    require(external_before.get(f) == digest, f"External artifact changed since planning began: {f}")
                item["files"][f.name] = digest
                frozen[f] = digest
        lib = stage / ".lake/build/lib/lean"
        source = stage / "source"
        logs = stage / "logs"
        logs.mkdir()
        lib.mkdir(parents=True)
        for path, digest in inputs.items():
            copy_exact(path, source / path.relative_to(root), digest)
        for name, (base, item) in externals.items():
            if not item["sysroot"]:
                for f in bundle(base, name):
                    copy_exact(f, lib / f.relative_to(base), frozen[f])
        print(f"Plan + input snapshot: {time.monotonic()-plan_start:.3f}s; "
              f"{len(plan['modules'])} selected, {len(externals)} external modules", flush=True)
        build_env = dict(env, LEAN_PATH=str(lib), LEAN_SYSROOT=str(sysroot))
        results = []
        for node in plan["modules"]:
            name = node["module"]
            src = source / Path(node["source"]).relative_to(root)
            artifact = module_path(lib, name, ".olean")
            require(not any(module_path(lib, name, s).exists() for s in SUFFIXES),
                    f"Existing selected artifacts: {name}")
            artifact.parent.mkdir(parents=True, exist_ok=True)
            if node["kind"] == "gid":
                command = [str(cli), "compile", str(src), str(artifact), "--trusted"]
                route = "direct-gid"
            else:
                command = [str(lean), "-R", str(source), "-D", "Elab.async=false",
                           "-D", "internal.cmdlineSnapshots=false", "-o", str(artifact), str(src)]
                route = "stock-text"
            started = time.monotonic()
            log = logs / (name + ".log")
            with log.open("x") as stream:
                completed = subprocess.run(command, cwd=stage, env=build_env,
                                           stdout=stream, stderr=subprocess.STDOUT)
            if completed.returncode:
                raise RuntimeError(f"Compilation failed for {name}:\n" + "\n".join(log.read_text().splitlines()[-100:]))
            if route == "direct-gid":
                require("no source parser" in log.read_text(), f"Missing direct compiler evidence: {name}")
            products = {f.name: sha(f) for f in bundle(lib, name)}
            node["sourceSha256"] = inputs[Path(node["source"])]
            elapsed = time.monotonic() - started
            results.append(dict(module=name, route=route, seconds=elapsed, artifacts=products))
            print(f"{name}: {route} {elapsed:.3f}s", flush=True)
        # A source/compiler/external mutation during the build invalidates
        # the result rather than silently blessing a stale dependency.
        for f, digest in frozen.items():
            require(sha(f) == digest, f"Input changed during build: {f}")
        for path, digest in inputs.items():
            require(sha(source / path.relative_to(root)) == digest,
                    f"Build changed selected source: {path}")
            sibling = path.with_suffix("") if path.name.endswith(".gid") else Path(str(path) + ".gid")
            require(not sibling.exists(), f"New competing source authority: {sibling}")
        for name, (base, item) in externals.items():
            require({f.name: sha(f) for f in bundle(base, name)} == item["files"],
                    f"External artifact bundle changed: {name}")
            if not item["sysroot"]:
                require({f.name: sha(f) for f in bundle(lib, name)} == item["files"],
                        f"Build changed frozen external inputs: {name}")
            require(not module_path(root, name, ".lean").exists()
                    and not module_path(root, name, ".lean.gid").exists(),
                    f"New omitted local source: {name}")
        for result in results:
            require({f.name: sha(f) for f in bundle(lib, result["module"])} == result["artifacts"],
                    f"Build changed preceding selected artifact: {result['module']}")
        require(sha(lean) == tool_hashes["lean"] and sha(cli) == tool_hashes["progred_lean"],
                "Compiler binary changed")
        manifest = dict(schema="ProgredMixedBuild/1", mode="fresh-always-rebuild",
                        compiler=compiler, compilerSha256=tool_hashes, plan=plan, results=results)
        (stage / "build.json").write_text(json.dumps(manifest, indent=2) + "\n")
        require(not output.exists(), f"Output appeared during build: {output}")
        stage.rename(output)
        stage = None
        print(f"Published complete fresh mixed project: {output}", flush=True)
    finally:
        if stage is not None:
            shutil.rmtree(stage)
        lock.rmdir()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root", type=Path, required=True)
    p.add_argument("--externals", type=Path, required=True, help="Trusted coherent .olean artifact directory")
    p.add_argument("--lean", type=Path, required=True)
    p.add_argument("--cli", type=Path, required=True)
    p.add_argument("--output", type=Path, required=True, help="Fresh directory outside source/external roots")
    p.add_argument("--trusted", action="store_true", required=True,
                   help="Permit ordinary Lean elaboration, including macros/initializers")
    p.add_argument("inputs", nargs="+", help="Explicit root-relative .lean or .lean.gid files")
    args = p.parse_args()
    try:
        run_build(args)
    except (RuntimeError, OSError, subprocess.CalledProcessError, ValueError) as error:
        p.exit(1, f"mixed-build: {error}\n")


if __name__ == "__main__":
    main()
