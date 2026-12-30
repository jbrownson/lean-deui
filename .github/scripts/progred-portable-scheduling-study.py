#!/usr/bin/env python3
"""Wake-only remainder of the paired native/headless scheduling study."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import tempfile
import time

VARIANTS = {
    "main": ("555f689389324d1be95ca8ef051707885a112763", "21addb0b2d3461179bb8b7c26c9fb1faf05d05d0"),
    "portable": ("a0f45881c5385eb1de7d019fb205dc68d67cd47d", "61b2ab8f7abbc6d203e38687a87b71fdc534b843"),
}
TEST = "Spike/NativeWakeLatencyCheck.lean"
ORIGINAL = "a8ae2d1f96236e43679dd29c2a71b37b19acc9ed"
PATCHED = "059673f08a9aa9c9b819cec501a9987ab621effe"
COMMON = {"examples/fidget-cube.gid": "62db9f898a721fedb5f09e2b2e0d8e6492373dbc",
          "lean-toolchain": "12359f928f18e4a89ebd1444a0310b025931b17d"}
ANCHOR = '    IO.println "PASS exact paired native rendering and source wake"'
POST_TEST = r'''
    -- Isolated paired study only: measured assertions above are unchanged.
    -- These exact actual outputs stay on the disposable runner for comparison.
    if let some folder := args[1]? then
      let path := System.FilePath.mk folder
      IO.FS.createDirAll path
      for (sample,i) in poll.toList.zipIdx do
        IO.FS.writeBinFile (path / s!"motion-{i}.rgba") sample.bytes
      IO.FS.writeBinFile (path / "final.rgba") finalP
      IO.FS.writeFile (path / "angles.txt")
        (String.intercalate "\n" (poll.toList.map fun sample => s!"{repr sample.angle}"))
      IO.println "WAKE exact local motion evidence written"'''
REPEATS = 3

def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)

def git(cwd, *args):
    return subprocess.check_output(["git", "-C", str(cwd), *args], text=True).strip()

def digest_file(path):
    h = hashlib.sha256()
    with path.open("rb") as src:
        for chunk in iter(lambda: src.read(1024 * 1024), b""):
            h.update(chunk)
    return {"sha256": h.hexdigest(), "bytes": path.stat().st_size}

def save_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")

def verify_and_patch(roots, evidence):
    checked = {}
    original_text = {}
    for variant, root in roots.items():
        commit, tree = VARIANTS[variant]
        require(git(root, "rev-parse", "HEAD") == commit and
                git(root, "rev-parse", "HEAD^{tree}") == tree, f"{variant}: commit/tree mismatch")
        require(not git(root, "status", "--porcelain"), f"{variant}: unexpected dirty checkout")
        require(git(root, "hash-object", "--no-filters", TEST) == ORIGINAL, f"{variant}: wake test hash")
        for path, expect in COMMON.items():
            require(git(root, "hash-object", "--no-filters", path) == expect,
                    f"{variant}: unchanged fixture/toolchain mismatch {path}")
        original_text[variant] = (root / TEST).read_text(encoding="utf-8")
        checked[variant] = {"commit": commit, "tree": tree, "originalTest": ORIGINAL,
                            "temporaryTest": PATCHED}
    require(original_text["main"] == original_text["portable"], "Existing measured wake checks differ")
    for variant, root in roots.items():
        source = original_text[variant]
        require(source.count(ANCHOR) == 1, f"{variant}: exact post-test anchor missing")
        (root / TEST).write_text(source.replace(ANCHOR, ANCHOR + POST_TEST, 1), encoding="utf-8")
        require(git(root, "hash-object", "--no-filters", TEST) == PATCHED and
                git(root, "diff", "--name-only") == TEST, f"{variant}: exact temporary test scope")
        checked[variant]["temporaryDiff"] = git(root, "diff", "--numstat")
    save_json(evidence / "source-scope.json", {"variants": checked, "common": COMMON,
              "note": "Exact existing paired mode and all measured lines unchanged; identical "
                      "post-assertion local output for cross-variant digest comparison only."})

def run_logged(root, cmd, log, timeout_s):
    argv = ["timeout", "--signal=TERM", "--kill-after=20s", str(timeout_s)] + [str(x) for x in cmd]
    start = time.monotonic()
    print(f"\n=== {log.name}: {shlex.join(argv)} ===", flush=True)
    with log.open("w", encoding="utf-8") as dest:
        dest.write(f"command={shlex.join(argv)}\n")
        with subprocess.Popen(argv, cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              text=True, encoding="utf-8", errors="replace", bufsize=1) as proc:
            for line in proc.stdout:
                dest.write(line)
                print(line, end="", flush=True)
            status = proc.wait()
        seconds = time.monotonic() - start
        dest.write(f"\nrunner elapsed_s={seconds:.3f} status={status}\n")
    print(f"=== {log.name}: wall={seconds:.3f}s status={status} ===", flush=True)
    require(status == 0, f"{log.name}: failed status {status}; preserve direct log")
    return seconds

def inventory(path):
    expected = {f"motion-{i}.rgba" for i in range(12)} | {"final.rgba", "angles.txt"}
    files = {p.name: p for p in path.iterdir() if p.is_file()}
    require(set(files) == expected, f"Unexpected/missing precise motion outputs: {set(files) ^ expected}")
    require(len((path / "angles.txt").read_text(encoding="utf-8").splitlines()) == 12,
            "Missing actual motion angle rows")
    require(all(p.stat().st_size > 0 for p in files.values()), "Empty actual wake output")
    return {name: digest_file(p) for name, p in sorted(files.items())}

def compare_pair(label, inventories, evidence):
    before, after = inventories["main"], inventories["portable"]
    different = [k for k in sorted(set(before) | set(after)) if before.get(k) != after.get(k)]
    save_json(evidence / f"digest-wake-{label}.json",
              {"main": before, "portable": after, "equal": not different, "different": different})
    require(not different, f"{label}: exact actual motion/final pixel or camera mismatch: {different}")
    print(f"EXACT paired wake-{label}: 12 motion rasters, final raster, camera angles", flush=True)

def add(series, variant, metric, value):
    series.setdefault(metric, {}).setdefault(variant, []).append(value)

def wake_metrics(lines, series, variant):
    seen = {"true": 0, "false": 0}
    source_seen = {"true": 0, "false": 0}
    for line in lines:
        source = re.match(r"SOURCE wake=(true|false) delay_ms=(\d+) wall_us=(\d+) "
                          r"final_reply_us=(.*?) polls=(\d+) wakes=(\d+)$", line)
        if source:
            source_seen[source[1]] += 1
            mode = "wake" if source[1] == "true" else "poll"
            prefix = f"source/{mode}/delay_{source[2]}ms"
            add(series, variant, f"{prefix}/wall_us", int(source[3]))
            digits = re.search(r"\d+", source[4])
            add(series, variant, f"{prefix}/final_notice_to_accept_us", int(digits[0]) if digits else None)
            add(series, variant, f"{prefix}/polls", int(source[5]))
            add(series, variant, f"{prefix}/wakes", int(source[6]))
        m = re.match(r"MOTION wake=(true|false) step=(\d+) wall_us=(\d+) initial_us=(\d+) "
                     r"final_reply_us=(.*?) polls=(\d+) wakes=(\d+) timeouts=(\d+)$", line)
        if m:
            mode = "wake" if m[1] == "true" else "poll"
            seen[m[1]] += 1
            add(series, variant, f"{mode}/motion_wall_us", int(m[3]))
            add(series, variant, f"{mode}/initial_host_us", int(m[4]))
            digits = re.search(r"\d+", m[5])
            add(series, variant, f"{mode}/final_notice_to_accept_us", int(digits[0]) if digits else None)
            for name, value in zip(("polls", "wakes", "timeouts"), m.groups()[5:]):
                add(series, variant, f"{mode}/{name}", int(value))
    require(seen == {"true": 12, "false": 12} and source_seen == {"true": 5, "false": 5} and
            "PASS exact paired native rendering and source wake" in lines and
            "WAKE exact local motion evidence written" in lines,
            f"{variant}: paired wake/generation/source/raster proof missing: {seen}/{source_seen}")

def stats(values):
    xs = sorted(values)
    def quantile(q):
        return xs[max(0, math.ceil(q * len(xs)) - 1)] if xs else None
    return {"n": len(xs), "p50": quantile(.5), "p95": quantile(.95), "max": xs[-1] if xs else None}

def summarize(series):
    out = {}
    for name, variants in sorted(series.items()):
        require(set(variants) == {"main", "portable"}, f"unpaired wake metric {name}")
        row = {}
        for variant, values in variants.items():
            filtered = [v for v in values if v is not None]
            row[variant] = {"raw": values, "missing_notice": len(values) - len(filtered), **stats(filtered)}
        for q in ("p50", "p95"):
            before, after = row["main"][q], row["portable"][q]
            row[f"{q}_delta"] = after - before if before is not None and after is not None else None
            row[f"{q}_ratio"] = round(after / before, 4) if before and after is not None else None
        out[name] = row
        print(f"PAIRED {name}: main={row['main']['p50']}/{row['main']['p95']} "
              f"portable={row['portable']['p50']}/{row['portable']['p95']} "
              f"p50_ratio={row['p50_ratio']} p95_ratio={row['p95_ratio']}", flush=True)
    return out

def cleanup(roots, evidence, raw_removed):
    errors = []
    for variant, root in roots.items():
        try:
            current = git(root, "hash-object", "--no-filters", TEST)
            require(current in (ORIGINAL, PATCHED), "Unexpected test contents; not overwriting")
            if current == PATCHED:
                git(root, "restore", "--source=HEAD", "--", TEST)
            require(git(root, "hash-object", "--no-filters", TEST) == ORIGINAL and
                    not git(root, "diff", "--name-only"), "Restored original tracked source differs")
            print(f"CLEANUP {variant}: original exact wake test restored", flush=True)
        except Exception as error:
            errors.append(f"{variant}: {error}")
    if not raw_removed:
        errors.append("Runner-owned raw evidence directory could not be removed")
    (evidence / "cleanup.txt").write_text(
        "Exact original tracked test sources restored; raw output directory removed.\n" if not errors
        else "\n".join(errors) + "\n", encoding="utf-8")
    require(not errors, f"Cleanup failed: {errors}")

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--baseline", type=Path, required=True)
    parser.add_argument("--candidate", type=Path, required=True)
    parser.add_argument("--evidence", type=Path, required=True)
    args = parser.parse_args()
    roots = {"main": args.baseline.resolve(), "portable": args.candidate.resolve()}
    evidence = args.evidence.resolve()
    evidence.mkdir(parents=True, exist_ok=True)
    raw_root = Path(tempfile.mkdtemp(prefix="progred-wake-raw-", dir=os.environ["RUNNER_TEMP"]))
    records, series = {}, {}
    try:
        verify_and_patch(roots, evidence)
        for variant, root in roots.items():
            records[f"cold_build_{variant}_seconds"] = run_logged(
                root, ["lake", "build", "native_wake_latency_check"],
                evidence / f"build-{variant}.log", 1000)
            require((root / ".lake/build/bin/native_wake_latency_check").is_file(), "Missing wake test")
        for round_ in range(REPEATS + 1):
            label = "warmup" if round_ == 0 else f"r{round_}"
            # One excluded full warmup per variant; AB/BA order for measured pairs.
            order = ("main", "portable") if round_ % 2 == 0 else ("portable", "main")
            inventories = {}
            for variant in order:
                root = roots[variant]
                raw = raw_root / label / variant
                raw.mkdir(parents=True)
                log = evidence / f"wake-{label}-{variant}.log"
                records[f"wake_{label}_{variant}_seconds"] = run_logged(
                    root, [root / ".lake/build/bin/native_wake_latency_check", "paired", raw], log, 480)
                wake_metrics(log.read_text(encoding="utf-8").splitlines(),
                             {} if round_ == 0 else series, variant)
                inventories[variant] = inventory(raw)
            compare_pair(label, inventories, evidence)
            shutil.rmtree(raw_root / label)
        save_json(evidence / "paired-wake-metrics.json", {
            "headless_native": True, "not_physical_desktop_or_browser": True,
            "paired_repeats_excluding_warmup": REPEATS, "wall_records": records,
            "metrics": summarize(series),
            "notes": ["Independent new same-host wake-only pairing; do not pool with prior CAD/orbit host",
                      "cold build one observation each, not general build performance",
                      "nearest-rank p50/p95 across 36 actual motion samples per variant/mode",
                      "controlled source delays have three observations per delay; missing notices separate",
                      "existing assertions and thresholds unchanged, optional bytes emitted after measured tests",
                      "cross-variant exact actual motion/final pixels and camera angles, no raw upload"]})
        print("PASS exact paired wake-only remainder, timing evidence recorded, not a release", flush=True)
    finally:
        try:
            shutil.rmtree(raw_root, ignore_errors=False)
        finally:
            cleanup(roots, evidence, not raw_root.exists())

if __name__ == "__main__":
    main()
