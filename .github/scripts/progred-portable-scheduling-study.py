#!/usr/bin/env python3
"""Paired isolated native/headless scheduling study. No product edits."""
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

BASE = "555f689389324d1be95ca8ef051707885a112763"
CANDIDATE = "a0f45881c5385eb1de7d019fb205dc68d67cd47d"
VARIANTS = {
    "main": (BASE, "21addb0b2d3461179bb8b7c26c9fb1faf05d05d0",
             "2ac6dd477465970e7fe033892466c4b78fe92af6", "e327e67f91ac8b60585c49d80291cf1f73782073"),
    "portable": (CANDIDATE, "61b2ab8f7abbc6d203e38687a87b71fdc534b843",
                 "02ab08ac939566eaa47de527837d2a3fae82818a", "1431afacbd23e2040ad8a4617763285836fe016c"),
}
COMMON_FILES = {
    "Spike/NativeCadLatency.lean": "2ac55a0dde1988af3a34453bf2d6774d71b19a8d",
    "Spike/ProgressiveInputCheck.lean": "4e5f7d561cfe7dd4734f5ba03b68c4a165873f27",
    "Spike/OrbitInteractionCheck.lean": "5df8d12cbeaa7b1321e600a6c397b90bff3337b2",
    "Spike/NativeWakeLatencyCheck.lean": "a8ae2d1f96236e43679dd29c2a71b37b19acc9ed",
    "Spike/ProgressiveScheduleCheck.lean": "9effdb7a9b3c85f9a3f0f003eb2260cbb2a02392",
    "examples/fidget-cube.gid": "62db9f898a721fedb5f09e2b2e0d8e6492373dbc",
    "examples/woven-orb.gid": "f5f81b6bbb7d028a8fa084826000191e365df2e0",
    "lean-toolchain": "12359f928f18e4a89ebd1444a0310b025931b17d",
}
COMMON_BLOCKS = {
    "private unsafe def checkLayers": "5abdfe90ec86fefeaa0f2147f6be3b8deac05b3c363075155e31d010b52f233d",
    "private unsafe def checkScrubbing": "d6eaf7af531df0e2f183dfd6a3261f6a25314450dae1cb10d0d4080db7e381cb",
    "private def checkScrubMotion": "3b413c9cf3ea5a9423de04f64f4382ba06008636100a7286890589af561343d7",
}
ANCHOR = '  if words.head? == some "library-test" then'
HARNESS = r'''  if words.head? == some "ordinary-scheduler-tests" then
    unless words == ["ordinary-scheduler-tests"] do throw (IO.userError "ordinary-scheduler-tests takes no arguments")
    let check (ok : Bool) (message : String) : IO Unit := unless ok do throw (IO.userError message)
    let play (w : Boxed.Window) (keys : String) : IO Boxed.Window := do
      let mut w := w.sent
      for event in script keys do
        let (next, problems) ← played give w [event]
        for problem in problems ++ wrong next do throw (IO.userError s!"{keys} — {problem}")
        w := next
      return w
    let text (w : Boxed.Window) :=
      String.intercalate "\n" (w.presented.pieces.flatMap fun p => plainOf p.fitted.placed)
    let initial ← start
    let blank ← play initial "%640,450 <c-n>"
    let tree ← play initial "%640,450 <c-6>"
    checkLayers rt check text tree
    checkScrubbing give check text play tree
    checkScrubMotion check text play blank
    IO.println "Ordinary scheduler existing immediate/deferred, controlled sample-order, scrub and exact scene/history assertions passed"
    return
'''
TARGETS = ["progred_play", "native_cad_latency", "progressive_input_check",
           "orbit_interaction_check", "native_wake_latency_check"]
REPEATS = 3
CONTROL_MARKER = "Ordinary scheduler existing immediate/deferred, controlled sample-order, scrub and exact scene/history assertions passed"

def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)

def git(cwd, *args):
    return subprocess.check_output(["git", "-C", str(cwd), *args], text=True).strip()

def sha_text(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()

def digest_file(path):
    h = hashlib.sha256()
    with path.open("rb") as src:
        for chunk in iter(lambda: src.read(1024 * 1024), b""):
            h.update(chunk)
    return {"sha256": h.hexdigest(), "bytes": path.stat().st_size}

def save_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")

def function_block(src, name):
    start = src.index(name)
    end = src.index("\nprivate ", start + 1)
    return src[start:end]

def verify_and_patch(roots, evidence):
    raw = {}
    checked = {}
    for variant, root in roots.items():
        commit, tree, original, temporary = VARIANTS[variant]
        require(git(root, "rev-parse", "HEAD") == commit, f"{variant}: wrong commit")
        require(git(root, "rev-parse", "HEAD^{tree}") == tree, f"{variant}: wrong tree")
        require(not git(root, "status", "--porcelain"), f"{variant}: dirty checkout")
        for path, expected in COMMON_FILES.items():
            require(git(root, "hash-object", "--no-filters", path) == expected,
                    f"{variant}: common fixture or assertion changed: {path}")
        require(git(root, "hash-object", "--no-filters", "Spike/Play.lean") == original,
                f"{variant}: original Play hash")
        raw[variant] = (root / "Spike/Play.lean").read_text(encoding="utf-8")
        checked[variant] = {"commit": commit, "tree": tree, "originalPlay": original,
                            "temporaryPlay": temporary}
    for name, expected in COMMON_BLOCKS.items():
        baseline = function_block(raw["main"], name)
        portable = function_block(raw["portable"], name)
        if name == "private unsafe def checkLayers":
            exact = ".computed .. | .portable .. | .portableFailure .. => LayerResult.failed"
            require(portable.count(exact) == 1, "Unexpected layer-answer compatibility edit")
            portable = portable.replace(exact, ".computed .. => LayerResult.failed", 1)
        elif name == "private unsafe def checkScrubbing":
            exact = "return ⟨← Std.Mutex.new untilMs, none, final, generation, ← Std.Mutex.new none, ← Std.Mutex.new false, 0⟩"
            require(portable.count(exact) == 1, "Unexpected Running constructor compatibility edit")
            portable = portable.replace(exact, "return ⟨untilMs, none, final, generation, ← Std.Mutex.new none, 0⟩", 1)
        require(baseline == portable and sha_text(baseline) == expected,
                f"Controlled sample/layer/scrub assertion body differs: {name}")
    for variant, root in roots.items():
        require(raw[variant].count(ANCHOR) == 1, f"{variant}: harness insertion anchor")
        path = root / "Spike/Play.lean"
        path.write_text(raw[variant].replace(ANCHOR, HARNESS + ANCHOR, 1), encoding="utf-8")
        require(git(root, "hash-object", "--no-filters", "Spike/Play.lean") ==
                VARIANTS[variant][3], f"{variant}: temporary Play hash")
        require(git(root, "diff", "--name-only") == "Spike/Play.lean", f"{variant}: non-test source changed")
        checked[variant]["temporaryDiff"] = git(root, "diff", "--numstat")
    save_json(evidence / "source-scope.json", {"variants": checked, "commonFiles": COMMON_FILES,
              "normalizedCommonAssertionBlocks": COMMON_BLOCKS, "harnessSHA256": sha_text(HARNESS),
              "note": "Only identical runner-local test entrypoint; all common assertions unchanged. "
                      "Candidate Running constructor and tagged non-layer failure branches are exact compatibility differences."})

def run_logged(root, cmd, log, timeout_s):
    start = time.monotonic()
    argv = ["timeout", "--signal=TERM", "--kill-after=20s", str(timeout_s)] + [str(x) for x in cmd]
    print(f"\n=== {log.name}: {shlex.join(argv)} ===", flush=True)
    with log.open("w", encoding="utf-8") as dest:
        dest.write(f"command={shlex.join(argv)}\n")
        dest.flush()
        with subprocess.Popen(argv, cwd=root, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True, encoding="utf-8",
                              errors="replace", bufsize=1) as proc:
            for line in proc.stdout:
                dest.write(line)
                print(line, end="", flush=True)
            status = proc.wait()
        elapsed = time.monotonic() - start
        dest.write(f"\nrunner elapsed_s={elapsed:.3f} status={status}\n")
    print(f"=== {log.name}: wall={elapsed:.3f}s status={status} ===", flush=True)
    require(status == 0, f"{log.name} failed status {status}; preserve direct log")
    return elapsed

def inventory(directory):
    files = sorted(p for p in directory.rglob("*") if p.is_file())
    require(files, f"Missing actual scene/raster evidence in {directory.name}")
    allowed = {".json", ".rgba", ".gid", ".gcode"}
    require(all(p.suffix in allowed for p in files), "Unexpected raw evidence file type")
    require(any(p.suffix == ".rgba" for p in files), "Missing raw raster")
    require(any(p.name.endswith(".scene.json") for p in files), "Missing exact scene")
    return {str(p.relative_to(directory)): digest_file(p) for p in files}

def compare_inventory(name, a, b, evidence):
    keys = sorted(set(a) | set(b))
    differences = [k for k in keys if a.get(k) != b.get(k)]
    save_json(evidence / f"digest-{name}.json",
              {"main": a, "portable": b, "equal": not differences,
               "different": differences, "files": len(keys)})
    require(not differences, f"{name}: exact final scene/raster/GID/G-code mismatch: {differences[:8]}")
    print(f"EXACT paired {name}: {len(keys)} scene/raster/source/review files", flush=True)

def load_lines(path):
    return path.read_text(encoding="utf-8").splitlines()

def nearest_rank(values, q):
    xs = sorted(values)
    return xs[max(0, math.ceil(q * len(xs)) - 1)] if xs else None

def stats(values):
    return {"n": len(values), "p50": nearest_rank(values, 0.5),
            "p95": nearest_rank(values, 0.95), "max": max(values) if values else None}

def add(series, variant, metric, value):
    series.setdefault(metric, {}).setdefault(variant, []).append(value)

def cad_metrics(lines, series, variant):
    ack_count, timing_count = 0, 0
    for line in lines:
        match = re.fullmatch(r"ACK (\S+) ms=(\d+)", line)
        if match:
            add(series, variant, f"cad/{match[1]}/ack_ms", int(match[2]))
            ack_count += 1
        match = re.match(r"TIMING (\S+) firstPreviewMs=(\d+) firstPartialMs=(\d+) "
                         r"settleMs=(\d+) maxTickMs=(\d+) polls=(\d+)", line)
        if match:
            label = match[1]
            for field, val in zip(("first_preview_ms", "first_partial_ms", "settle_ms",
                                   "max_tick_ms", "polls"), match.groups()[1:]):
                # The existing reporter uses 0 for an unobserved first preview/partial.
                # Keep the raw sentinel but never silently rank it as a faster observation.
                add(series, variant, f"cad/{label}/{field}", int(val))
            timing_count += 1
    require(ack_count == 8 and timing_count == 10,
            f"{variant}: native CAD timing rows missing: {ack_count}/{timing_count}")

def orbit_metrics(lines, series, variant):
    fixture = None
    passes = 0
    per_fixture = {}
    releases, presses = set(), set()
    for line in lines:
        m = re.match(r"COLD (\S+) (\d+)ms ", line)
        if m:
            fixture = Path(m[1]).stem
            add(series, variant, f"orbit/{fixture}/cold_ms", int(m[2]))
            per_fixture[fixture] = set()
        m = re.match(r"PRESS ack_us=(\d+)", line)
        if m and fixture:
            presses.add(fixture)
            add(series, variant, f"orbit/{fixture}/press_ack_us", int(m[1]))
        m = re.fullmatch(r"BENCH (\S+) n=(\d+) p50_us=(\d+) p95_us=(\d+) max_us=(\d+)", line)
        if m and fixture:
            label = m[1]
            per_fixture[fixture].add(label)
            # These are per-run summaries of native motion samples, not raw samples.
            for key, val in zip(("motion_n", "run_p50_us", "run_p95_us", "run_max_us"), m.groups()[1:]):
                add(series, variant, f"orbit/{fixture}/{label}/{key}", int(val))
        m = re.match(r"RELEASE first_partial_ms=(.+?), final_ms=(\d+), exact_pixels=(\d+)", line)
        if m and fixture:
            releases.add(fixture)
            add(series, variant, f"orbit/{fixture}/release_final_ms", int(m[2]))
            digits = re.search(r"\d+", m[1])
            add(series, variant, f"orbit/{fixture}/release_first_partial_ms", int(digits[0]) if digits else None)
            add(series, variant, f"orbit/{fixture}/release_pixels", int(m[3]))
        if line.startswith("PASS examples/"):
            passes += 1
    require(passes == 2 and set(per_fixture) == {"fidget-cube", "woven-orb"} and
            releases == set(per_fixture) and presses == set(per_fixture),
            f"{variant}: missing non-cube or cube orbit acceptance")
    for fixture, rows in per_fixture.items():
        require({"proxy_kernel", "pointer_ack", "editor_orbit"} <= rows,
                f"{variant}: missing {fixture} orbit timing rows")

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
            digit = re.search(r"\d+", source[4])
            add(series, variant, f"{prefix}/final_notice_to_accept_us", int(digit[0]) if digit else None)
            add(series, variant, f"{prefix}/polls", int(source[5]))
            add(series, variant, f"{prefix}/wakes", int(source[6]))
        m = re.match(r"MOTION wake=(true|false) step=(\d+) wall_us=(\d+) initial_us=(\d+) "
                     r"final_reply_us=(.*?) polls=(\d+) wakes=(\d+) timeouts=(\d+)$", line)
        if m:
            mode = "wake" if m[1] == "true" else "poll"
            seen[m[1]] += 1
            add(series, variant, f"{mode}/motion_wall_us", int(m[3]))
            add(series, variant, f"{mode}/initial_host_us", int(m[4]))
            digit = re.search(r"\d+", m[5])
            add(series, variant, f"{mode}/final_notice_to_accept_us", int(digit[0]) if digit else None)
            for name, value in zip(("polls", "wakes", "timeouts"), m.groups()[5:]):
                add(series, variant, f"{mode}/{name}", int(value))
    require(seen == {"true": 12, "false": 12} and source_seen == {"true": 5, "false": 5} and
            "PASS exact paired native rendering and source wake" in lines,
            f"{variant}: paired wake motion/generation/raster proof missing: {seen}")

def summarize(series):
    out = {}
    for name, variants in sorted(series.items()):
        require(set(variants) == {"main", "portable"}, f"unpaired timing metric {name}")
        result = {"unit": "us" if name.endswith("_us") else
                  "ms" if name.endswith("_ms") else "count",
                  "main": {}, "portable": {}}
        for variant, values in variants.items():
            filtered = [v for v in values if v is not None and
                        not (name.startswith("cad/") and ("first_preview_ms" in name or "first_partial_ms" in name) and v == 0)]
            result[variant] = {"raw": values, "missing_or_zero_sentinel": len(values) - len(filtered),
                               **stats(filtered)}
        for q in ("p50", "p95"):
            before, after = result["main"][q], result["portable"][q]
            result[f"{q}_delta"] = after - before if before is not None and after is not None else None
            result[f"{q}_ratio"] = round(after / before, 4) if before and after is not None else None
        out[name] = result
    return out

def cleanup(roots, evidence, raw_removed):
    errors = []
    for variant, root in roots.items():
        try:
            original, patched = VARIANTS[variant][2:]
            current = git(root, "hash-object", "--no-filters", "Spike/Play.lean")
            require(current in (original, patched), "Unexpected test contents; not overwriting")
            if current == patched:
                git(root, "restore", "--source=HEAD", "--", "Spike/Play.lean")
            require(git(root, "hash-object", "--no-filters", "Spike/Play.lean") ==
                    original, "Restored test hash mismatch")
            require(not git(root, "diff", "--name-only"), "Tracked source differs after cleanup")
            print(f"CLEANUP {variant}: exact source restored", flush=True)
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
    raw_root = Path(tempfile.mkdtemp(prefix="progred-paired-raw-", dir=os.environ["RUNNER_TEMP"]))
    records, series = {}, {}
    try:
        verify_and_patch(roots, evidence)
        for variant, root in roots.items():
            records[f"build_{variant}_seconds"] = run_logged(root, ["lake", "build", *TARGETS],
                                                             evidence / f"build-{variant}.log", 1000)
            for target in TARGETS:
                require((root / ".lake/build/bin" / target).is_file(), f"{variant}: missing {target}")
        for variant, root in roots.items():
            binary = root / ".lake/build/bin"
            run_logged(root, [binary / "progred_play", "ordinary-scheduler-tests"],
                       evidence / f"controlled-{variant}.log", 180)
            require(CONTROL_MARKER in load_lines(evidence / f"controlled-{variant}.log"),
                    f"{variant}: controlled existing tests did not finish")
            run_logged(root, [binary / "progressive_input_check", "examples/fidget-cube.gid"],
                       evidence / f"progressive-{variant}.log", 240)
            hits = [line for line in load_lines(evidence / f"progressive-{variant}.log")
                    if line.startswith("Native actual input:") and
                    "exact raster, GID, G-code and generation passed." in line]
            require(len(hits) == 1, f"{variant}: strict progressive input proof missing")
            records[f"progressive_{variant}_single_correctness_run"] = hits[0]

        for suite in ("cad", "orbit", "wake"):
            for round_ in range(REPEATS + 1):
                # Round zero is explicit excluded warmup. Alternate AB/BA
                # thereafter, with identical fixtures, commands and process-cold caches.
                label = "warmup" if round_ == 0 else f"r{round_}"
                order = ("main", "portable") if round_ % 2 == 0 else ("portable", "main")
                inventories = {}
                for variant in order:
                    root = roots[variant]
                    binary = root / ".lake/build/bin"
                    raw = raw_root / suite / label / variant
                    raw.mkdir(parents=True)
                    log = evidence / f"{suite}-{label}-{variant}.log"
                    if suite == "cad":
                        command = [binary / "native_cad_latency", "examples/fidget-cube.gid", raw]
                    elif suite == "orbit":
                        command = [binary / "orbit_interaction_check", raw]
                    else:
                        command = [binary / "native_wake_latency_check", "paired"]
                    elapsed = run_logged(root, command, log, 480)
                    records[f"{suite}_{label}_{variant}_seconds"] = elapsed
                    lines = load_lines(log)
                    if suite in ("cad", "orbit"):
                        inventories[variant] = inventory(raw)
                    # Exercise the exact output/marker checks on warmup too,
                    # but exclude it from the measured timing aggregate.
                    dest = {} if round_ == 0 else series
                    if suite == "cad":
                        cad_metrics(lines, dest, variant)
                    elif suite == "orbit":
                        orbit_metrics(lines, dest, variant)
                    else:
                        wake_metrics(lines, dest, variant)
                if suite in ("cad", "orbit"):
                    compare_inventory(f"{suite}-{label}", inventories["main"],
                                      inventories["portable"], evidence)
                shutil.rmtree(raw_root / suite / label)
        result = {"headless_native": True, "not_physical_window_or_browser": True,
                  "paired_repeats_excluding_warmup": REPEATS, "records": records,
                  "metrics": summarize(series),
                  "metric_notes": ["p50/p95 use nearest rank on recorded samples; CAD p95 of 3 repeats is max",
                    "orbit run_p50/run_p95 are summaries of existing per-run motion samples; aggregate reports these across 3 runs, not pooled raw motion",
                    "wake metrics pool 36 raw motion samples per mode per variant; missing notices counted separately",
                    "CAD first-preview/partial 0 is the existing unobserved sentinel, not ranked as latency",
                    "one progressive input run per variant is strict existing correctness, not a percentile",
                    "existing assertions/thresholds unmodified; timing ratios are evidence for release judgment, not an automatic new performance threshold"]}
        save_json(evidence / "paired-metrics.json", result)
        for name, data in result["metrics"].items():
            print(f"PAIRED {name}: main={data['main']['p50']}/{data['main']['p95']} "
                  f"portable={data['portable']['p50']}/{data['portable']['p95']} "
                  f"p50_ratio={data['p50_ratio']} p95_ratio={data['p95_ratio']}", flush=True)
        print("PASS exact paired unmarked scheduler correctness; timing evidence recorded, not a release",
              flush=True)
    finally:
        try:
            shutil.rmtree(raw_root, ignore_errors=False)
        finally:
            cleanup(roots, evidence, not raw_root.exists())

if __name__ == "__main__":
    main()
