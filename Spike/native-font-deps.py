#!/usr/bin/env python3
"""Measure a native build and regression-test exact font input invalidation.

Run in a disposable checkout. Does not delete an existing build. The
temporary same-path font substitutions are restored even after failure.
The repository's two actual, valid bundled fonts are the only test data.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
TARGETS = ["Deui", "Progred", "progred_web", "progred_play",
           "text_widths", "runtime_imports_check"]
BUILD = ["lake", "--no-cache", "build", *TARGETS]
FONT = [ROOT / "assets/NotoSans-Regular.ttf",
        ROOT / "assets/NotoSansMono-Regular.ttf"]
ART = ROOT / ".lake/build"
ESC = re.compile(r"\x1b\[[0-9;]*[A-Za-z]")
BUILT = re.compile(r"\bBuilt\s+(\S+)")
WIDTH = re.compile(r'^"(iiii|mmmm|AV)": sans (\d+), mono (\d+)$', re.M)


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def stamp(path):
    st = path.stat()
    return [sha(path.read_bytes()), st.st_size, st.st_mtime_ns]


def proof_artifacts():
    # Both logical and generated native module artifacts must stay warm.
    found = {}
    lib = ART / "lib/lean"
    ir = ART / "ir"
    for root, patterns in [(lib, ["*.olean", "*.olean.private", "*.olean.server", "*.ilean"]),
                           (ir, ["*.c", "*.o", "*.bc"])]:
        for pattern in patterns:
            for path in root.rglob(pattern):
                if path.is_file():
                    found[str(path.relative_to(ART))] = stamp(path)
    return found


def native_objects():
    return {p.name: stamp(p) for p in (ART / "native").glob("*.o")}


def lean_modules(built):
    return [name for name in built
            if re.fullmatch(r"(Deui|Progred|Spike|Embedded)(\.[\w.]+)*",
                            name.rsplit("/", 1)[-1])]


class Recorder:
    def __init__(self, out):
        self.out = out
        self.rows = []
        out.mkdir(parents=True, exist_ok=True)

    def save(self):
        (self.out / "native-results.json").write_text(
            json.dumps(self.rows, indent=2) + "\n")

    def run(self, name, args, env=None):
        print(f"\n== {name}: {' '.join(map(str, args))}", flush=True)
        start = time.monotonic()
        lines = []
        with (self.out / f"{name}.log").open("w") as log:
            with subprocess.Popen(args, cwd=ROOT, env=env, text=True,
                                  stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT,
                                  errors="replace") as p:
                for line in p.stdout:
                    print(line, end="", flush=True)
                    log.write(line)
                    lines.append(line)
                status = p.wait()
        text = "".join(lines)
        built = BUILT.findall(ESC.sub("", text))
        row = {"stage": name, "seconds": round(time.monotonic()-start, 3),
               "status": status, "built": built,
               "lean_modules": lean_modules(built)}
        self.rows.append(row)
        self.save()
        require(status == 0, f"{name} failed ({status})")
        return text, row


def width_probe(rec, name):
    text, _ = rec.run(name, [str(ART / "bin/text_widths"), "iiii", "mmmm", "AV"])
    widths = {label: (int(sans), int(mono)) for label, sans, mono in WIDTH.findall(text)}
    require(set(widths) == {"iiii", "mmmm", "AV"}, "Missing text width evidence")
    return widths


def runtime_check(rec, name):
    env = os.environ.copy()
    env.pop("PROGRED_FULL_LEAN", None)
    rec.run(name + "-narrow", [str(ART / "bin/runtime_imports_check")], env)
    rec.run(name + "-full", [str(ART / "bin/runtime_imports_check")],
            dict(env, PROGRED_FULL_LEAN="1"))


def check_embedding(original, swapped=None):
    # .incbin bytes are contiguous in the object and in this linked width
    # probe. This proves a real payload change, not only a job log entry.
    expected = original if swapped is None else [original[1-swapped]] * 2
    for path in [ART / "native/text.o", ART / "bin/text_widths"]:
        data = path.read_bytes()
        for font in set(expected):
            require(data.count(font) >= expected.count(font),
                    f"{path.name} does not contain expected font bytes")
        if swapped is not None:
            require(original[swapped] not in data,
                    f"{path.name} retained a stale embedded font")


def warmed_guard(rec, name, proof_before, objects_before, changed_text):
    _, row = rec.run(name, BUILD)
    require(not row["lean_modules"], "Font edit rebuilt Lean modules/proofs")
    require(not any(":c.o" in job for job in row["built"]),
            "Font edit recompiled generated Lean C")
    require(proof_artifacts() == proof_before,
            "Font edit changed Lean proof/module artifact bytes or mtimes")
    after = native_objects()
    require(after.keys() == objects_before.keys(), "Unexpected native object set")
    text_changed = after["text.o"][0] != objects_before["text.o"][0]
    require(text_changed == changed_text, "Unexpected native text.o payload change")
    require(all(v == after[k] for k, v in objects_before.items() if k != "text.o"),
            "Font edit rebuilt an unrelated native object")
    require(any(job.endswith("text.o") for job in row["built"]) == changed_text,
            "Expected native text.o rebuild was not reported")
    return after


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--require-cold", action="store_true",
                        help="Fail if this checkout already has Lean build artifacts")
    args = parser.parse_args()
    rec = Recorder(args.out.resolve())
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    initial = proof_artifacts()
    if args.require_cold:
        require(not initial, "Cold measurement requires a fresh checkout")
    original = [p.read_bytes() for p in FONT]
    require(original[0] != original[1], "The two valid bundled fonts must differ")
    original_state = [sha(x) for x in original]
    rec.run("toolchain-lean", ["lean", "--version"])
    rec.run("toolchain-lake", ["lake", "--version"])
    _, cold = rec.run("cold" if not initial else "baseline-warm", BUILD)
    if args.require_cold:
        for module in ["Deui.Axioms", "Progred.Axioms"]:
            require(any(x.rsplit("/", 1)[-1] == module
                        for x in cold["lean_modules"]), f"Cold proof guard missing: {module}")
    proof_before = proof_artifacts()
    objects_before = native_objects()
    require(proof_before and "text.o" in objects_before, "Missing warmed build artifacts")
    _, no_op = rec.run("no-op", BUILD)
    require(not no_op["built"], "No-op build was not a true cache hit")
    require(proof_artifacts() == proof_before and native_objects() == objects_before,
            "No-op changed build artifacts")
    check_embedding(original)
    baseline = width_probe(rec, "widths-original")
    require(any(a != b for a, b in baseline.values()),
            "Width probes do not distinguish the two actual fonts")
    runtime_check(rec, "runtime-original")
    try:
        for i, label in enumerate(["sans", "mono"]):
            FONT[i].write_bytes(original[1-i])  # same path, valid alternate font
            require(sha(FONT[i].read_bytes()) != original_state[i], "Swap did not change bytes")
            objects_before = warmed_guard(rec, label + "-swap", proof_before,
                                          objects_before, True)
            check_embedding(original, swapped=i)
            widths = width_probe(rec, label + "-swapped-widths")
            require(all(a == b for a, b in widths.values()),
                    "Linked executable still uses a stale font")
            FONT[i].write_bytes(original[i])
            objects_before = warmed_guard(rec, label + "-restore", proof_before,
                                          objects_before, True)
            check_embedding(original)
            require(width_probe(rec, label + "-restored-widths") == baseline,
                    "Original font behavior was not restored")
    finally:
        # Keep the source checkout intact even if the regression fails.
        was_swapped = False
        for path, data in zip(FONT, original):
            if path.read_bytes() != data:
                path.write_bytes(data)
                was_swapped = True
        if was_swapped:
            # Best effort: leave the local native output coherent too.
            try:
                rec.run("emergency-restore", BUILD)
            except RuntimeError as error:
                print(f"Regenerate native output after failed restore: {error}", flush=True)
    require([sha(p.read_bytes()) for p in FONT] == original_state,
            "Font bytes not restored")
    runtime_check(rec, "runtime-restored")
    rec.run("editor-smoke", [str(ART / "bin/progred_play"), "smoke"])
    rec.run("embedded-source-check", ["lake", "env", "lean", "--run",
                                      "Spike/EmbeddedCheck.lean"])
    _, final = rec.run("final-no-op", BUILD)
    require(not final["built"] and proof_artifacts() == proof_before,
            "Final no-op did not preserve proof cache")
    print("Both exact same-path font swaps and restores passed without any Lean rebuild.")


if __name__ == "__main__":
    main()
