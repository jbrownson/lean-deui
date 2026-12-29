#!/usr/bin/env python3
"""Whitelist numeric summary only; never copy raw runtime or compiler logs."""
import argparse
import json
import pathlib
import re
import statistics
import sys

PRIMARY = ("cube-local-ab", "cube-local-ba")
CUBE = {*PRIMARY, "cube-local-undo", "cube-future-insert", "cube-future-delete"}
ASYMMETRIC = {
    "asymmetric-authored-gid-local-point",
    "asymmetric-authored-undo",
    "asymmetric-prefix-insert",
    "asymmetric-prefix-delete",
    "asymmetric-prefix-reorder",
    "asymmetric-temporal-seek",
    "after-cancel",
}
STAGES = {
    "encoding-and-negative",
    "authored-cube",
    "cube-resolution res=160",
    "cube-resolution res=256",
    "authored-asymmetric",
    "supersession",
}
REV = re.compile(
    r"REV ([a-z-]+) res=(\d+) k=(\d+) total=(\d+) delta=(\d+) "
    r"plan=(true|false) reused=(\d+) dirty=(\d+) fallback=(\d+) "
    r"changed_pixels=(\d+) bytes_logic=(\d+) candidate_us=(\d+) scratch_us=(\d+)"
)
BASE = re.compile(r"REV baseline-cube res=(160|256) scratch_us=(\d+)")
PROD = re.compile(r"PROD (cube-local-ab|cube-local-ba) res=(160|256) product_us=(\d+)")
RSS = re.compile(r"^\s*(\d+)\s+maximum resident set size\s*$", re.MULTILINE)

def read_metrics(log, perf_log):
    rows, baselines, products = {}, {}, {}
    bad, pass_count, stages = False, 0, []
    for line in log.read_text(errors="replace").splitlines():
        if line == "PASS compact exact selected-raster revision study":
            pass_count += 1
        elif line.startswith("GATE "):
            stage = line[5:]
            if stage in STAGES:
                stages.append(stage)
            else:
                bad = True
        elif line.startswith("REV "):
            b = BASE.fullmatch(line)
            m = REV.fullmatch(line)
            if b:
                res, us = map(int, b.groups())
                if res in baselines:
                    bad = True
                baselines[res] = us
            elif m:
                label, res, k, total, delta, plan, reused, dirty, fallback, changed, payload, candidate, scratch = m.groups()
                res, k, total, delta, reused, dirty, fallback, changed, payload, candidate, scratch = map(
                    int, (res, k, total, delta, reused, dirty, fallback, changed, payload, candidate, scratch)
                )
                if not ((label in CUBE and res in (160, 256)) or (label in ASYMMETRIC and res == 96)):
                    bad = True
                    continue
                key = (label, res)
                if key in rows or not (0 <= k <= total and reused + dirty == res * res
                    and fallback <= dirty and changed <= res * res and payload == 10 * res * res
                    and candidate > 0 and scratch > 0):
                    bad = True
                rows[key] = dict(
                    label=label, resolution=res, selected=k, total=total, changed_sweeps=delta,
                    plan=plan == "true", reused=reused, dirty=dirty, fallback=fallback,
                    changed_pixels=changed, logical_certificate_bytes=payload,
                    candidate_us=candidate, scratch_us=scratch,
                )
            else:
                bad = True
        elif line.startswith("PROD "):
            m = PROD.fullmatch(line)
            if not m:
                bad = True
                continue
            label, res, us = m.groups()
            key = label, int(res)
            if key in products or int(us) <= 0:
                bad = True
            products[key] = int(us)
    peak = RSS.findall(perf_log.read_text(errors="replace"))
    return rows, baselines, products, not bad, pass_count, stages, int(peak[-1]) if peak else None

def main():
    p = argparse.ArgumentParser()
    p.add_argument("stdout", type=pathlib.Path)
    p.add_argument("stderr", type=pathlib.Path)
    p.add_argument("out", type=pathlib.Path)
    p.add_argument("--runtime-exit", type=int, required=True)
    args = p.parse_args()
    rows, baselines, products, well_formed, pass_count, stages, peak = read_metrics(args.stdout, args.stderr)
    mandatory = {(label, r) for label in CUBE for r in (160,256)} | {(label,96) for label in ASYMMETRIC}
    expected_products = {(label,r) for label in PRIMARY for r in (160,256)}
    correctness = (
        args.runtime_exit == 0 and pass_count == 1 and well_formed and set(stages) == STAGES
        and set(rows) == mandatory and set(baselines) == {160,256}
        and set(products) == expected_products and all(x > 0 for x in baselines.values())
    )
    results = []
    for res in (160,256):
        keys = [(name,res) for name in PRIMARY]
        if not all(k in rows and k in products for k in keys):
            continue
        q = [rows[k] for k in keys]
        candidate = statistics.median(x["candidate_us"] for x in q)
        scratch = statistics.median(x["scratch_us"] for x in q)
        product = statistics.median(products[k] for k in keys)
        reuse_fraction = min(x["reused"] / (res*res) for x in q)
        visible = min(x["changed_pixels"] for x in q) > 0
        criteria = {
            "bounded_actual_change": all(x["plan"] and x["changed_sweeps"] == 4 for x in q),
            "visible_output_change": visible,
            "reuse_at_least_95pct": reuse_fraction >= .95,
            "no_fallback_rays": all(x["fallback"] == 0 for x in q),
            "candidate_at_least_2x_scratch": scratch >= 2*candidate,
            "candidate_at_least_1_3x_existing_product": product >= 1.3*candidate,
        }
        results.append(dict(
            resolution=res, candidate_median_us=candidate, scratch_median_us=scratch,
            existing_product_median_us=product, scratch_speedup=scratch/candidate,
            existing_product_speedup=product/candidate, minimum_reuse_fraction=reuse_fraction,
            criteria=criteria, passed=all(criteria.values()),
        ))
    adoption = correctness and peak is not None and peak > 0 and len(results)==2 and all(x["passed"] for x in results)
    summary = dict(
        schema=1, source_commit="ca0265a9cf6abdb3817b13a202ce2228d6e3418a",
        correctness_passed=correctness, performance_eligible=adoption,
        runtime_exit=args.runtime_exit, complete_gate_count=pass_count,
        well_formed_metrics=well_formed, last_gate=stages[-1] if stages else None,
        process_peak_rss_bytes=peak,
        logical_certificate_bytes_per_ray=10,
        note="Peak RSS is for entire process including runtime, independent reference and scratch; not certificate-only memory.",
        baseline_selected_record=baselines,
        results=results,
        cases=sorted(rows.values(), key=lambda q: (q["resolution"],q["label"])),
    )
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    print(json.dumps(summary, sort_keys=True))
    # Explicitly distinct statuses; correctness failure never produces
    # adoption eligibility. A correctness success + performance rejection
    # is useful evidence but must not be treated as adoption.
    return 0 if adoption else 3 if correctness else 2

if __name__ == "__main__":
    raise SystemExit(main())
