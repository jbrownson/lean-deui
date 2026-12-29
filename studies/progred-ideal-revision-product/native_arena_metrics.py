#!/usr/bin/env python3
"""Add only bounded numeric arena metrics to unchanged product gate result."""
import json,pathlib,re,sys
summary,actual_log,fallback_log=map(pathlib.Path,sys.argv[1:4])
prior_rc=int(sys.argv[4])
actual_re=re.compile(r"ARENA_ACTUAL ([a-z0-9-]+) res=(\d+) us=(\d+) setup_us=(\d+) raster_us=(\d+) first_us=(\d+) hits=(\d+) misses=(\d+) changed=(\d+) capacity=(\d+) reads=(\d+) writes=(\d+) written=(\d+) seeds=(\d+) seeded=(\d+) snapshots=(\d+) snap_bytes=(\d+)")
bridge_re=re.compile(r"ARENA_BRIDGE res=(\d+) stride=(\d+) reads=(\d+) writes=(\d+) loop_us=(\d+) snapshot_us=(\d+)")
expected_actual={"local-edit-160":(160,25497,103,30),"cold-start-160":(160,17259,8341,8333),
                 "future-delete-256":(256,65536,0,0)}
def strides(n):
    if n==160: return [8,4,2,1]
    if n==256: return [16,8,4,2,1]
    raise ValueError("unexpected resolution")
def width(n,s):
    return (n+s-1-(2%s))//s
def main():
    v=json.loads(summary.read_text())
    if (prior_rc not in (0,3) or v.get("schema")!=1 or
        v.get("source_base")!="dbdb83abd217cef74047ff34f2bb5b9ec0215dc9" or
        v.get("correctness_passed") is not True or
        v.get("performance_eligible") is not (prior_rc==0)):
        raise ValueError("invalid original performance gate")
    lines=actual_log.read_text(errors="strict").splitlines()
    for marker in ("PASS owned POD protocol bits, immutable seed, checked errors and close",
                   "PASS owned actual draft resume and cancellation",
                   "PASS actual native arena cases and separate bridge stage overhead"):
        if lines.count(marker)!=1: raise ValueError("missing exact arena gate")
    if fallback_log.read_text(errors="strict").splitlines().count(
            "PASS disabled native workspace retains exact pure raster")!=1:
        raise ValueError("missing disabled fallback")
    actual={}; bridge={}
    for line in lines:
        if line.startswith("ARENA_ACTUAL "):
            m=actual_re.fullmatch(line)
            if not m: raise ValueError("actual metric shape")
            name=m[1]
            n,us,setup,raster,first,hits,misses,changed,cap,reads,writes,written,seeds,seeded,snaps,snapbytes=map(int,m.groups()[1:])
            if (name in actual or expected_actual.get(name)!=(n,hits,misses,changed) or us<=0 or
                setup+raster>us+2 or first>us or
                (cap,reads,writes,written,seeds,seeded,snaps,snapbytes)!=
                (22*n*n,sum(width(n,s)**2 for s in strides(n)),n*n,22*n*n,0,0,len(strides(n)),22*n*n*len(strides(n)))):
                raise ValueError("actual arena work/payload mismatch")
            actual[name]=dict(name=name,res=n,us=us,setup_us=setup,raster_us=raster,first_partial_us=first,
                hits=hits,misses=misses,changed=changed,capacity_bytes=cap,reads=reads,writes=writes,
                written_bytes=written,seeds=seeds,seeded_bytes=seeded,snapshots=snaps,snapshot_bytes=snapbytes)
        elif line.startswith("ARENA_BRIDGE "):
            m=bridge_re.fullmatch(line)
            if not m: raise ValueError("bridge metric shape")
            n,s,reads,writes,loop,snapshot=map(int,m.groups())
            seq=strides(n)
            if s not in seq or (n,s) in bridge or loop<=0 or snapshot<=0:
                raise ValueError("bridge metric identity")
            pw=0 if s==seq[0] else width(n,seq[seq.index(s)-1])
            if (reads,writes)!=(width(n,s)**2,width(n,s)**2-pw**2):
                raise ValueError("bridge lattice work mismatch")
            bridge[n,s]=dict(res=n,stride=s,reads=reads,writes=writes,
                combined_seen_write_loop_us=loop,native_snapshot_and_lean_decode_us=snapshot)
    if set(actual)!=set(expected_actual) or set(bridge)!={(n,s) for n in (160,256) for s in strides(n)}:
        raise ValueError("missing exact arena work")
    totals=[]
    for n in (160,256):
        rows=[bridge[n,s] for s in strides(n)]
        reads=sum(r["reads"] for r in rows); writes=sum(r["writes"] for r in rows)
        loop=sum(r["combined_seen_write_loop_us"] for r in rows)
        snap=sum(r["native_snapshot_and_lean_decode_us"] for r in rows)
        totals.append(dict(res=n,reads=reads,writes=writes,combined_seen_write_loop_us=loop,
            native_snapshot_and_lean_decode_us=snap,combined_loop_us_per_new_pixel=loop/writes))
    # Preserve original result/check labels/thresholds exactly; this is only
    # additional correctness evidence and diagnostic timing, not a new adoption criterion.
    v["native_arena_checks_passed"]=True
    v["native_arena_verified_targeted_copy_run"]=52516653471
    v["native_arena_actual_cases"]=list(actual.values())
    v["native_arena_bridge_stages"]=list(bridge.values())
    v["native_arena_bridge_totals"]=totals
    v["native_arena_bridge_scope"]="synthetic same nested lattice; combined native seen/write IO and loop, native snapshot plus immutable Lean decode; no geometry; actual product speed only original same-host gate"
    v["native_arena_payload_scope"]="bounded logical native writes/snapshot copies, not DRAM traffic or whole Lean allocator"
    summary.write_text(json.dumps(v,sort_keys=True,indent=2)+"\n")
    print(json.dumps({"native_arena_checks_passed":True,"actual_cases":list(actual.values()),
                      "bridge_totals":totals},sort_keys=True))
try:
    main()
except (ValueError,TypeError,KeyError,UnicodeError,OSError):
    summary.write_text(json.dumps(dict(schema=1,correctness_passed=False,
        performance_eligible=False,stage="arena-aggregate"))+"\n")
    sys.exit(2)
