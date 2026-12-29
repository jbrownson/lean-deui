#!/usr/bin/env python3
"""Whitelist aggregate numeric records; no scene/graph/raw log escapes."""
import json, pathlib, re, statistics, sys
base, candidate, cert, rss, out = map(pathlib.Path,sys.argv[1:])
case_re = re.compile(r"METRIC ([a-z-]+) res=(\d+) us=(\d+) hits=(\d+) misses=(\d+) changed=(\d+) setup_us=(\d+) raster_us=(\d+) first_partial_us=(\d+)")
editor_re = re.compile(r"EDITOR (asymmetric-(?:edit|undo)) res=(\d+) us=(\d+) hits=(\d+) misses=(\d+)")
seekcert_re = re.compile(r"SEEKCERT res=(\d+) k=(\d+) transferred=(\d+) temporal_selected_hits=(\d+) ordinary_hits=(\d+) misses=(\d+)")
history_re = re.compile(r"HISTORY res=(\d+) validated_intervals=(\d+) events=(\d+) transferred=(\d+) temporal_selected_hits=(\d+)")
cert_re = re.compile(r"CERT payload=(\d+) intervals=(\d+) interval_metadata_logic=(\d+) res=(\d+) visited=(\d+) history_visited=(\d+) packed_visited=(\d+) revision_hits=(\d+)")
scrub = {"scrub-near","scrub-back-row","scrub-back-two-rows","scrub-forward","scrub-middle","scrub-middle-next","scrub-start","scrub-return"}
scrub_repeats = [{f"scrub-repeat-{series}-{label.removeprefix('scrub-')}" for label in scrub} for series in ("a","b")]
cube = scrub | scrub_repeats[0] | scrub_repeats[1] | {"cold","cube-local-ab","cube-local-ba","cube-local-undo","post-edit-seek","post-edit-return","same-key-material","same-key-seek","same-key-seek-back","cube-future-insert","cube-future-delete","cube-global-reorder","camera-change","resolution-change","size-change"}
asym = {"asymmetric-local","asymmetric-undo","asymmetric-insert","asymmetric-delete","asymmetric-reorder"}
def read_perf(path):
    rows,editor={},{}
    lines=path.read_text(errors="strict").splitlines()
    for line in lines:
        if line.startswith("METRIC "):
            m=case_re.fullmatch(line)
            if not m: raise ValueError("invalid metric")
            name,res,us,hits,misses,changed,setup,raster,first=m.groups()
            res,us,hits,misses,changed,setup,raster,first=map(int,(res,us,hits,misses,changed,setup,raster,first))
            # Both source requests resize to 96; duplicate named rows
            # distinguish by execution order rather than inventing resolution.
            key=(name,res)
            if key in rows and name=="resolution-change":
                key=(name+"-second",res)
            if key in rows or us<=0 or hits+misses!=res*res or changed>res*res or setup+raster>us+2 or first>us:
                raise ValueError("invalid metric account")
            rows[key]=dict(name=key[0],res=res,us=us,hits=hits,misses=misses,changed=changed,setup_us=setup,raster_us=raster,first_partial_us=first)
        elif line.startswith("EDITOR ") and line!="EDITOR supersession-resize PASS":
            m=editor_re.fullmatch(line)
            if not m: raise ValueError("invalid editor metric")
            name,res,us,hits,misses=m.groups()
            res,us,hits,misses=map(int,(res,us,hits,misses))
            if name in editor or res!=96 or us<=0 or hits+misses!=res*res:
                raise ValueError("invalid editor account")
            editor[name]=dict(name=name,res=res,us=us,hits=hits,misses=misses)
    expected={(x,r) for x in cube-{"resolution-change"} for r in (160,256)}|{("resolution-change",96),("resolution-change-second",96)}|{(x,96) for x in asym}
    if set(rows)!=expected or set(editor)!={"asymmetric-edit","asymmetric-undo"} or lines.count("PASS actual product revision performance and native editor")!=1 or lines.count("EDITOR supersession-resize PASS")!=1:
        raise ValueError("missing exact perf/editor case")
    return rows,editor
def main():
    b,be=read_perf(base)
    c,ce=read_perf(candidate)
    certs=[]
    histories=[]
    seeks=[]
    for line in cert.read_text(errors="strict").splitlines():
        if line.startswith("SEEKCERT "):
            q=seekcert_re.fullmatch(line)
            if not q: raise ValueError("invalid selected-seek certificate metric")
            res,k,transferred,temporal,ordinary,misses=map(int,q.groups())
            if res not in (160,256) or transferred!=0 or temporal+ordinary+misses!=res*res:
                raise ValueError("invalid selected-seek certificate account")
            seeks.append(dict(res=res,k=k,temporal_selected_hits=temporal,ordinary_hits=ordinary,misses=misses))
        elif line.startswith("HISTORY "):
            h=history_re.fullmatch(line)
            if not h: raise ValueError("invalid history metric")
            res,validated,events,transferred,temporal_hits=map(int,h.groups())
            if res not in (96,160,256) or not 0<=transferred<=validated<=65000 or events>262144 or temporal_hits>res*res:
                raise ValueError("invalid history account")
            histories.append(dict(res=res,validated=validated,events=events,transferred=transferred,temporal_selected_hits=temporal_hits))
        elif line.startswith("CERT "):
            m=cert_re.fullmatch(line)
            if not m: raise ValueError("invalid cert metric")
            payload,intervals,metadata,res,visited,history_visited,packed_visited,hits=map(int,m.groups())
            if (res not in (96,160,256) or payload!=(10*res*res if packed_visited else 0)
                or metadata!=10*intervals or not 0<=intervals<=65000 or not 0<=hits<=visited<=res*res
                or history_visited+packed_visited!=visited or history_visited>intervals):
                raise ValueError("bad logical certificate provider/backing account")
            certs.append(dict(res=res,payload=payload,intervals=intervals,interval_metadata_logic=metadata,visited=visited,history_visited=history_visited,packed_visited=packed_visited,revision_hits=hits))
    if len(seeks)!=16 or sum(x["res"]==160 for x in seeks)!=8 or sum(x["res"]==256 for x in seeks)!=8 or not any(x["res"]==256 and x["temporal_selected_hits"]>=.9*(256*256-4096) for x in seeks):
        raise ValueError("missing bounded same-key temporal reuse evidence")
    if len(histories)<7 or not all(any(x["res"]==r and x["transferred"]>0 for x in histories) for r in (96,160,256)):
        raise ValueError("missing exact whole-history verification")
    if not (any(x["res"]==160 and x["visited"]==160*160 and x["payload"]==0 and x["history_visited"]==x["visited"] for x in certs)
            and any(x["res"]==256 and x["history_visited"]>0 and x["packed_visited"]>0 for x in certs)
            and any(x["res"]==96 and x["history_visited"]==0 and x["packed_visited"]==96*96 for x in certs)):
        raise ValueError("missing actual no-backing/mixed/packed-only provider evidence")
    if len(certs)<10 or "PASS actual product certificates, parity and fallback" not in cert.read_text():
        raise ValueError("missing exact certificate gate")
    peak={}
    for line in rss.read_text().splitlines():
        m=re.fullmatch(r"(baseline|candidate|cert) (\d+)",line)
        if not m or m[1] in peak or int(m[2])<=0: raise ValueError("bad RSS metric")
        peak[m[1]]=int(m[2])
    if set(peak)!={"baseline","candidate","cert"}: raise ValueError("missing RSS")
    results=[]
    for res in (160,256):
        local=("cube-local-ab","cube-local-ba")
        bc=statistics.median(b[x,res]["us"] for x in local)
        cc=statistics.median(c[x,res]["us"] for x in local)
        ratios={k:c[k,res]["us"]/b[k,res]["us"] for k in ("cold","same-key-material","same-key-seek","same-key-seek-back")}
        baseline_scrub=sum(b[x,res]["us"] for x in scrub)
        candidate_scrub=sum(c[x,res]["us"] for x in scrub)
        baseline_series=[baseline_scrub]+[sum(b[x,res]["us"] for x in names) for names in scrub_repeats]
        candidate_series=[candidate_scrub]+[sum(c[x,res]["us"] for x in names) for names in scrub_repeats]
        checks={
            "local_at_least_1_3x_prior_product":bc>=1.3*cc,
            "local_at_least_95pct_reuse":all(c[x,res]["hits"]>=.95*res*res and c[x,res]["changed"]>0 for x in local),
            "future_only_exact_all_reuse":all(c[x,res]["hits"]==res*res and c[x,res]["changed"]==0 for x in ("cube-future-insert","cube-future-delete")),
            "owner_or_global_changes_cold":all(c[x,res]["hits"]==0 for x in ("cube-global-reorder","camera-change","size-change")),
            "same_key_and_cold_within_25pct_or_20ms":all(c[k,res]["us"]<=max(1.25*b[k,res]["us"],b[k,res]["us"]+20000) for k in ratios),
            # New row revision cannot inherit old temporal intervals. The
            # next seek may reconstruct them lazily; charge that work too.
            "arbitrary_reverse_scrub_total_not_slower":candidate_scrub<=baseline_scrub,
            "three_scrub_series_median_not_slower":statistics.median(candidate_series)<=statistics.median(baseline_series),
            "low_res_first_post_edit_seek_warm":res!=160 or c["post-edit-seek",res]["us"]<=max(1.25*b["post-edit-seek",res]["us"],b["post-edit-seek",res]["us"]+20000),
            "edit_then_seek_return_total_not_slower":cc+c["post-edit-seek",res]["us"]+c["post-edit-return",res]["us"]<=bc+b["post-edit-seek",res]["us"]+b["post-edit-return",res]["us"],
        }
        results.append(dict(res=res,baseline_local_median_us=bc,candidate_local_median_us=cc,speedup=bc/cc,same_key_ratios=ratios,baseline_scrub_total_us=baseline_scrub,candidate_scrub_total_us=candidate_scrub,baseline_scrub_series_us=baseline_series,candidate_scrub_series_us=candidate_series,checks=checks,passed=all(checks.values())))
    editors_ok=all(ce[k]["hits"]>=.95*96*96 for k in ce)
    eligibility=all(x["passed"] for x in results) and editors_ok
    summary=dict(schema=1,source_base="dbdb83abd217cef74047ff34f2bb5b9ec0215dc9",correctness_passed=True,performance_eligible=eligibility,editor_reuse_passed=editors_ok,process_peak_rss_bytes=peak,results=results,baseline_rows=list(b.values()),candidate_rows=list(c.values()),baseline_editor=list(be.values()),candidate_editor=list(ce.values()),certificate_payloads=certs,history_verification=histories,selected_seek_certificates=seeks)
    out.write_text(json.dumps(summary,sort_keys=True,indent=2)+"\n")
    print(json.dumps(summary,sort_keys=True))
    return 0 if eligibility else 3
try:
    sys.exit(main())
except (ValueError,TypeError,KeyError,UnicodeError,OSError) as e:
    # No raw file content or exception value (could carry an input line).
    out.write_text(json.dumps(dict(schema=1,correctness_passed=False,performance_eligible=False,stage="aggregate"))+"\n")
    sys.exit(2)
