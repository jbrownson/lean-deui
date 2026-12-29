#!/usr/bin/env python3
"""Local-only aggregate benchmark; never publish GID/source/log payloads."""
import argparse, gzip, json, pathlib, subprocess, tempfile, time, zlib, os, shutil
NAMES = ["Scrub","Completion","Colors","OrbitCamera","Toolpaths","LeanImport",
         "LeanBuildMain","KindAuthoring","ProjectionStarter"]
# Local fixed-enum diagnostic receipt only. Metrics stdout remains JSON.
# Never record commands, file paths, error text or graph/source values.
SUBJECTS = set(NAMES) | {"Fixture","ScrubNumeric","StructuredAppend"}
MODES = {"na","baseline","candidate"}
STEPS = {"fixture","tracked_sizes","measure","measure_before","measure_after",
         "cli_single_write","cli_single_compare","cli_single_overwrite",
         "cli_before_write","cli_before_compare","cli_before_overwrite",
         "cli_after_write","cli_after_compare","cli_after_overwrite",
         "direct_check","direct_before","direct_after","direct_export","source_compare",
         "diff","numeric_diff_guard","numeric_direct_compile","numeric_original_negative",
         "numeric_edited_consumer","structural_noncanonical_guard","structural_direct_compile",
         "structural_ordinary_consumer","complete"}
status_path = os.environ.get("PROGRED_STUDY_STATUS")
current = None
def mark(subject, mode, step):
    global current
    if subject not in SUBJECTS or mode not in MODES or step not in STEPS:
        raise RuntimeError("Internal diagnostic marker enum")
    current={"subject":subject,"mode":mode,"step":step}
    if status_path: pathlib.Path(status_path).write_text(json.dumps(current))
def failure(exc):
    if current is None or not status_path: return
    category=("subprocess" if isinstance(exc,subprocess.CalledProcessError) else
              "assertion" if isinstance(exc,AssertionError) else
              "runtime" if isinstance(exc,RuntimeError) else
              "file_missing" if isinstance(exc,FileNotFoundError) else
              "parse" if isinstance(exc,ValueError) else
              "iterator" if isinstance(exc,StopIteration) else "other")
    # Category alone; no exception message, arguments or traceback.
    pathlib.Path(status_path).write_text(json.dumps({**current,"exception":category}))

def run(*args, **kw):
    return subprocess.run([str(x) for x in args], check=True, text=True,
                          capture_output=True, **kw)
def sizes(path):
    raw = path.read_bytes()
    framed = f"blob {len(raw)}\0".encode() + raw
    return {"raw":len(raw),"gzip6":len(gzip.compress(raw, compresslevel=6, mtime=0)),
            "gitLooseZlib":len(zlib.compress(framed))}
def diff(a,b):
    p = subprocess.run(["git","diff","--no-index","--numstat","--",str(a),str(b)],
                       text=True,capture_output=True)
    if p.returncode not in (0,1): raise RuntimeError("git diff failed")
    return tuple(map(int,p.stdout.split("\t")[:2])) if p.stdout else (0,0)
def measure(exe,mode,input,output):
    timer = output.with_suffix(".rss")
    # GNU time measures the separate actual native process. This includes
    # validation; phase wall times exclude the other phases, peak RSS does not.
    p=run("/usr/bin/time","-f","%e %M","-o",timer,exe,mode,input,output)
    line=next(l for l in p.stdout.splitlines() if l.startswith("METRICS "))
    values={k:int(v) for k,v in (x.split("=") for x in line.split()[1:])}
    wall,rss=timer.read_text().split()
    return {**values,**sizes(output),"processWallSec":float(wall),"peakRssKiB":int(rss)}
def main():
    a=argparse.ArgumentParser()
    a.add_argument("--root",type=pathlib.Path,required=True)
    a.add_argument("--exe",type=pathlib.Path,required=True)
    a.add_argument("--edited-scrub",type=pathlib.Path,required=True)
    a.add_argument("--structural-before",type=pathlib.Path,required=True)
    a.add_argument("--structural-after",type=pathlib.Path,required=True)
    a.add_argument("--cli",type=pathlib.Path,required=True)
    args=a.parse_args()
    root=args.root.resolve(); exe=args.exe.resolve(); cli=args.cli.resolve()
    mark("Fixture","na","fixture")
    run(exe,"--fixture")
    with tempfile.TemporaryDirectory(prefix="gid-position-study-") as work:
      work=pathlib.Path(work)
      metrics={}
      def cli_conversion(subject,mode,phase,inp,target,expected):
        mark(subject,mode,"cli_"+phase+"_write")
        argv=[cli,"compact-selective",inp,target]
        if mode=="candidate": argv.append("--implicit-positions")
        run(*argv,cwd=root)
        mark(subject,mode,"cli_"+phase+"_compare")
        if target.read_bytes()!=expected.read_bytes(): raise RuntimeError("Actual CLI optional/default output differs from checked serializer")
        saved=target.read_bytes()
        mark(subject,mode,"cli_"+phase+"_overwrite")
        p=subprocess.run([str(x) for x in argv],cwd=root,capture_output=True)
        if p.returncode==0 or target.read_bytes()!=saved: raise RuntimeError("CLI overwrote existing output")
        return True
      def direct(path):
        p=run(cli,"check",path,"--trusted",cwd=root)
        if "No source reparse" not in p.stdout: raise RuntimeError("Missing direct compiler gate")
      def export(path,target):
        run(cli,"export",path,target,cwd=root)
        return target.read_bytes()
      for n in NAMES:
        inp=root/"Progred"/(n+".lean.gid")
        mark(n,"na","tracked_sizes")
        metrics[n]={"tracked":sizes(inp)}
        for mode in ("baseline","candidate"):
          target=work/(n+"-"+mode+".lean.gid")
          mark(n,mode,"measure")
          metrics[n][mode]=measure(exe,mode,inp,target)
          cli_conversion(n,mode,"single",inp,work/(n+"-"+mode+"-cli.lean.gid"),target)
          mark(n,mode,"direct_check")
          direct(target)
          mark(n,mode,"direct_export")
          plain=export(target,work/(n+"-"+mode+".export.lean"))
          mark(n,mode,"source_compare")
          if plain != (root/".lake/build/gid-source/Progred"/(n+".lean")).read_bytes():
            raise RuntimeError("Candidate source differs from actual Lake interchange")
      for name,before,after in [
          ("ScrubNumeric",root/"Progred/Scrub.lean.gid",args.edited_scrub),
          ("StructuredAppend",args.structural_before,args.structural_after)]:
        metrics[name]={}
        for mode in ("baseline","candidate"):
          b=work/(name+"-"+mode+"-before.lean.gid")
          c=work/(name+"-"+mode+"-after.lean.gid")
          mark(name,mode,"measure_before")
          bm=measure(exe,mode,before,b)
          mark(name,mode,"measure_after")
          am=measure(exe,mode,after,c)
          cli_conversion(name,mode,"before",before,work/(name+"-"+mode+"-before-cli.lean.gid"),b)
          cli_conversion(name,mode,"after",after,work/(name+"-"+mode+"-after-cli.lean.gid"),c)
          mark(name,mode,"direct_before")
          direct(b)
          mark(name,mode,"direct_after")
          direct(c)
          mark(name,mode,"diff")
          metrics[name][mode]={"addedRemovedLines":diff(b,c),"beforeRetainedPositions":bm["retainedPositions"],"afterRetainedPositions":am["retainedPositions"]}
          if name == "ScrubNumeric":
            mark(name,mode,"numeric_diff_guard")
            if sum(metrics[name][mode]["addedRemovedLines"]) >= 50: raise RuntimeError("Numeric edit diff churn")
            # Use the repository's proven direct-edit import arrangement:
            # one complete coherent copied library, with only the selected
            # old Scrub artifacts removed, and no original search fallback.
            original_lib=root/".lake/build/lib/lean"
            lib=work/(mode+"-scrub-lib")
            mark(name,mode,"numeric_direct_compile")
            shutil.copytree(original_lib,lib)
            try:
                for stale in (lib/"Progred").glob("Scrub.*"): stale.unlink()
                out=lib/"Progred/Scrub.olean"
                p=run(cli,"compile",c,out,"--trusted",cwd=root)
                if "no source parser" not in p.stdout: raise RuntimeError("Missing direct Scrub artifact")
                probe=work/(mode+"-ScrubConsumer.lean")
                probe.write_text("import Progred.Scrub\nopen Progred\n#guard !((Scrub.beginAt [] 0 0 ⟨1,1⟩ 100 false).travel [⟨3,0⟩]).dragging\n#guard ((Scrub.beginAt [] 0 0 ⟨1,1⟩ 100 false).travel [⟨4,0⟩]).dragging\n")
                mark(name,mode,"numeric_original_negative")
                old=subprocess.run(["lean",str(probe)],cwd=root,env=dict(os.environ,LEAN_PATH=str(original_lib)),capture_output=True)
                if old.returncode==0: raise RuntimeError("Original Scrub unexpectedly satisfies changed threshold")
                mark(name,mode,"numeric_edited_consumer")
                run("lean",probe,cwd=root,env=dict(os.environ,LEAN_PATH=str(lib)))
            finally:
                shutil.rmtree(lib)
          else:
            mark(name,mode,"structural_noncanonical_guard")
            if am["retainedPositions"] <= bm["retainedPositions"]: raise RuntimeError("Real structural edit did not exercise new noncanonical list positions")
            output=work/(name+"-"+mode+".olean")
            mark(name,mode,"structural_direct_compile")
            p=run(cli,"compile",c,output,"--trusted",cwd=root)
            if "no source parser" not in p.stdout: raise RuntimeError("Missing direct compiled artifact")
            # Actual ordinary downstream proof imports the generated artifact.
            lib=work/(mode+"-lib"); lib.mkdir()
            output.rename(lib/"TailAppendUI.olean")
            probe=work/(mode+"-Downstream.lean")
            probe.write_text("import TailAppendUI\nexample : keptValue = 7 := keptLaw\nexample : uiValue = 21 := rfl\nexample : uiNext = 22 := rfl\n#guard uiValue == 21\n#guard uiNext == 22\n")
            mark(name,mode,"structural_ordinary_consumer")
            run("lean",probe,cwd=root,env=dict(os.environ,LEAN_PATH=str(lib)))
      mark("StructuredAppend","candidate","complete")
      print(json.dumps(metrics,indent=2))
if __name__=="__main__":
    try: main()
    except Exception as exc:
        failure(exc)
        raise
