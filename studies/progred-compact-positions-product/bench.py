#!/usr/bin/env python3
"""Local-only aggregate benchmark; never publish GID/source/log payloads."""
import argparse, gzip, json, pathlib, subprocess, tempfile, time, zlib, os
NAMES = ["Scrub","Completion","Colors","OrbitCamera","Toolpaths","LeanImport",
         "LeanBuildMain","KindAuthoring","ProjectionStarter"]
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
    run(exe,"--fixture")
    with tempfile.TemporaryDirectory(prefix="gid-position-study-") as work:
      work=pathlib.Path(work)
      metrics={}
      def cli_conversion(mode,inp,target,expected):
        argv=[cli,"compact-selective",inp,target]
        if mode=="candidate": argv.append("--implicit-positions")
        run(*argv,cwd=root)
        if target.read_bytes()!=expected.read_bytes(): raise RuntimeError("Actual CLI optional/default output differs from checked serializer")
        saved=target.read_bytes()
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
        metrics[n]={"tracked":sizes(inp)}
        for mode in ("baseline","candidate"):
          target=work/(n+"-"+mode+".lean.gid")
          metrics[n][mode]=measure(exe,mode,inp,target)
          cli_conversion(mode,inp,work/(n+"-"+mode+"-cli.lean.gid"),target)
          direct(target)
          plain=export(target,work/(n+"-"+mode+".export.lean"))
          if plain != (root/".lake/build/gid-source/Progred"/(n+".lean")).read_bytes():
            raise RuntimeError("Candidate source differs from actual Lake interchange")
      for name,before,after in [
          ("ScrubNumeric",root/"Progred/Scrub.lean.gid",args.edited_scrub),
          ("StructuredAppend",args.structural_before,args.structural_after)]:
        metrics[name]={}
        for mode in ("baseline","candidate"):
          b=work/(name+"-"+mode+"-before.lean.gid")
          c=work/(name+"-"+mode+"-after.lean.gid")
          bm=measure(exe,mode,before,b); am=measure(exe,mode,after,c)
          cli_conversion(mode,before,work/(name+"-"+mode+"-before-cli.lean.gid"),b)
          cli_conversion(mode,after,work/(name+"-"+mode+"-after-cli.lean.gid"),c)
          direct(b); direct(c)
          metrics[name][mode]={"addedRemovedLines":diff(b,c),"beforeRetainedPositions":bm["retainedPositions"],"afterRetainedPositions":am["retainedPositions"]}
          if name == "ScrubNumeric":
            if sum(metrics[name][mode]["addedRemovedLines"]) >= 50: raise RuntimeError("Numeric edit diff churn")
            lib=work/(mode+"-scrub-lib"); (lib/"Progred").mkdir(parents=True)
            out=lib/"Progred/Scrub.olean"
            p=run(cli,"compile",c,out,"--trusted",cwd=root)
            if "no source parser" not in p.stdout: raise RuntimeError("Missing direct Scrub artifact")
            probe=work/(mode+"-ScrubConsumer.lean")
            probe.write_text("import Progred.Scrub\nopen Progred\n#guard !((Scrub.beginAt [] 0 0 ⟨1,1⟩ 100 false).travel [⟨3,0⟩]).dragging\n#guard ((Scrub.beginAt [] 0 0 ⟨1,1⟩ 100 false).travel [⟨4,0⟩]).dragging\n")
            original_lib=root/".lake/build/lib/lean"
            old=subprocess.run(["lean",str(probe)],cwd=root,env=dict(os.environ,LEAN_PATH=str(original_lib)),capture_output=True)
            if old.returncode==0: raise RuntimeError("Original Scrub unexpectedly satisfies changed threshold")
            run("lean",probe,cwd=root,env=dict(os.environ,LEAN_PATH=str(lib)+os.pathsep+str(original_lib)))
          else:
            if am["retainedPositions"] <= bm["retainedPositions"]: raise RuntimeError("Real structural edit did not exercise new noncanonical list positions")
            output=work/(name+"-"+mode+".olean")
            p=run(cli,"compile",c,output,"--trusted",cwd=root)
            if "no source parser" not in p.stdout: raise RuntimeError("Missing direct compiled artifact")
            # Actual ordinary downstream proof imports the generated artifact.
            lib=work/(mode+"-lib"); lib.mkdir()
            output.rename(lib/"TailAppendUI.olean")
            probe=work/(mode+"-Downstream.lean")
            probe.write_text("import TailAppendUI\nexample : keptValue = 7 := keptLaw\nexample : uiValue = 21 := rfl\nexample : uiNext = 22 := rfl\n#guard uiValue == 21\n#guard uiNext == 22\n")
            run("lean",probe,cwd=root,env=dict(os.environ,LEAN_PATH=str(lib)))
      print(json.dumps(metrics,indent=2))
if __name__=="__main__": main()
