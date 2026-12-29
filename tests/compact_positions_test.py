#!/usr/bin/env python3
"""Portable native optional-position regression. All graph/source work stays in a temp directory."""
import gzip, hashlib, json, pathlib, re, subprocess, tempfile, zlib, os, shutil
NAMES = ["Scrub","Completion","Colors","OrbitCamera","Toolpaths","LeanImport",
         "LeanBuildMain","KindAuthoring","ProjectionStarter"]
# Local fixed-enum diagnostic receipt only. Metrics stdout remains JSON.
# Never record commands, file paths, error text or graph/source values.
SUBJECTS = set(NAMES) | {"Fixture","ScrubNumeric","StructuredAppend"}
MODES = {"na","baseline","candidate"}
STEPS = {"fixture","ordinary_fixtures","axioms","axiom_probe","proof_baseline","proof_sabotage","numeric_fixture","typed_capture","structural_fixture","oracle_export","oracle_cli_export","oracle_stock_compile","tracked_sizes","measure","measure_before","measure_after",
         "cli_single_write","cli_single_compare","cli_single_overwrite",
         "cli_before_write","cli_before_compare","cli_before_overwrite",
         "cli_after_write","cli_after_compare","cli_after_overwrite",
         "direct_check","direct_before","direct_after","direct_export","source_compare",
         "diff","numeric_diff_guard","numeric_direct_compile","numeric_original_negative",
         "numeric_edited_consumer","structural_noncanonical_guard","structural_direct_compile",
         "structural_ordinary_consumer","final_graph_guard","complete"}
current = None
def mark(subject, mode, step):
    global current
    if subject not in SUBJECTS or mode not in MODES or step not in STEPS:
        raise RuntimeError("Internal diagnostic marker enum")
    current={"subject":subject,"mode":mode,"step":step}
def failure(exc):
    if current is None:
        print("FAIL compact positions acceptance: setup")
        return
    category=("subprocess" if isinstance(exc,subprocess.CalledProcessError) else
              "assertion" if isinstance(exc,AssertionError) else
              "runtime" if isinstance(exc,RuntimeError) else
              "file_missing" if isinstance(exc,FileNotFoundError) else
              "parse" if isinstance(exc,ValueError) else
              "iterator" if isinstance(exc,StopIteration) else "other")
    # Category alone; no exception message, arguments or traceback.
    print("FAIL compact positions acceptance: "+json.dumps({**current,"exception":category},sort_keys=True))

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
def measure(exe,mode,input,output,cwd):
    # The native checker validates and decodes the complete graph and Syntax.
    # Product CI is portable (no GNU time and no performance threshold).
    p=run(exe,mode,input,output,cwd=cwd)
    line=next(l for l in p.stdout.splitlines() if l.startswith("METRICS "))
    values={k:int(v) for k,v in (x.split("=") for x in line.split()[1:])}
    return {"retainedPositions":values["retainedPositions"],**sizes(output)}
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def main():
    root=pathlib.Path(__file__).resolve().parents[1]
    build=root/".lake/build"
    exe=build/"bin/compact_positions_check"
    cli=build/"bin/progred_lean"
    exporter=build/"bin/gid_build_export"
    original_lib=build/"lib/lean"
    hashes={n:digest(root/"Progred"/(n+".lean.gid")) for n in NAMES}
    direct_virtuals=[build/"gid-source"/"Progred"/(n+".lean") for n in NAMES if n!="LeanBuildMain"]
    if any(p.exists() or p.is_symlink() for p in direct_virtuals):
        raise RuntimeError("Unexpected normal nonseed direct source intermediate")
    mark("Fixture","na","fixture")
    run(exe,"--fixture",cwd=root)
    mark("Fixture","na","ordinary_fixtures")
    run(exe,"--generic",*sorted((root/"examples").glob("*.gid")),cwd=root)
    with tempfile.TemporaryDirectory(prefix="gid-position-regression-",dir=build) as work:
      work=pathlib.Path(work)
      metrics={}
      proof=work/"AxiomProbe.lean"
      proof.write_text("import Progred.GidText.CompactPositions\n#print axioms Progred.GidText.CompactPositions.load_writeImplicitPositions\n#print axioms Progred.GidText.CompactPositions.writeImplicitPositions_no_null\n")
      mark("Fixture","na","axiom_probe")
      p=run("lake","env","lean",proof,cwd=root)
      for label in ("load_writeImplicitPositions","writeImplicitPositions_no_null"):
        full=re.escape("Progred.GidText.CompactPositions."+label)
        found=re.findall(r"'"+full+r"' depends on axioms:\s*\[([^\]]*)\]",p.stdout+p.stderr)
        if len(found)!=1: raise RuntimeError("Missing actual axiom dependency report")
        if [x.strip() for x in found[0].split(",")] != ["propext","Classical.choice","Quot.sound"]:
          raise RuntimeError("Actual axiom dependency set differs from exact allowed order")
      mark("Fixture","na","axioms")
      run("lake","env","lean","Progred/Axioms.lean",cwd=root)
      # Existing proof must elaborate; replacing the exact emission condition
      # with always-true must fail on the canonical proof, not on a path.
      source=(root/"Progred/GidText/CompactPositions.lean").read_text()
      baseline=work/"ProofBaseline.lean"; baseline.write_text(source)
      mark("Fixture","na","proof_baseline")
      run("lake","env","lean",baseline,cwd=root)
      mark("Fixture","na","proof_sabotage")
      condition="  decide (items.map Prod.fst = Position.spread items.length)"
      if source.count(condition)!=1: raise RuntimeError("Sabotage anchor")
      sabotage=work/"ProofSabotage.lean"
      sabotage.write_text(source.replace(condition,"  true",1))
      failed=subprocess.run(["lake","env","lean",str(sabotage)],cwd=root,capture_output=True,text=True)
      lines=sabotage.read_text().splitlines()
      lo=next(i for i,l in enumerate(lines,1) if l.startswith("theorem canonical_exact"))
      hi=next(i for i,l in enumerate(lines,1) if i>lo and l.startswith("--"))
      actual_errors=[]
      for row in (failed.stdout+failed.stderr).splitlines():
        if "error:" in row:
          actual_errors.extend(re.findall(r"ProofSabotage\.lean:([0-9]+):[0-9]+:",row))
      if failed.returncode==0 or not any(lo<=int(n)<hi for n in actual_errors):
        raise RuntimeError("Unsound always-omit proof not rejected at canonical proof")
      mark("Fixture","na","numeric_fixture")
      numeric=work/"numeric"
      run(build/"bin/repository_bootstrap_check",numeric,cwd=root)
      edited_scrub=numeric/"Scrub.edited.lean.gid"
      fixture=work/"fixture"; fixture.mkdir()
      src=fixture/"TailAppendUI.lean"
      src.write_text("def keptValue : Nat := 7\ntheorem keptLaw : keptValue = 7 := rfl\n")
      structural_before=fixture/"TailAppendUI.lean.gid"
      mark("Fixture","na","typed_capture")
      run(cli,"import-authoritative",src,structural_before,"--trusted","--root",fixture,cwd=root)
      mark("Fixture","na","structural_fixture")
      physical=work/"physical"; physical.mkdir()
      run(build/"bin/nat_append_ui_check",src,structural_before,physical,cwd=root)
      if (physical/"verified.txt").read_text().strip()!="true": raise RuntimeError("Physical append verification")
      structural_after=physical/"TailAppendUI.lean.gid"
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
        # Explicit original graph export is independent of any normal Lake
        # generated-source path (all eight nonseed direct authorities have none).
        mark(n,"na","oracle_export")
        stockroot=work/"ordinary"
        ordinary=stockroot/"Progred"/(n+".lean")
        ordinary.parent.mkdir(parents=True,exist_ok=True)
        run(exporter,inp,ordinary,"Progred."+n,cwd=root)
        mark(n,"na","oracle_cli_export")
        reference=ordinary.read_bytes()
        if export(inp,work/(n+"-original-cli.lean"))!=reference:
          raise RuntimeError("Original compiler/CLI export bytes differ")
        # Check that exact independent stock source with Lake's actual
        # module setup and ordinary Lean text frontend in a fresh output.
        mark(n,"na","oracle_stock_compile")
        setup=build/"ir/Progred"/(n+".setup.json")
        stocklib=work/"stock-lib"/"Progred"
        stocklib.mkdir(parents=True,exist_ok=True)
        run("lean","-DElab.async=false",ordinary,"--setup",setup,
            "-o",stocklib/(n+".olean"),cwd=stockroot,
            env=dict(os.environ,LEAN_PATH=str(original_lib)))
        for mode in ("baseline","candidate"):
          target=work/(n+"-"+mode+".lean.gid")
          mark(n,mode,"measure")
          metrics[n][mode]=measure(exe,mode,inp,target,root)
          cli_conversion(n,mode,"single",inp,work/(n+"-"+mode+"-cli.lean.gid"),target)
          mark(n,mode,"direct_check")
          direct(target)
          mark(n,mode,"direct_export")
          plain=export(target,work/(n+"-"+mode+".export.lean"))
          mark(n,mode,"source_compare")
          if plain != reference:
            raise RuntimeError("Candidate source differs from independent ordinary stock export")
      for name,before,after in [
          ("ScrubNumeric",root/"Progred/Scrub.lean.gid",edited_scrub),
          ("StructuredAppend",structural_before,structural_after)]:
        metrics[name]={}
        for mode in ("baseline","candidate"):
          b=work/(name+"-"+mode+"-before.lean.gid")
          c=work/(name+"-"+mode+"-after.lean.gid")
          mark(name,mode,"measure_before")
          bm=measure(exe,mode,before,b,root)
          mark(name,mode,"measure_after")
          am=measure(exe,mode,after,c,root)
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
      mark("Fixture","na","final_graph_guard")
      if hashes!={n:digest(root/"Progred"/(n+".lean.gid")) for n in NAMES}:
        raise RuntimeError("Original published graph bytes changed")
      if any(p.exists() or p.is_symlink() for p in direct_virtuals):
        raise RuntimeError("Normal nonseed direct authority generated virtual source")
      if any((root/"Progred"/(n+".lean")).exists() for n in NAMES):
        raise RuntimeError("Competing source authority was created")
      mark("StructuredAppend","candidate","complete")
      print("PASS optional compact positions exact proof, CLI, all nine authorities and actual edit cases")
      print(json.dumps(metrics,indent=2))
if __name__=="__main__":
    try: main()
    except Exception as exc:
        failure(exc)
        raise SystemExit(1) from None
