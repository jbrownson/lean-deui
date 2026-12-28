#!/usr/bin/env python3
"""Exercise the real production path router against actual commit diffs.
No GitHub calls, no compiler, no changes to the working tree."""
from pathlib import Path
import json,os,subprocess,tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent.parent
CONFIG=json.loads((HERE/"production.json").read_text())
EXPECTED={"native_cam","authoritative","wasm"}
assert set(CONFIG["jobs"])==EXPECTED
NATIVE={"native_cam","authoritative"}

def git(repo,*args):
    return subprocess.check_output(["git","-C",str(repo),*args],text=True,stderr=subprocess.STDOUT).strip()
def put(repo,path,body):
    p=repo/path;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(body)

def commit(repo):
    git(repo,"add","-A");git(repo,"commit","-m","sandbox route fixture")
    return git(repo,"rev-parse","HEAD")

def result(repo,before,after,expected,preflight,root):
    event=root/"event.json";out=root/"output.txt";summary=root/"summary.txt"
    event.write_text(json.dumps({"ref":"refs/heads/dot/complete-progred","before":before,"after":after}))
    out.write_text("");summary.write_text("")
    env=os.environ.copy();env.update(GITHUB_EVENT_PATH=str(event),GITHUB_OUTPUT=str(out),GITHUB_STEP_SUMMARY=str(summary))
    proc=subprocess.run(["python3",str(repo/"studies/ci-routing/route.py"),"production"],
       cwd=repo,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,check=True)
    got=dict(line.split("=",1) for line in out.read_text().splitlines())
    assert set(json.loads(got["selected"]))==expected,(before,after,got,proc.stdout)
    assert got["preflight"]==str(preflight).lower(),got
    for job in EXPECTED:assert got[job]==str(job in expected).lower(),got
    return got

def main():
    cases=[
      ("Progred/Builtin.lean",NATIVE,True),
      ("Progred/Boxed.lean",NATIVE,True),
      ("Progred/Graphic.lean",NATIVE,True),
      ("Progred/Moves.lean",NATIVE,True),
      ("Progred/Model.lean",NATIVE,True),
      ("Progred/Menu.lean",NATIVE,True),
      ("Progred/Editing.lean",NATIVE,True),
      ("Progred/ListAction.lean",NATIVE,True),
      ("Deui/Boxes.lean",NATIVE,True),
      ("native/screen.c",NATIVE,True),
      ("examples/fidget-cube.gid",NATIVE,True),
      ("examples/evidence.gid",NATIVE,True),
      ("examples/programmable-slice.gid",NATIVE,True),
      ("examples/adaptive-slice.gid",NATIVE,True),
      ("examples/layer-strategy.gid",NATIVE,True),
      ("examples/region-strategy.gid",NATIVE,True),
      ("examples/clearance-study.gid",NATIVE,True),
      ("studies/wasm-port/browser-spike/editor.mjs",{"wasm"},False),
      ("studies/wasm-port/recovery/production-stock-transforms.json",{"wasm"},False),
      ("studies/browser-text/core.js",{"wasm"},False),
      (".github/workflows/progred-wasm.yml",{"wasm"},False),
      # Optional dedicated workflows, not duplicated by core production gate.
      ("studies/wasm-port/recovery/domain-compatibility.py",set(),False),
      ("studies/wasm-port/recovery/source-reader-compatibility.py",set(),False),
      ("studies/wasm-port/text-port/text.c",set(),False),
      ("studies/ci-routing/production.json",EXPECTED,True),
      ("docs/unrelated.md",set(),False),
    ]
    with tempfile.TemporaryDirectory(prefix="progred-route-policy-") as t:
        root=Path(t);repo=root/"repo";repo.mkdir()
        git(repo,"init","--initial-branch=dot/complete-progred")
        git(repo,"config","user.email","route-fixture@example.invalid")
        git(repo,"config","user.name","Route fixture")
        put(repo,"studies/ci-routing/route.py",(HERE/"route.py").read_text())
        put(repo,"studies/ci-routing/production.json",(HERE/"production.json").read_text())
        for path,_,_ in cases:
            if path=="studies/ci-routing/production.json":continue
            put(repo,path,"original\n")
        before=commit(repo)
        for index,(path,expected,preflight) in enumerate(cases):
            p=repo/path
            if path.endswith("production.json"):p.write_text(p.read_text()+"\n")
            else:p.write_text("revision "+str(index)+"\n")
            after=commit(repo)
            result(repo,before,after,expected,preflight,root)
            before=after
        # One commit with both lanes, and initial/unknown history: fail closed
        # by running all appropriate tests, never silently skipping.
        put(repo,"Progred/Boxed.lean","mixed native change\n")
        put(repo,"studies/wasm-port/recovery/prepare-project.sh","mixed browser change\n")
        after=commit(repo)
        result(repo,before,after,EXPECTED,True,root)
        result(repo,"0"*40,after,EXPECTED,True,root)
    # The direct native Mac push workflow covers the native graph/UI/runtime
    # sources and examples; the optional source-reader no longer reacts to
    # the native-only cube fixture. Its own demo tooling trigger is retained.
    mac=(ROOT/".github/workflows/progred-native-macos.yml").read_text()
    for path in ("Progred/**","Deui/**","native/**","examples/**","Spike/Play.lean","lean-toolchain"):
        assert f"- '{path}'" in mac, path
    reader=(ROOT/".github/workflows/progred-wasm-source-reader.yml").read_text()
    assert "'examples/fidget-cube.gid'" not in reader
    assert "'studies/wasm-port/recovery/source-reader-compatibility.py'" in reader
    print(f"Native-first exact Git-diff route policy PASS ({len(cases)+2} events); Mac and dedicated browser triggers checked.")

if __name__=="__main__":main()
