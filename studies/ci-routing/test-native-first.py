#!/usr/bin/env python3
"""Exercise the real production path router against actual commit diffs.
No GitHub calls, no compiler, no changes to the working tree."""
from pathlib import Path
import json,os,re,subprocess,tempfile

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

def spike_roots(workflow):
    # Every directly built Spike executable must select its consuming lane,
    # including newly added check targets. Lake owns the actual root mapping.
    lake=(ROOT/"lakefile.lean").read_text()
    roots=dict(re.findall(r"(?m)^lean_exe\s+(\S+)\s+where\s*\n\s*root\s*:=\s*`([A-Za-z0-9_.]+)",lake))
    targets={word for line in workflow.splitlines() if "lake build " in line
             for word in line.split("lake build ",1)[1].split() if word in roots}
    assert targets, "No literal native executable targets detected"
    return {roots[t].replace(".","/")+".lean" for t in targets if roots[t].startswith("Spike.")}

def direct_native_test_cases():
    lanes={}
    for lane,workflow in (("native_cam","progred-native-cam.yml"),
                          ("authoritative","progred-lean-authoritative.yml")):
        for path in spike_roots((ROOT/".github/workflows"/workflow).read_text()):
            lanes.setdefault(path,set()).add(lane)
    return [(path,expected,len(expected)>1) for path,expected in sorted(lanes.items())]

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
      ("Bootstrap/SeedMain.lean",NATIVE,True),
      ("tests/fixtures/asymmetric-ideal.gid",{"native_cam"},False),
      ("studies/progred-staged-root/RouteFixture.lean",{"authoritative"},False),
      ("studies/progred-source-library/RouteFixture.lean",{"authoritative"},False),
      ("studies/progred-lean-check/RouteFixture.lean",{"authoritative"},False),
      ("tests/repository_gid_bootstrap_test.py",{"authoritative"},False),
      ("tests/runtime_layout_test.sh",{"authoritative"},False),
      ("tests/native_lean_export.sh",{"authoritative"},False),
      ("tests/repository_colors_bootstrap_test.py",{"authoritative"},False),
      ("tests/repository_direct_parity.py",{"authoritative"},False),
      ("tests/compact_positions_test.py",{"authoritative"},False),
      ("studies/progred-direct-frontend/normal.sh",{"authoritative"},False),
      ("tests/repository_geometry_bootstrap_test.py",{"authoritative"},False),
      ("tests/repository_leanimport_bootstrap_test.py",{"authoritative"},False),
      ("scripts/native-lean-check-test.sh",{"authoritative"},False),
    ] + direct_native_test_cases()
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
    for path in spike_roots(mac):
        assert f"- '{path}'" in mac, f"Mac direct test missing push trigger: {path}"
    assert "- 'Bootstrap/**'" in mac
    reader=(ROOT/".github/workflows/progred-wasm-source-reader.yml").read_text()
    assert "'examples/fidget-cube.gid'" not in reader
    assert "'studies/wasm-port/recovery/source-reader-compatibility.py'" in reader
    # The production integration retains the direct-native release wrapper,
    # not the isolated generalized compiler's experimental workflow. Check
    # exactly the four native reusable jobs plus this route fixture.
    wrapper=(ROOT/".github/workflows/progred-direct-native-release.yml").read_text()
    wrapper_code="\n".join(line for line in wrapper.splitlines() if not line.lstrip().startswith("#"))
    assert "branches: [dot/direct-native-release]" in wrapper_code
    assert "run: python3 studies/ci-routing/test-native-first.py" in wrapper_code
    assert wrapper_code.count("if: github.ref == 'refs/heads/dot/direct-native-release'")==5
    assert wrapper_code.count("uses: ./.github/workflows/")==4
    assert "progred-wasm" not in wrapper_code and "deploy" not in wrapper_code
    for workflow in ("progred-native-cam.yml","progred-lean-authoritative.yml",
                     "progred-native-macos.yml","progred-native-build-perf.yml"):
        body=(ROOT/".github/workflows"/workflow).read_text()
        assert wrapper_code.count(f"uses: ./.github/workflows/{workflow}")==1
        assert "refs/heads/dot/general-direct-gid" in body
        assert "refs/heads/dot/direct-native-release" in body
    print(f"Native-first exact Git-diff route policy PASS ({len(cases)+2} events); Mac and dedicated browser triggers checked.")

if __name__=="__main__":main()
