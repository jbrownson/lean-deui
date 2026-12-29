#!/usr/bin/env python3
"""Apply exact rebased optional-position product overlay to a disposable public subject."""
import json, os, pathlib, subprocess, sys, tempfile
def fail(label): raise RuntimeError(label)
def git(root,*args):
    return subprocess.run(["git","-C",str(root),*args],check=True,
                          stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True).stdout.rstrip("\r\n")
def blob(root,p): return git(root,"hash-object",str(p))
def main():
    if len(sys.argv)!=3: fail("usage: apply.py SUBJECT VERIFIED_PROOF_SOURCE")
    root=pathlib.Path(sys.argv[1]).resolve()
    proof=pathlib.Path(sys.argv[2]).resolve()
    study=pathlib.Path(__file__).resolve().parent
    m=json.loads((study/"manifest.json").read_text())
    if git(root,"rev-parse","HEAD")!=m["base"] or git(root,"rev-parse","HEAD^{tree}")!=m["baseTree"]:
        fail("unexpected public subject")
    if git(proof,"rev-parse","HEAD")!=m["verifiedProofCommit"] or git(proof,"rev-parse","HEAD^{tree}")!=m["verifiedProofTree"]:
        fail("unexpected verified proof source")
    if git(root,"status","--porcelain") or git(proof,"status","--porcelain"): fail("checkout not clean")
    for path,entry in m["patches"].items():
        dst=root/path
        if blob(root,dst)!=entry["before"]: fail("source guard "+path)
        text=dst.read_text()
        for edit in entry["transforms"]:
            if text.count(edit["old"])!=1: fail("source anchor "+path)
            text=text.replace(edit["old"],edit["replacement"],1)
        dst.write_text(text)
        if blob(root,dst)!=entry["after"]: fail("result guard "+path)
    for path,entry in m["additions"].items():
        origin=entry["origin"]
        if origin=="proof": src=proof/entry["sourcePath"]
        elif origin=="study": src=study/entry["sourcePath"]
        else: fail("unknown source origin")
        dst=root/path
        if dst.exists() or blob(root,src)!=entry["sha"]: fail("new file guard "+path)
        dst.write_bytes(src.read_bytes())
        if blob(root,dst)!=entry["sha"]: fail("new result guard "+path)
    expected=set(m["patches"])|set(m["additions"])
    actual=set(git(root,"status","--porcelain","--untracked-files=all").splitlines())
    if {line[3:] for line in actual}!=expected: fail("unexpected changed files")
    # Independent exact git tree using an isolated index; no commit/ref.
    with tempfile.TemporaryDirectory() as w:
        env=dict(os.environ,GIT_INDEX_FILE=str(pathlib.Path(w)/"index"))
        def indexed(*args):
            return subprocess.run(["git","-C",str(root),*args],env=env,check=True,
                         stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True).stdout.rstrip("\r\n")
        indexed("read-tree",m["baseTree"])
        indexed("add","--",*sorted(expected))
        if indexed("write-tree")!=m["expectedProductTree"]: fail("product tree mismatch")
    print("Exact rebased product overlay verified; public GID graphs untouched")
if __name__=="__main__": main()
