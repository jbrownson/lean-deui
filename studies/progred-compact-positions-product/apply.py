#!/usr/bin/env python3
"""Apply exact optional-position product overlay to disposable public subject."""
import json, pathlib, subprocess, sys
def fail(label): raise RuntimeError(label)
def git(root,*args):
    return subprocess.run(["git","-C",str(root),*args],check=True,
                          stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True).stdout.rstrip("\r\n")
def blob(root, p): return git(root,"hash-object",str(p))
def main():
    if len(sys.argv)!=2: fail("usage: apply.py SUBJECT")
    root=pathlib.Path(sys.argv[1]).resolve()
    self_dir=pathlib.Path(__file__).resolve().parent
    m=json.loads((self_dir/"manifest.json").read_text())
    if git(root,"rev-parse","HEAD")!=m["base"] or git(root,"rev-parse","HEAD^{tree}")!=m["baseTree"]:
        fail("unexpected public subject")
    if git(root,"status","--porcelain"): fail("subject not clean")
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
        src=self_dir/entry["studyFile"]; dst=root/path
        if dst.exists() or blob(root,src)!=entry["sha"]: fail("new file guard "+path)
        dst.write_bytes(src.read_bytes())
        if blob(root,dst)!=entry["sha"]: fail("new result guard "+path)
    expected=set(m["patches"])|set(m["additions"])
    actual=set(git(root,"status","--porcelain","--untracked-files=all").splitlines())
    paths={line[3:] for line in actual}
    if paths!=expected: fail("unexpected changed files")
    # A private index gives an independent exact product candidate tree receipt
    # without writing a commit, updating any ref or changing the normal index.
    import os,tempfile
    with tempfile.TemporaryDirectory() as w:
        env=dict(os.environ,GIT_INDEX_FILE=str(pathlib.Path(w)/"index"))
        def indexed(*args):
            return subprocess.run(["git","-C",str(root),*args],env=env,check=True,
                          stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True).stdout.strip()
        indexed("read-tree",m["baseTree"])
        indexed("add","--",*sorted(expected))
        if indexed("write-tree")!=m["expectedProductTree"]: fail("product tree mismatch")
    print("Exact candidate overlay verified; public subject graphs untouched")
if __name__=="__main__": main()
