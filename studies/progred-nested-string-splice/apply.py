#!/usr/bin/env python3
"""Apply exact nested ordinary string term edit to a disposable public subject."""
import json, os, pathlib, subprocess, sys, tempfile

def git(root,*args,env=None):
    return subprocess.run(["git","-C",str(root),*args],check=True,env=env,
                          stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True).stdout.rstrip("\r\n")
def check(ok):
    if not ok: raise RuntimeError("Exact public overlay guard failed")
def main():
    check(len(sys.argv)==2)
    root=pathlib.Path(sys.argv[1]).resolve()
    study=pathlib.Path(__file__).resolve().parent
    m=json.loads((study/"manifest.json").read_text())
    check(git(root,"rev-parse","HEAD")==m["base"])
    check(git(root,"rev-parse","HEAD^{tree}")==m["baseTree"])
    check(not git(root,"status","--porcelain"))
    for path,entry in m["modifications"].items():
        dst=root/path
        check(git(root,"hash-object",str(dst))==entry["base"])
        s=dst.read_bytes().decode("utf-8")
        for old,new in entry["transforms"]:
            check(s.count(old)==1)
            s=s.replace(old,new,1)
        dst.write_bytes(s.encode("utf-8"))
        check(git(root,"hash-object",str(dst))==entry["expected"])
    expected=set(m["modifications"])
    check({line[3:] for line in git(root,"status","--porcelain","--untracked-files=all").splitlines()}==expected)
    # Verify complete exact product tree with isolated index in build dir.
    build=root/".lake/build"
    build.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="string-splice-index-",dir=build) as d:
        env=dict(os.environ,GIT_INDEX_FILE=str(pathlib.Path(d)/"index"))
        git(root,"read-tree",m["baseTree"],env=env)
        git(root,"add","--",*sorted(expected),env=env)
        check(git(root,"write-tree",env=env)==m["expectedProductTree"])
    print("Exact source overlay verified; public GID authorities untouched")
if __name__=="__main__": main()
