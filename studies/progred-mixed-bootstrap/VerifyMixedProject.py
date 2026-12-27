#!/usr/bin/env python3
"""Reproduce the three real implementation-module authoritative build."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

PROBE = """import Progred.LeanData
import Progred.Builtin
import Progred.Display

open Progred Deui

#guard (LeanData.checked [1,2] (.leaf "bad" [3])).bytes == [1,2]
#guard (Builtin.function? Builtin.Layout.disclose).isSome
#guard (Node.disclose "proof" (.mono "rfl" "ink")).hasDisclosure
#guard !(Node.disclose "editable" (.part Kinds.name)).hasDisclosure
#guard (Node.either [.part Kinds.name,.disclose "text" (.part LeanData.spelling)]).fieldKeys == [Kinds.name,LeanData.spelling]

theorem checkedProof (bs : List UInt8) (p : LeanData.Piece) :
    (LeanData.checked bs p).bytes = bs := LeanData.checked_bytes bs p

theorem stillProof (c c' : Display.Seen) (h : Display.still c c' = true) :
    c' = c := Display.eq_of_still c c' h

#print axioms checkedProof
#print axioms stillProof
"""
CONSUMER = """import Probe
open Progred

example (bs : List UInt8) (p : LeanData.Piece) :
    (LeanData.checked bs p).bytes = bs := checkedProof bs p
example (a b : Display.Seen) (h : Display.still a b = true) :
    b = a := stillProof a b h
#print axioms checkedProof
#print axioms stillProof
"""


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--repo", type=Path, required=True)
    p.add_argument("--driver", type=Path, required=True)
    p.add_argument("--lean", type=Path, required=True)
    p.add_argument("--cli", type=Path, required=True)
    p.add_argument("--work", type=Path, required=True)
    args = p.parse_args()
    repo, driver, lean, cli = (x.resolve() for x in (args.repo,args.driver,args.lean,args.cli))
    work = args.work.absolute()
    work.mkdir(parents=True,exist_ok=False)
    project = work / "project"
    (project/"Progred").mkdir(parents=True)
    library = repo/".lake/build/lib/lean"
    env = dict(os.environ, PATH=str(lean.parent)+os.pathsep+os.environ.get("PATH",""),
               LEAN_PATH=str(library))
    env.pop("LEAN_SYSROOT",None)
    for name in ("LeanData","Builtin","Display"):
        source = repo/f"Progred/{name}.lean"
        target = project/f"Progred/{name}.lean.gid"
        subprocess.run([str(cli),"import-authoritative",str(source),str(target),"--trusted",
                        "--root",str(repo),"--compact"],cwd=repo,env=env,check=True)
        assert not (project/f"Progred/{name}.lean").exists()
        original_export = work/f"{name}-export.lean"
        subprocess.run([str(cli),"export",str(target),str(original_export)],cwd=repo,env=env,check=True)
        assert original_export.read_bytes() == source.read_bytes()
    (project/"Probe.lean").write_text(PROBE)
    out = work/"result"
    subprocess.run([sys.executable,str(driver),"--root",str(project),"--externals",str(library),
                    "--lean",str(lean),"--cli",str(cli),"--trusted","--output",str(out),
                    "Probe.lean","Progred/Display.lean.gid","Progred/Builtin.lean.gid",
                    "Progred/LeanData.lean.gid"],cwd=work,env=env,check=True)
    manifest = json.loads((out/"build.json").read_text())
    assert [x["module"] for x in manifest["results"]] == ["Progred.LeanData","Progred.Builtin","Progred.Display","Probe"]
    assert [x["route"] for x in manifest["results"]] == ["direct-gid"]*3+["stock-text"]
    downstream = work/"Consumer.lean"
    downstream.write_text(CONSUMER)
    result = subprocess.check_output([str(lean),str(downstream)],cwd=work,
                                     env=dict(env,LEAN_PATH=str(out/".lake/build/lib/lean")),text=True)
    (work/"consumer.log").write_text(result)
    assert "'checkedProof' does not depend on any axioms" in result
    assert "'stillProof' depends on axioms: [propext]" in result
    print(result,flush=True)
    print("Verified actual three authoritative implementation GIDs, independent exact source export, ordinary downstream proof import from fresh output.")


if __name__ == "__main__":
    main()
