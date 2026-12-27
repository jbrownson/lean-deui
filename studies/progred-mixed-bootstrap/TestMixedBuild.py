#!/usr/bin/env python3
"""Strict synthetic regression for the actual mixed-project CLI/driver."""
import argparse
from pathlib import Path
import os
import subprocess
import sys


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--driver", type=Path, required=True)
    p.add_argument("--lean", type=Path, required=True)
    p.add_argument("--cli", type=Path, required=True)
    p.add_argument("--work", type=Path, required=True)
    args = p.parse_args()
    work = args.work.absolute()
    work.mkdir(parents=True, exist_ok=False)
    root = work / "project"
    external = work / "external"
    root.mkdir()
    external.mkdir()
    lean, cli, driver = (x.resolve() for x in (args.lean,args.cli,args.driver))
    env = dict(os.environ)
    env.pop("LEAN_SYSROOT", None)
    env["PATH"] = str(lean.parent) + os.pathsep + env.get("PATH", "")
    env["LEAN_PATH"] = str(external)
    a, b, proof = (root / f"{name}.lean" for name in ("A","B","Proof"))
    gid = root / "B.lean.gid"
    a.write_text("def upstream : Nat := 7\n")
    b.write_text("import A\ndef downstream : Nat := upstream + 1\n")
    proof.write_text("import B\ntheorem checked : downstream = 8 := rfl\n#guard downstream == 8\n")
    subprocess.run([str(lean), "-R",str(root),"-o",str(external/"A.olean"),str(a)],
                   cwd=work, env=env, check=True)
    subprocess.run([str(cli),"import-authoritative",str(b),str(gid),"--root",str(root),"--trusted","--compact"],
                   cwd=work, env=env, check=True)
    original = work / "B-original.lean"
    b.rename(original)
    original_gid = gid.read_bytes()

    def test(tag, expected=None, inputs=("Proof.lean","B.lean.gid","A.lean"), published=None):
        out = work / (published or tag)
        cmd = [sys.executable,str(driver),"--root",str(root),"--externals",str(external),
               "--lean",str(lean),"--cli",str(cli),"--output",str(out),"--trusted",*inputs]
        result = subprocess.run(cmd, cwd=work, env=env, text=True, stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (work / (tag+".log")).write_text(result.stdout)
        print(tag + ": " + result.stdout.strip(),flush=True)
        if expected is None:
            assert result.returncode == 0 and (out/"build.json").is_file(), tag
        else:
            assert result.returncode != 0 and expected in result.stdout, tag
            assert not out.exists() or published is not None, tag
        assert gid.read_bytes() == original_gid
        assert not list(work.glob(".*.stage-*"))
        assert not list(work.glob(".*.lock"))

    test("first")
    test("existing-output","Output already exists",published="first")
    a.write_text("def upstream : Nat := 10\n")
    test("stale-proof","Compilation failed for Proof")
    proof.write_text("import B\ntheorem checked : downstream = 11 := rfl\n#guard downstream == 11\n")
    test("updated")
    # Ordinary downstream import from the fresh published mixed artifact
    # root, without access to any selected source or stale external root.
    downstream = work / "Consumer.lean"
    downstream.write_text("import Proof\nexample : downstream = 11 := checked\n")
    subprocess.run([str(lean),str(downstream)],cwd=work,check=True,
                   env=dict(env,LEAN_PATH=str(work/"updated/.lake/build/lib/lean")))
    test("omitted-local","Project-local import A omitted",inputs=("B.lean.gid","Proof.lean"))
    a.write_text("import B\ndef upstream : Nat := 10\n")
    test("mixed-cycle","Cycle among selected module headers")
    a.write_text("import Missing.Module\ndef upstream : Nat := 10\n")
    test("missing","unknown module prefix")
    a.write_text("def upstream : Nat := 10\n")
    b.write_text(original.read_text())
    test("competing","Competing .lean and .lean.gid")
    b.unlink()
    test("duplicate","Duplicate/outside input",inputs=("A.lean","B.lean.gid","B.lean.gid"))
    print("Verified actual text edit invalidates dependent authoritative GID and ordinary proof, missing/omitted/cycle/duplicate/competing sources, refusal to reuse old output, no partial publications.",flush=True)


if __name__ == "__main__":
    main()
