#!/usr/bin/env python3
"""Exercise clean Lean export and strict optional graph-metadata reimport."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--cli", type=Path, required=True)
    p.add_argument("--lean", type=Path, required=True)
    p.add_argument("--lib", type=Path, required=True)
    p.add_argument("--check", type=Path, required=True)
    p.add_argument("--work", type=Path, required=True)
    args = p.parse_args()
    cli, lean, lib, check = (x.resolve() for x in (args.cli,args.lean,args.lib,args.check))
    work = args.work.absolute()
    work.mkdir(parents=True,exist_ok=False)
    src = work/"original"
    src.mkdir()
    clean = work/"clean"
    clean.mkdir()
    restored = work/"restored"
    restored.mkdir()
    original = src/"Interop.lean"
    original.write_text("def interopValue : Nat := Nat.succ 7\n")
    env = dict(os.environ, PATH=str(lean.parent)+os.pathsep+os.environ.get("PATH",""),
               LEAN_PATH=str(lib))
    env.pop("LEAN_SYSROOT",None)

    def run(label,args,cwd,expected=None):
        result = subprocess.run(list(map(str,args)),cwd=cwd,env=env,text=True,
                                stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (work/(label+".log")).write_text(result.stdout)
        print(f"{label}: {result.stdout.strip()}",flush=True)
        if expected is None:
            assert result.returncode == 0, label
        else:
            assert result.returncode and expected in result.stdout, label

    raw = work/"raw.lean.gid"
    decorated = work/"decorated.lean.gid"
    forged = work/"forged.progred-meta.gid"
    run("import",[cli,"import-authoritative","Interop.lean",raw,"--trusted"],src)
    run("decorate-and-forge",[lean,"--run",check,"prepare",raw,decorated,forged],src)
    run("plain-default",[cli,"export",decorated,clean/"Interop.lean"],src)
    assert list(clean.iterdir()) == [clean/"Interop.lean"]
    assert (clean/"Interop.lean").read_bytes() == original.read_bytes()
    # Compile and check the clean text without any Progred-side metadata.
    plain_consumer = clean/"Consumer.lean"
    plain_consumer.write_text("import Interop\nexample : interopValue = 8 := rfl\n")
    plain_env = dict(env,LEAN_PATH=str(clean))
    subprocess.run([str(lean),"-o",str(clean/"Interop.olean"),"Interop.lean"],cwd=clean,env=plain_env,check=True)
    subprocess.run([str(lean),str(plain_consumer)],cwd=clean,env=plain_env,check=True)
    print("plain-lean: ordinary Lean source and consumer checked with no Progred library on search path",flush=True)
    # Explicit paired export does not touch the plain-only directory.
    meta = restored/"Interop.progred-meta.gid"
    run("pair",[cli,"export",decorated,restored/"Interop.lean","--sidecar",meta],src)
    assert meta.read_bytes() == decorated.read_bytes()
    assert (restored/"Interop.lean").read_bytes() == original.read_bytes()
    result = work/"restored.lean.gid"
    compact = work/"compact.lean.gid"
    run("restore",[cli,"import-authoritative","Interop.lean",result,"--trusted","--sidecar",meta],restored)
    assert result.read_bytes() == decorated.read_bytes()
    run("restore-compact",[cli,"import-authoritative","Interop.lean",compact,
                          "--trusted","--compact","--sidecar",meta],restored)
    assert compact.read_bytes() != result.read_bytes()
    direct = work/"direct-original"
    direct.mkdir()
    run("direct-restored",[cli,"compile",result,direct/"Interop.olean","--trusted"],restored)
    subprocess.run([str(lean),str(plain_consumer)],cwd=direct,env=dict(env,LEAN_PATH=str(direct)),check=True)
    # A corrupt or foreign metadata file cannot silently capture new IDs,
    # and an adversarial same-source graph with valid ordinary guards is
    # rejected by the actual fresh Syntax comparison.
    def reject(tag,input_,sidecar,cwd,fragment,extra=()):
        out = work/f"rejected-{tag}.lean.gid"
        run(tag,[cli,"import-authoritative",input_,out,"--trusted","--sidecar",sidecar,*extra],cwd,fragment)
        assert not out.exists(),tag
    reject("forged","Interop.lean",forged,restored,"Complete syntax/source info changed")
    corrupt = work/"corrupt.progred-meta.gid"
    corrupt.write_bytes(b"not an authoritative graph")
    reject("corrupt","Interop.lean",corrupt,restored,"Sidecar rejected")
    foreign = work/"foreign"
    foreign.mkdir()
    (foreign/"Foreign.lean").write_bytes(original.read_bytes())
    foreign_gid = work/"foreign.lean.gid"
    foreign_meta = work/"foreign.progred-meta.gid"
    run("foreign-import",[cli,"import-authoritative","Foreign.lean",foreign_gid,"--trusted"],foreign)
    run("foreign-export",[cli,"export",foreign_gid,foreign/"Export.lean","--sidecar",foreign_meta],foreign)
    reject("foreign","Interop.lean",foreign_meta,restored,"Sidecar logical module differs")
    reject("filename",str(restored/"Interop.lean"),meta,restored,"Sidecar virtual source filename differs",
           ("--root",str(restored)))
    wrong = work/"wrong.lean.gid"
    run("wrong-suffix",[cli,"export",decorated,work/"wrong.lean","--sidecar",wrong],src,
        "Sidecar must end")
    assert not wrong.exists() and not (work/"wrong.lean").exists()
    run("not-trusted",[cli,"import-authoritative","Interop.lean",work/"untrusted.lean.gid","--sidecar",meta],
        restored,"requires --trusted")
    assert not (work/"untrusted.lean.gid").exists()
    run("existing",[cli,"import-authoritative","Interop.lean",result,"--trusted","--sidecar",meta],
        restored,"Output exists")
    assert result.read_bytes() == decorated.read_bytes()
    # Changed plain source is authoritative. Restore refuses, and ordinary
    # import without sidecar gives fully fresh IDs and the changed theorem.
    (restored/"Interop.lean").write_text("def interopValue : Nat := Nat.succ 8\n")
    reject("source-changed","Interop.lean",meta,restored,"Ordinary source bytes changed")
    fresh = work/"fresh.lean.gid"
    run("fresh",[cli,"import-authoritative","Interop.lean",fresh,"--trusted"],restored)
    run("verify-graphs",[lean,"--run",check,"verify",decorated,result,compact,fresh],restored)
    run("direct-fresh",[cli,"compile",fresh,work/"Interop.olean","--trusted"],restored)
    consumer = work/"Consumer.lean"
    consumer.write_text("import Interop\nexample : interopValue = 9 := rfl\n")
    downstream_env = dict(env,LEAN_PATH=str(work))
    subprocess.run([str(lean),str(consumer)],cwd=work,env=downstream_env,check=True)
    print("Verified strict explicit sidecar, unchanged ordinary source, exact graph/IDs/projection metadata, edited fresh capture, forged/corrupt/foreign/filename rejection and ordinary downstream direct compiler proof.")


if __name__ == "__main__":
    main()
