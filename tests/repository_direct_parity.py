#!/usr/bin/env python3
"""Ordinary Lake direct native compiler acceptance for all nonseed authorities.

Run in a disposable trusted checkout. Actual graph bytes are restored even
on failure. Ordinary source is exported only to private build work; no
normal generated .lean, new tracked graphs, or external source upload.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shlex
import subprocess
import time

root = Path(__file__).resolve().parents[1]
b = root / ".lake/build"
lib, exe, ir = b / "lib/lean", b / "bin", b / "ir"
p = argparse.ArgumentParser()
p.add_argument("--out", required=True, type=Path)
p.add_argument("--compiler-only", action="store_true", help="Early exact all-eight stock/direct compiler artifacts; full native gate runs separately")
args = p.parse_args()
out = args.out.resolve()
assert out.is_relative_to(b) and not out.exists()
out.mkdir(parents=True)
env = dict(os.environ, LEAN_PATH=str(lib))
authority = {g.name.removesuffix(".lean.gid"): g for g in sorted((root/"Progred").glob("*.lean.gid"))
             if g.name != "LeanBuildMain.lean.gid"}
assert len(authority)==8, authority
original = {m: g.read_bytes() for m,g in authority.items()}
seed = root/"Progred/LeanBuildMain.lean.gid"
seed_bytes = seed.read_bytes()
modules = tuple(authority)
targets = ["lake","build","gidStage1Verified",
           *[f"+Progred.{m}:olean" for m in modules],*[f"+Progred.{m}:c" for m in modules]]
if not args.compiler_only:
    targets += ["progred_lean","progred_play","repository_colors_probe","repository_scrub_probe",
        "repository_geometry_probe","native_source_workspace_check",
        *[f"+Progred.{m}:c.o.export" for m in modules]]
rows = []
def digest(f): return hashlib.sha256(f.read_bytes()).hexdigest()
def stamp(f): return digest(f),f.stat().st_mtime_ns
def run(label, cmd, cwd=root, environment=env, error=None):
    started = time.monotonic()
    q = subprocess.run(list(map(str,cmd)), cwd=cwd, env=environment,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (out/(label+".log")).write_bytes(q.stdout)
    text = q.stdout.decode("utf-8","replace")
    rows.append({"label":label,"seconds":round(time.monotonic()-started,3),"status":q.returncode})
    (out/"timings.json").write_text(json.dumps(rows,indent=2)+"\n")
    if error is None:
        assert q.returncode==0, (label,text)
        assert "Task.get called from a (sync := true) task" not in text, (label,text)
    else:
        assert q.returncode!=0 and error in text,(label,text)
    return text
def replay_command(trace):
    # Lake's process trace may prefix the executable with environment
    # assignments (e.g. MACOSX_DEPLOYMENT_TARGET=99.0 on Darwin).
    # Preserve these as an explicit child environment, not argv[0] and
    # never invoke a shell. Only leading KEY=value tokens are assignments.
    message = json.loads(trace.read_text())["log"][0]["message"]
    assert message.startswith(".> "), message
    cmd = shlex.split(message[3:])
    environment = env.copy()
    while cmd and re.match(r"^[A-Za-z_][A-Za-z0-9_]*=",cmd[0]):
        key,value = cmd.pop(0).split("=",1)
        environment[key] = value
    assert cmd, message
    return cmd,environment
def virtual(m): return b/"gid-source/Progred"/(m+".lean")
def snapshot(m): return b/"gid-direct-input/Progred"/(m+".lean.gid")
def canonical(m): return Path(str(snapshot(m))+".canonical")
def header(m): return Path(str(snapshot(m))+".header.json")
def receipt(m): return lib/"Progred"/(m+".trace.direct-seal")
def attempts(m): return Path(str(receipt(m))+".attempts")
def header_attempts(m): return Path(str(header(m))+".attempts")
def count(p): return len(p.read_text().splitlines())
def arts(m):
    return [lib/"Progred"/(m+".olean"),lib/"Progred"/(m+".ilean"),ir/"Progred"/(m+".c")]
def install(m, data):
    g=authority[m]
    tmp=g.with_suffix(".direct-general-tmp")
    with tmp.open("xb") as f:f.write(data)
    tmp.replace(g)
def normal_inputs():
    assert seed.read_bytes()==seed_bytes
    assert (b/"gid-source/Progred/LeanBuildMain.lean").read_bytes()==(b/"gid-stage1-verified/Progred/LeanBuildMain.lean").read_bytes()
    for m,g in authority.items():
        assert not g.with_suffix("").exists() and not virtual(m).exists(),m
        assert snapshot(m).read_bytes()==g.read_bytes(),m
        assert canonical(m).is_file() and receipt(m).is_file(),m

run("normal-all-eight",targets)
normal_inputs()
run("actual-stage1-direct-check",[exe/"gid_seed_export","--check-stage1-root",seed])
# Each independent ordinary stock compile uses the ACTUAL Lake setup of
# its normal direct module, with identical dependency artifacts/options.
# The direct repeat is a third explicitly validated route.
hashes={}; stock_objects={}; header_measurements={}
for m,g in authority.items():
    print("== parity",m,flush=True)
    logical=f"Progred.{m}"; setup=ir/"Progred"/(m+".setup.json")
    work=out/m
    ordinary=work/"stock"/"Progred"/(m+".lean")
    ordinary.parent.mkdir(parents=True)
    cli=work/(m+"-cli.lean")
    run("export-stage1-"+m,[exe/"gid_build_export",g,ordinary,logical])
    if not args.compiler_only:
        run("export-cli-"+m,[exe/"progred_lean","export",g,cli])
        assert ordinary.read_bytes()==cli.read_bytes()
    actual=arts(m)
    stock=[work/"stock"/(m+"."+ext) for ext in ("olean","ilean","c")]
    before=[stamp(f) for f in actual]
    run("ordinary-stock-"+m,["lean","-DElab.async=false",ordinary,"--setup",setup,
         "-o",stock[0],"-i",stock[1],"-c",stock[2]],cwd=work/"stock")
    assert all(a.read_bytes()==r.read_bytes() for a,r in zip(actual,stock)),m
    repeat=work/"repeat"
    run("direct-repeat-"+m,[exe/"gid_direct_compile","--compile",g,setup,virtual(m),
         repeat,logical,root,b,g])
    repeated=[repeat/"Progred"/(m+"."+ext) for ext in ("olean","ilean","c")]
    assert all(a.read_bytes()==r.read_bytes() for a,r in zip(actual,repeated)),m
    assert before==[stamp(f) for f in actual],m
    hashes[m]={"artifacts":[digest(f) for f in actual],"sourceBytes":len(ordinary.read_bytes())}
    if args.compiler_only:
        continue
    # Independently replay the ACTUAL native compiler command with the
    # stock-generated C (same module basename) and compare object bytes.
    obj=ir/"Progred"/(m+".c.o.export")
    obj_trace=Path(str(obj)+".trace")
    assert obj.is_file() and obj_trace.is_file(),m
    cc,cc_env=replay_command(obj_trace)
    stockobj=work/"stock"/obj.name
    assert cc.count(str(obj))==1 and cc.count(str(actual[2]))==1,cc
    run("ordinary-object-"+m,[str(stockobj) if x==str(obj) else str(stock[2]) if x==str(actual[2]) else x for x in cc],
        environment=cc_env)
    assert stockobj.read_bytes()==obj.read_bytes(),m
    stock_objects[obj]=stockobj
    hashes[m]["object"]=digest(obj)
    # Measure native raw validation and conservative canonical exactness
    # separately, not a second parser or a benchmark-only build fallback.
    samples=[]
    for i in range(3):
        text=run(f"header-measure-{m}-{i}",[exe/"gid_direct_compile","--measure-header",
            g,logical,root,b,g])
        samples.append(json.loads(text.strip().splitlines()[-1]))
    header_measurements[m]=samples
normal_inputs()
# Root spelling can differ from realPath on macOS (/var vs /private/var).
# Exercise that exact boundary on both hosts without accepting a symlink
# substituted inside a module path or build output parent.
alias = out/"package-root-alias"
alias.symlink_to(root, target_is_directory=True)
try:
    m = "OrbitCamera"
    alias_build = alias/".lake/build"
    alias_graph = alias/"Progred"/(m+".lean.gid")
    alias_virtual = alias_build/"gid-source/Progred"/(m+".lean")
    alias_setup = alias_build/"ir/Progred"/(m+".setup.json")
    alias_work = alias_build/out.relative_to(b)
    alias_repeat = alias_work/"alias-repeat"
    run("canonical-root-alias",[exe/"gid_direct_compile","--compile",alias_graph,alias_setup,
        alias_virtual,alias_repeat,"Progred."+m,alias,alias_build,alias_graph])
    assert all(a.read_bytes()==r.read_bytes() for a,r in zip(arts(m),
        [alias_repeat/"Progred"/(m+"."+ext) for ext in ("olean","ilean","c")]))
finally:
    alias.unlink()
if args.compiler_only:
    assert all(g.read_bytes()==original[m] for m,g in authority.items())
    (out/"verified.json").write_text(json.dumps({"compilerOnly":True,"modules":hashes},indent=2)+"\n")
    print("All eight normal direct GID compiler artifacts exactly match independent stock and direct-repeat oracles (native links and cache/edit/failure checks run in full gate).")
    raise SystemExit(0)
# Replay real native links with independently stock-compiled objects.
# Native probe output is deterministic; generated binaries are disposable.
# Same .olean/.ilean/C + object parity already covered all eight modules.
def linked_variant(name, suffix, probe):
    orig=exe/name
    rsp=Path(str(orig)+".rsp")
    trace=Path(str(orig)+".trace")
    link,link_env=replay_command(trace)
    contents=rsp.read_text()
    used=[]
    for old,new in stock_objects.items():
        assert contents.count(str(old))<=1
        if str(old) in contents:
            contents=contents.replace(str(old),str(new))
            used.append(old.name)
    assert used, name
    dest=out/(name+"-"+suffix)
    new_rsp=out/(dest.name+".rsp")
    new_rsp.write_text(contents)
    assert str(orig) in link and ("@"+str(rsp)) in link
    try:
        run("ordinary-linked-"+suffix,[str(dest) if x==str(orig) else "@"+str(new_rsp) if x=="@"+str(rsp) else x for x in link],
            environment=link_env)
        a=run("normal-probe-"+suffix,[orig,*probe])
        c=run("stock-probe-"+suffix,[dest,*probe])
        assert a==c,(name,suffix)
    finally:
        dest.unlink(missing_ok=True)
    return used
linked={}
for name,suffix,probe in [
    ("repository_colors_probe","palette",["original"]),
    ("repository_scrub_probe","scrub",["original"]),
    ("repository_geometry_probe","geometry",["original"]),
    ("native_source_workspace_check","reader",["--leanimport-linked-probe","72"]),
    ("native_source_workspace_check","authoring",["--authoring-linked-probe","original","gear: "])]:
    linked[suffix]=linked_variant(name,suffix,probe)
# Exact no-op plus all-eight formatting-only change in one normal Lake build.
# Header attempts grow as raw receipts are rebound; no artifact attempts or
# semantic artifacts (including C objects/linked consumer) should change.
all_arts=[f for m in modules for f in arts(m)]+list(stock_objects)
all_arts += [exe/n for n in ("progred_play","progred_lean","native_source_workspace_check",
              "repository_colors_probe","repository_scrub_probe","repository_geometry_probe")]
initial={f:stamp(f) for f in all_arts}
canon_before={m:stamp(canonical(m)) for m in modules}
compile_before={m:count(attempts(m)) for m in modules}
header_before={m:count(header_attempts(m)) for m in modules}
all_raw=[f for m in modules for f in (snapshot(m),canonical(m),header(m),receipt(m),
          attempts(m),header_attempts(m),Path(str(header(m))+".seal"))]
raw_before={f:stamp(f) for f in all_raw}
run("normal-noop",targets)
run("normal-no-build",["lake","build","--no-build",*targets[2:]])
assert all(stamp(f)==v for f,v in {**initial,**raw_before}.items())
try:
    for m in modules:install(m,original[m]+b"\n")
    run("all-eight-format-only",targets)
    normal_inputs()
    assert all(stamp(f)==v for f,v in initial.items())
    assert all(stamp(canonical(m))==canon_before[m] and
        count(attempts(m))==compile_before[m] and
        count(header_attempts(m))==header_before[m]+1 for m in modules)
finally:
    for m in modules:install(m,original[m])
    run("all-eight-format-restore",targets)
normal_inputs()
assert all(stamp(f)==v for f,v in initial.items())
# Existing canonical binderless encoding has different transport from
# the checked saved selective aliases; exact graph identity is unchanged.
m="Completion"
try:
    alternate=canonical(m).read_bytes()
    assert alternate!=original[m]
    install(m,alternate)
    run("existing-alias-normalization",targets)
    normal_inputs()
    assert all(stamp(f)==v for f,v in initial.items())
    assert stamp(canonical(m))==canon_before[m]
finally:
    install(m,original[m]);run("restore-alias-transport",targets)
# Generalized path/name/symlink/twin failures, not merely Colors' special
# fixture. Do not run against a user checkout.
m="OrbitCamera";g=authority[m]
run("wrong-module-root",[exe/"gid_direct_compile","--measure-header",g,
    "Progred.Scrub",root,b,g],error="canonical GID module authority")
try:
    install(m,original["Scrub"])
    run("wrong-logical-module",targets,error="logical module does not match Lake target")
finally:
    install(m,original[m]);run("restore-wrong-logical",targets)
try:
    twin=g.with_suffix("")
    twin.symlink_to(out/"absent-twin.lean")
    run("dangling-text-twin",targets,error="Competing .lean and .lean.gid")
finally:
    twin.unlink(missing_ok=True)
try:
    g.unlink()
    dest=out/"OrbitCamera.authority-copy.lean.gid"
    dest.write_bytes(original[m]);g.symlink_to(dest)
    run("symlink-authority",targets,error="canonical GID module authority")
finally:
    g.unlink(missing_ok=True);install(m,original[m]);run("restore-symlink",targets)
normal_inputs()
# A protected bootstrap text dependency must not acquire a GID edge before
# the driver/seed are fetched. This disposable malformed marker is never
# added to the repo and cannot execute.
protected=root/"Progred/LeanAuthoritative.lean.gid"
protected_text=protected.with_suffix("")
backup=out/"LeanAuthoritative.text-backup"
assert not protected.exists() and protected_text.is_file() and not backup.exists()
protected_text.replace(backup)
try:
    protected.write_bytes(b"invalid bootstrap dependency marker")
    before={m:count(attempts(m)) for m in modules}
    run("bootstrap-closure-guard",targets,error="bootstrap dependency")
    assert all(count(attempts(m))==before[m] for m in modules)
finally:
    protected.unlink(missing_ok=True)
    backup.replace(protected_text)
    run("restore-bootstrap-closure",targets)
# Beyond the existing Colors corruption/race suite: small OrbitCamera
# and actual large Completion, independent simultaneous invalidations.
probe_mods=("OrbitCamera","Completion")
for m in probe_mods:
    before={f:stamp(f) for f in arts(m)}
    canonical(m).write_bytes(b"invalid canonical")
    run("repair-canonical-"+m,targets)
    assert all(stamp(f)==v for f,v in before.items()),m
    snapshot(m).write_bytes(b"invalid raw snapshot")
    run("repair-snapshot-"+m,targets)
    assert all(stamp(f)==v for f,v in before.items()),m
    assert snapshot(m).read_bytes()==original[m]
for threads in (1,2,4):
    before={m:count(attempts(m)) for m in modules}
    for m in probe_mods:receipt(m).unlink()
    run(f"parallel-repair-{threads}",targets,environment=dict(env,LEAN_NUM_THREADS=str(threads)))
    assert all(count(attempts(m))==before[m]+(m in probe_mods) for m in modules)
    assert all([digest(f) for f in arts(m)]==hashes[m]["artifacts"] for m in modules)
normal_inputs()
assert all(g.read_bytes()==original[m] for m,g in authority.items())
(out/"verified.json").write_text(json.dumps({"verified":True,"modules":hashes,
    "headerMeasurements":header_measurements,"linkedProbes":linked},indent=2)+"\n")
print("All eight normal direct GID authorities: exact independent stock/direct/native artifacts, linked behavior, canonical format-only, guarded paths/closure and parallel repair passed.")
