#!/usr/bin/env python3
"""Actual native direct Colors versus explicit independent stock frontend.
Run after ordinary build in a disposable checkout. All compiler files stay in
an ignored build-directory subfolder, not the virtual normal source path.
"""
from pathlib import Path
import argparse, hashlib, json, os, subprocess

root=Path(__file__).resolve().parents[1]
p=argparse.ArgumentParser()
p.add_argument('--out',required=True,type=Path)
a=p.parse_args()
out=a.out.resolve()
b=root/'.lake/build'
assert out.is_relative_to(b) and not out.exists()
out.mkdir(parents=True)
lib=b/'lib/lean'
exe=b/'bin'
graph=root/'Progred/Colors.lean.gid'
virtual=b/'gid-source/Progred/Colors.lean'
setup=b/'ir/Progred/Colors.setup.json'
env=dict(os.environ,LEAN_PATH=str(lib))
def run(cmd,cwd=root):
    subprocess.run(list(map(str,cmd)),check=True,cwd=cwd,env=env)
def unchanged():
    assert not graph.with_suffix('').exists() and not virtual.exists()
    assert hashlib.sha256(graph.read_bytes()).hexdigest()==graph_hash
graph_hash=hashlib.sha256(graph.read_bytes()).hexdigest()
unchanged()
# Actual staged root checked independently before invoking the exporter.
run(['lake','build','gidStage1Verified','+Progred.Colors:olean','+Progred.Colors:c','progred_lean'])
assert (b/'gid-source/Progred/LeanBuildMain.lean').read_bytes()==(b/'gid-stage1-verified/Progred/LeanBuildMain.lean').read_bytes()
run([exe/'gid_seed_export','--check-stage1-root',root/'Progred/LeanBuildMain.lean.gid'])
unchanged()
stockroot=out/'ordinary'
ordinary=stockroot/'Progred/Colors.lean'
ordinary.parent.mkdir(parents=True)
cli=out/'Colors-cli.lean'
run([exe/'gid_build_export',graph,ordinary,'Progred.Colors'])
run([exe/'progred_lean','export',graph,cli])
assert ordinary.read_bytes()==cli.read_bytes()
actual=[lib/'Progred/Colors.olean',lib/'Progred/Colors.ilean',b/'ir/Progred/Colors.c']
stock=[stockroot/'Colors.olean',stockroot/'Colors.ilean',stockroot/'Colors.c']
before=[(f.stat().st_mtime_ns,hashlib.sha256(f.read_bytes()).hexdigest()) for f in actual]
run(['lean','-DElab.async=false',ordinary,'--setup',setup,
     '-o',stock[0],'-i',stock[1],'-c',stock[2]],cwd=stockroot)
# Exact fresh ordinary-text frontend artifacts vs ordinary normal direct
# build. Neither path uses a cached stock artifact as compiler input.
for f,g in zip(actual,stock):
    assert f.read_bytes()==g.read_bytes(), ('direct vs independently compiled ordinary text',f,g)
    print(f.name, before[actual.index(f)][1])
run([exe/'gid_direct_compile','--compile',graph,setup,virtual,out/'direct',graph])
repeat=[out/'direct/Progred/Colors.olean',out/'direct/Progred/Colors.ilean',out/'direct/Colors.c']
assert all(a.read_bytes()==r.read_bytes() for a,r in zip(actual,repeat))
assert before==[(f.stat().st_mtime_ns,hashlib.sha256(f.read_bytes()).hexdigest()) for f in actual]
unchanged()
print('Exact independent stock and direct normal native .olean/.ilean/C parity, explicit source exports, no normal generated text.')
