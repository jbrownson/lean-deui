#!/usr/bin/env python3
"""Apply only exact audited transforms in a disposable pinned native checkout."""
from pathlib import Path
import json,shutil,subprocess,sys
study=Path(__file__).resolve().parent
repo=Path(sys.argv[1]).resolve(); target=Path(sys.argv[2]).resolve()
pin='ebc7919aa323654d0457a3b6935b6545aa900dd1'
def git_file(name):return subprocess.check_output(['git','-C',str(repo),'show',pin+':'+name])
def original(name):
    p=target/name;b=p.read_bytes()
    assert b==git_file(name),('Wrong pinned source',name)
    return b.decode('utf-8')
def apply(s,old,new,name):
    assert s.count(old)==1,('Nonunique source anchor',name)
    return s.replace(old,new,1)
texts={}
for t in json.loads((study/'transforms.json').read_text()):
    name=t['file']
    if name not in texts:texts[name]=original(name)
    texts[name]=apply(texts[name],t['old'],t['next'],name)
for name,s in texts.items():(target/name).write_text(s)
fixture=original('examples/fidget-cube.gid')
for t in json.loads((study/'fixture-transforms.json').read_text()):
    fixture=apply(fixture,t['old'],t['next'],'examples/fidget-cube-ideal.gid')
new=target/'examples/fidget-cube-ideal.gid'
assert not new.exists()
new.write_text(fixture)
for source,dest in [('IdealSweep.lean','Progred/IdealSweep.lean'),('IdealField.lean','Progred/IdealField.lean'),
                    ('IdealSweepChecks.lean','Spike/IdealSweepChecks.lean')]:
    p=target/dest;assert not p.exists();shutil.copyfile(study/source,p)
assert (target/'examples/fidget-cube.gid').read_bytes()==git_file('examples/fidget-cube.gid')
lake=target/'lakefile.lean';assert lake.read_bytes()==git_file('lakefile.lean')
with lake.open('a') as f:f.write('\nlean_exe ideal_sweep_check where\n  root := `Spike.IdealSweepChecks\n  supportInterpreter := true\n')
print('Exact pinned native ideal sweep overlay applied; original fixture retained.')
