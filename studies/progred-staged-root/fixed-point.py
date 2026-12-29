"""Independent stock compiler artifacts and native links from actual stage0
and Stage1 re-exported sources of same logical module. No tracked source."""
from pathlib import Path
import argparse,os,json,hashlib,shlex,subprocess,shutil
p=argparse.ArgumentParser();p.add_argument('--out',required=True,type=Path)
o=p.parse_args().out.resolve();o.mkdir(parents=True,exist_ok=False)
root=Path(__file__).resolve().parents[2];os.chdir(root)
b=root/'.lake/build';env=dict(os.environ,LEAN_PATH=str(b/'lib/lean'))
oldobj=b/'ir/Progred/LeanBuildMain.c.o.export';oldc=b/'ir/Progred/LeanBuildMain.c'
setup=b/'ir/Progred/LeanBuildMain.setup.json'
seed=b/'gid-source/Progred/LeanBuildMain.lean'
verified=b/'gid-stage1-verified/Progred/LeanBuildMain.lean'
assert seed.read_bytes()==verified.read_bytes()
assert not (b/'gid-source/Progred/Colors.lean').exists()
reference=o/'Colors-stage1-reference.lean'
cli_reference=o/'Colors-cli-reference.lean'
subprocess.run([str(b/'bin/gid_build_export'),'Progred/Colors.lean.gid',str(reference),'Progred.Colors'],check=True,env=env)
subprocess.run([str(b/'bin/progred_lean'),'export','Progred/Colors.lean.gid',str(cli_reference)],check=True,env=env)
assert reference.read_bytes()==cli_reference.read_bytes()
scrub_reference=o/'Scrub-cli-reference.lean'
subprocess.run([str(b/'bin/progred_lean'),'export','Progred/Scrub.lean.gid',str(scrub_reference)],check=True,env=env)
assert not (b/'gid-source/Progred/Scrub.lean').exists()
cc=shlex.split(json.loads(Path(str(oldobj)+'.trace').read_text())['log'][0]['message'][3:])
exe=b/'bin/gid_build_export';rsp=Path(str(exe)+'.rsp')
link=shlex.split(json.loads(Path(str(exe)+'.trace').read_text())['log'][0]['message'][3:])
objects={};artifacts={}
for stage,src in [('seed',seed),('verified',verified)]:
 d=o/stage;d.mkdir()
 a={ext:d/f'LeanBuildMain.{ext}' for ext in ('olean','ilean','c')}
 subprocess.run(['lean','-DElab.async=false',str(src),'--setup',str(setup),'-o',str(a['olean']),
                 '-i',str(a['ilean']),'-c',str(a['c'])],env=env,check=True)
 artifacts[stage]={ext:hashlib.sha256(f.read_bytes()).hexdigest() for ext,f in a.items()}
 obj=d/'LeanBuildMain.c.o.export'
 subprocess.run([str(obj) if x==str(oldobj) else str(a['c']) if x==str(oldc) else x for x in cc],check=True)
 objects[stage]=hashlib.sha256(obj.read_bytes()).hexdigest()
 assert rsp.read_text().count(str(oldobj))==1
 rr=d/'exporter.rsp';rr.write_text(rsp.read_text().replace(str(oldobj),str(obj)))
 variant=d/'exporter'
 subprocess.run([str(variant) if x==str(exe) else '@'+str(rr) if x=='@'+str(rsp) else x for x in link],check=True)
 try:
  for mod in ('LeanBuildMain','Colors','Scrub'):
   dest=d/(mod+'.review.lean')
   subprocess.run([str(variant),f'Progred/{mod}.lean.gid',str(dest),f'Progred.{mod}'],check=True)
   expected={'Colors':reference,'Scrub':scrub_reference,'LeanBuildMain':seed}[mod]
   assert dest.read_bytes()==expected.read_bytes()
   assert not (b/'gid-source/Progred/Colors.lean').exists()
 finally:variant.unlink(missing_ok=True)
assert artifacts['seed']==artifacts['verified'],artifacts
assert objects['seed']==objects['verified'],objects
r={'verified':True,'artifact_sha256':artifacts,'native_object_sha256':objects,
   'exact_independent_link_exports':['LeanBuildMain','Colors','Scrub']}
(o/'fixed-point.json').write_text(json.dumps(r,indent=2)+'\n');print(r)
