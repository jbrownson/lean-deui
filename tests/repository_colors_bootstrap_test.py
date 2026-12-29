#!/usr/bin/env python3
"""Actual third-authority palette: native edit from full source UI test,
direct normal artifacts, explicit export parity, context-token failure, linked native
screen background and incremental restoration. Disposable checkout only."""
from pathlib import Path
import argparse,hashlib,json,os,shutil,subprocess,tempfile,time
root=Path(__file__).resolve().parents[1]
os.chdir(root)
ap=argparse.ArgumentParser()
ap.add_argument('--edited-gid',required=True,type=Path)
ap.add_argument('--invalid-boundary',required=True,type=Path)
ap.add_argument('--out',required=True,type=Path)
a=ap.parse_args()
out=a.out.resolve();out.mkdir(parents=True,exist_ok=False)
b=root/'.lake/build';exe=b/'bin';lib=b/'lib/lean'
src=root/'Progred/Colors.lean.gid'
old=src.read_bytes()
edited=a.edited_gid.resolve().read_bytes()
twin=src.with_suffix('')
assert old!=edited and not twin.exists()
other={p:p.read_bytes() for p in [root/'Progred/Scrub.lean.gid',root/'Progred/Completion.lean.gid']}
rows=[]
def run(label,cmd,error=None,env=None):
 print('==',label,flush=True)
 t=time.monotonic()
 p=subprocess.run(list(map(str,cmd)),env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 log=p.stdout.decode('utf-8','replace');(out/f'{label}.log').write_text(log)
 rows.append({'stage':label,'seconds':time.monotonic()-t,'status':p.returncode})
 if error: assert p.returncode!=0 and error in log,log
 else: assert p.returncode==0,log
 return log
def stamp(p):
 return hashlib.sha256(p.read_bytes()).hexdigest(),p.stat().st_mtime_ns
def install(data):
 tmp=src.with_suffix('.study-tmp');tmp.write_bytes(data);tmp.replace(src)
targets=['lake','build','repository_colors_probe','+Progred.Form:olean','+Progred.CAD:olean']
generated=b/'gid-source/Progred/Colors.lean'
snapshot=b/'gid-direct-input/Progred/Colors.lean.gid'
header=Path(str(snapshot)+'.header.json')
header_seal=Path(str(header)+'.seal')
header_attempts=Path(str(header)+'.attempts')
receipt=lib/'Progred/Colors.trace.direct-seal'
attempts=Path(str(receipt)+'.attempts')
def explicit_source(label):
 # Stage1 is already verified by normal build. Export to isolated work
 # using both native tools and compare, never the virtual build label.
 with tempfile.TemporaryDirectory(dir=b,prefix='colors-explicit-export-') as directory:
  first=Path(directory)/'stage1.lean'
  second=Path(directory)/'cli.lean'
  run(label+'-stage1-export',[exe/'gid_build_export',src,first,'Progred.Colors'])
  run(label+'-cli-export',[exe/'progred_lean','export',src,second])
  result=first.read_bytes()
  assert result==second.read_bytes()
 assert not generated.exists() and not twin.exists()
 return result
run('initial',targets)
assert snapshot.read_bytes()==old
base_source=explicit_source('original')
assert base_source.count(b'0xFCFBF8')==1
probe=exe/'repository_colors_probe'
orig=json.loads(run('original',[probe,'original']))
assert orig[-1]==0xFCFBF8
paths={n:b/p for n,p in {
 'colors':'lib/lean/Progred/Colors.olean','C':'ir/Progred/Colors.c',
 'object':'ir/Progred/Colors.c.o.export','native':'bin/repository_colors_probe',
 'importer':'lib/lean/Progred/Form.olean','unrelated':'lib/lean/Progred/CAD.olean',
 'ilean':'lib/lean/Progred/Colors.ilean'}.items()}
paths.update(snapshot=snapshot,header=header,header_seal=header_seal,
             receipt=receipt,attempts=attempts,header_attempts=header_attempts)
baseline={n:stamp(p) for n,p in paths.items()}
run('no-op',targets)
assert all(stamp(p)==baseline[n] for n,p in paths.items())
env=dict(os.environ,LEAN_PATH=str(lib))
# Context merging: genuine source-backed numeric atom can lex differently
# in its actual context. The stock build exporter must independently
# reject this, not rely solely on a later ordinary parser.
bad=a.invalid_boundary.resolve()
bad_out=out/'InvalidBoundary.lean'
run('context-boundary-build-export',[exe/'gid_build_export',bad,bad_out,'examples.NumericMath'],
    error='lexical boundary')
assert not bad_out.exists()
try:
 install(old+b'\n')
 run('format-only',targets)
 assert all(stamp(paths[n])==baseline[n] for n in ('object','native','importer','unrelated'))
 assert all(stamp(paths[n])==baseline[n] for n in ('colors','ilean','C','attempts'))
 assert explicit_source('format')==base_source
 assert snapshot.read_bytes()==old+b'\n'
 install(edited)
 run('actual-graph-edit',targets)
 assert explicit_source('edited')==base_source.replace(b'0xFCFBF8',b'0X00A0B0')
 assert snapshot.read_bytes()==edited
 for n in ['colors','C','object','native','snapshot']:assert stamp(paths[n])[0]!=baseline[n][0],n
 assert stamp(paths['importer'])[1]!=baseline['importer'][1]
 assert stamp(paths['unrelated'])==baseline['unrelated']
 new=json.loads(run('edited',[probe,'edited']))
 assert new[:-1]==orig[:-1] and new[-1]==0x00A0B0
 consumer=out/'PaletteConsumer.lean'
 consumer.write_text('import Progred.Colors\nexample : Progred.Editor.paper = 0x00A0B0 := rfl\n#guard Progred.Editor.color .ink == 0x252F2C\n')
 run('ordinary-downstream',['lean',consumer],env=env)
 direct=out/'direct-artifacts'
 shutil.copytree(lib,direct,symlinks=True)
 try:
  for p in (direct/'Progred').glob('Colors.*'):p.unlink()
  run('direct-compiled',[exe/'progred_lean','compile',src,direct/'Progred/Colors.olean','--trusted'])
  run('direct-downstream',['lean',consumer],env=dict(os.environ,LEAN_PATH=str(direct)))
 finally:shutil.rmtree(direct)
 try:
  twin.write_bytes(base_source)
  run('competing-authority',targets,error='Competing .lean and .lean.gid')
 finally:twin.unlink(missing_ok=True)
 install(b'invalid GID')
 run('malformed-authority',targets,error='gid-direct-header')
 assert not generated.exists()
finally:
 install(old)
 run('restored-build',targets)
 assert explicit_source('restored')==base_source
 assert snapshot.read_bytes()==old
 assert json.loads(run('native-restored',[probe,'original']))==orig
 assert src.read_bytes()==old and not twin.exists()
 assert all(p.read_bytes()==data for p,data in other.items())
(out/'verified.json').write_text(json.dumps({'verified':True,'graph_bytes':len(old),'source_bytes':len(base_source),'identity_sha256':hashlib.sha256(old).hexdigest(),'original_wire':orig,'edited_wire':new,'stages':rows},indent=2)+'\n')
print('Real third-authority palette: exact GID → native paper wire edit/restore, stock/direct proofs, contextual lexical rejection, incremental and existing authority identity controls passed.')
