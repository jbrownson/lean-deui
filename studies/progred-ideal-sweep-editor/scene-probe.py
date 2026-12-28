#!/usr/bin/env python3
"""Actual native WebMain scene, no synthetic editor mock."""
from pathlib import Path
from hashlib import sha256
import json,subprocess,sys,time,signal
if len(sys.argv) not in (3,4) or (len(sys.argv)==4 and sys.argv[3]!="--legacy-fixture"):
    raise SystemExit("Usage: scene-probe.py EDITOR_ROOT OUTPUT_DIR [--legacy-fixture]")
legacy=sys.argv[3:]==["--legacy-fixture"]
root=Path(sys.argv[1]).resolve();out=Path(sys.argv[2]).resolve()
out.mkdir(exist_ok=True)
res=96 if legacy else 256
expected=('9c5ee6bf9c5b596487928bdee823a0dcfd7214918bdc6c773b018800b6e07623' if legacy
          else sha256((out/f'default-{res}.rgba').read_bytes()).hexdigest())
def alarm(*_):raise TimeoutError('Native editor scene did not settle')
signal.signal(signal.SIGALRM,alarm);signal.alarm(240)
with (out/'native-editor-stderr.log').open('w') as log:
    p=subprocess.Popen([str(root/'.lake/build/bin/progred_web'),'examples/fidget-cube-ideal.gid'],
      cwd=root,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=log,text=True,bufsize=1)
    try:
        def recv():
            while True:
                line=p.stdout.readline()
                if not line:raise RuntimeError('Editor exited before response')
                if line.startswith('@@PROGRED@@'):
                    r=json.loads(line[11:])
                    assert 'error' not in r,r
                    return r
        def call(q):
            p.stdin.write(json.dumps(q)+'\n');p.stdin.flush();return recv()
        begin=time.monotonic();first=recv()
        assert 'packet' in first
        response=call({'op':'events','words':[3,9,1440,1900]})
        polls=0
        while response.get('busy'):
            time.sleep(.06);polls+=1
            response=call({'op':'events','words':[]})
        frame=call({'op':'resetScene','snapshot':True,'words':[]})
        assert not frame.get('busy') and not frame.get('dirty')
        scene=frame['snapshot'];rasters=[];texts=[]
        def walk(v):
            if not isinstance(v,list):return
            if v and v[0]=='raster':
                assert len(v)==8
                b=bytes.fromhex(v[7]);assert len(b)==v[5]*v[6]*4
                rasters.append({'columns':v[5],'rows':v[6],'sha256':sha256(b).hexdigest()})
            elif v and v[0]=='text':texts.append(v[-1])
            else:
                for a in v:walk(a)
        walk(scene)
        assert any(r['columns']==res and r['rows']==res and r['sha256']==expected for r in rasters),rasters
        ideal_heading='CAD · IDEAL KNURLED SURFACE (SPHERICAL SWEEPS)'
        sampled_heading='CAD/CAM · SAMPLED SIX-FACE STOCK' if legacy else 'Sampled six-face stock'
        visibility={'ideal': ideal_heading in texts, 'sampled': sampled_heading in texts}
        assert all(visibility.values()),(visibility,texts)
        exported=call({'op':'export'})
        assert not exported['dirty'] and 'ideal knurled surface preview' in exported['document']
        assert 'machined cube preview' in exported['document']
        assert ideal_heading in exported['document']
        assert sampled_heading in exported['document']
        (out/'native-editor-scene.json').write_text(json.dumps(frame))
        (out/'native-editor-export.gid').write_text(exported['document'])
        evidence={'verified':True,'polls':polls,'seconds':time.monotonic()-begin,'rasters':rasters,
                  'idealSha':expected,'sceneLabelVisibility':visibility,'legacyFixture':legacy}
        (out/'native-editor-verified.json').write_text(json.dumps(evidence,indent=2))
        print(json.dumps(evidence,indent=2))
    finally:
        p.stdin.close()
        try:p.wait(timeout=10)
        except subprocess.TimeoutExpired:p.terminate();p.wait(timeout=10)
signal.alarm(0)
