#!/usr/bin/env python3
"""Pin the exact browser text core/TTF bytes paired with the AOT executable."""
from pathlib import Path
import hashlib,json,shutil
root=Path(__file__).resolve().parent.parent
source=root.parent/'browser-text'
dest=root/'browser-spike/browser-text-core.js'
shutil.copyfile(source/'core.js',dest)
def item(f,path):
    b=f.read_bytes();return {'path':path,'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
m={'format':1,'textBackend':'browser',
   'core':item(dest,'/browser-spike/browser-text-core.js'),
   'library':item(source/'library.js','studies/browser-text/library.js'),
   'bridge':item(source/'lean-bridge.c','studies/browser-text/lean-bridge.c'),
   'fonts':[item(root/'project/assets'/n,'/project/assets/'+n) for n in ('NotoSans-Regular.ttf','NotoSansMono-Regular.ttf')]}
(root/'aot-spike/app/browser-text.json').write_text(json.dumps(m,sort_keys=True,indent=2)+'\n')
print(json.dumps(m))
