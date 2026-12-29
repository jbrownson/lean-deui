#!/usr/bin/env python3
"""Independent strict local-import/compiled C and olean role check."""
import argparse
import json
import re
from pathlib import Path

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--base',required=True,type=Path)
    p.add_argument('--compiled',action='store_true')
    a=p.parse_args()
    root=a.base.resolve()
    project=root/'project'
    manifest=json.loads((root/'native-core-source-manifest.json').read_text())
    profile=manifest['profile']
    roots=profile['runtimeTargets']
    if roots!=['Progred.WasmExecutable','Progred.Prelude']:
        raise SystemExit('Unexpected actual runtime roots')
    declared=set(manifest['runtimeModules'])
    native_only={f['module'] for f in manifest['nativeProofOnlySources']}
    if declared&native_only or native_only!=set(profile['nativeProofOnlyModules']):
        raise SystemExit('Native-only proof enters runtime role manifest')
    source={'.'.join(f.relative_to(project).with_suffix('').parts):f for f in project.rglob('*.lean')}
    if set(source)!=declared:
        raise SystemExit('Staged Lean sources differ from exact runtime role manifest')
    seen=set()
    def visit(m):
        if m in seen:return
        if m not in source:
            if m.startswith(('Progred.','Deui.','Embedded.')):
                raise SystemExit('Unstaged local runtime import: '+m)
            return
        seen.add(m)
        for line in source[m].read_text().splitlines():
            x=re.match(r'^(?:(?:public|private|meta)\s+)*import\s+(.+)$',line)
            if not x:continue
            for dep in x[1].split():
                if dep=='all':continue
                if not re.fullmatch(r'[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*',dep):break
                visit(dep)
    for m in roots:visit(m)
    if seen!=declared:
        raise SystemExit('Actual staged runtime import closure differs from role manifest: '+str(sorted(seen^declared)))
    if a.compiled:
        c=json.loads((project/'ci-closure.json').read_text())
        if c['targets']!=roots or set(c['modules'])!=seen or set(c['fingerprints'])!=seen:
            raise SystemExit('Lean32 built closure differs from runtime import role manifest')
        oleans={'.'.join(f.relative_to(project/'out').with_suffix('').parts):f
               for f in (project/'out').rglob('*.olean')}
        generated={f.stem:f for f in (root/'aot-spike/generated').glob('*.c')}
        if set(oleans)!=seen or set(generated)!=seen or not all(
                f.is_file() and f.stat().st_size for f in [*oleans.values(),*generated.values()]):
            raise SystemExit('Compiled C/olean output inventory differs from runtime import closure')
    print('Verified actual runtime import closure:',len(seen),'modules; native-only proof role:',len(native_only),
          'modules; compiled C/olean inventory verified:',a.compiled)
if __name__=='__main__':main()
