#!/usr/bin/env python3
"""Branch-only CI routing; preserve original exact path selections.
No default-branch workflow_dispatch/workflow_run dependency.
"""
from pathlib import Path
import json,os,re,subprocess,sys

root=Path(__file__).resolve().parent.parent.parent
os.chdir(root)
group=sys.argv[1]
assert group in ('production','studies')
config=json.loads((Path('studies/ci-routing')/(group+'.json')).read_text())
jobs=config['jobs'];assert jobs and all(re.fullmatch(r'[a-z_]+',j) for j in jobs)
event=json.loads(Path(os.environ['GITHUB_EVENT_PATH']).read_text())
assert event.get('ref')=='refs/heads/dot/complete-progred'
after=event.get('after');before=event.get('before')
assert isinstance(after,str) and re.fullmatch(r'[0-9a-f]{40}',after)
assert subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()==after

def match(path,pattern):
    if pattern.endswith('/**'):
        prefix=pattern[:-2]
        assert not any(c in prefix for c in '*?[]')
        return path.startswith(prefix)
    assert not any(c in pattern for c in '*?[]'),('Unsupported route glob',pattern)
    return path==pattern

def selected_by(path,patterns):
    selected=False
    for spec in patterns:
        neg=spec.startswith('!')
        if match(path,spec[1:] if neg else spec):selected=not neg
    return selected

# Force pushes/initial pushes/missing history cannot silently bypass a gate.
# --no-renames ensures both deleted old and added new paths are considered.
if not isinstance(before,str) or not re.fullmatch(r'[0-9a-f]{40}',before) or before=='0'*40:
    changed=None
else:
    r=subprocess.run(['git','diff','--name-only','--no-renames','-z',before,after],
                     stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    try:changed=r.stdout.decode('utf-8').split('\0') if r.returncode==0 else None
    except UnicodeDecodeError:changed=None
    if changed is not None:changed=[p for p in changed if p]

# Suppress only the precisely known trigger-only migration, never a real
# workflow-body or study source change. This avoids relaunching old failed
# studies simply because they were made reusable in the migration push.
ignored=[]
migration=config.get('ignoreExactTriggerMigration',{})
def blob(rev,path):
    r=subprocess.run(['git','rev-parse',rev+':'+path],stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
    return r.stdout.strip() if r.returncode==0 else None
if changed is not None:
    for path,expected in migration.items():
        if path not in changed:continue
        if blob(before,path)==expected['beforeBlob'] and blob(after,path)==expected['afterBlob']:
            ignored.append(path)
    # The first addition of routing infrastructure itself is not a source
    # or study result. Suppress it ONLY alongside all exact child trigger
    # migrations. A real child edit or later coordinator edit is routed.
    if migration and set(migration)<=set(ignored):
        for path in config['forceAll']:
            if path in changed and blob(before,path) is None and blob(after,path) is not None:
                ignored.append(path)
    changed=[p for p in changed if p not in ignored]
force_all=changed is None or any(p in config['forceAll'] for p in (changed or []))
if force_all:
    selected=set(jobs);reason='missing/initial history or changed CI routing: run all group gates'
else:
    selected={name for name,patterns in jobs.items() if any(selected_by(p,patterns) for p in changed)}
    reason='native product HEAD / pinned browser compatibility path triggers' if group=='production' else 'original exact path triggers'
marker=config.get('marker')
if marker and changed is not None and marker in changed:
    data=json.loads(Path(marker).read_text())
    assert isinstance(data.get('nonce'),str) and 0<len(data['nonce'])<=128
    requested=data.get('jobs')
    assert isinstance(requested,list) and len(requested)==len(set(requested)) and set(requested)<=set(jobs)
    selected.update(requested)
    reason+=' + explicit marker requests'
preflight=group=='production' and len(selected & {'native_cam','authoritative'})>1
summary={'group':group,'selected':sorted(selected),'preflight':preflight,'reason':reason,
         'ignoredExactTriggerMigration':ignored}
print(json.dumps(summary,indent=2),flush=True)
if not selected:print('No relevant changed paths; no gates run or tests claimed.',flush=True)
with open(os.environ['GITHUB_OUTPUT'],'a') as f:
    for j in jobs:f.write(j+'='+('true' if j in selected else 'false')+'\n')
    f.write('preflight='+('true' if preflight else 'false')+'\n')
    f.write('selected='+json.dumps(sorted(selected),separators=(',',':'))+'\n')
if os.environ.get('GITHUB_STEP_SUMMARY'):
    with open(os.environ['GITHUB_STEP_SUMMARY'],'a') as f:
        f.write('## Selected '+group+' gates\n\n')
        f.write((', '.join(sorted(selected)) if selected else 'None (no test result claimed).')+'\n\n'+reason+'\n')
