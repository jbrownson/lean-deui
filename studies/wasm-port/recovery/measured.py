#!/usr/bin/env python3
import os,sys,time,subprocess,json,resource
from pathlib import Path
start=time.monotonic();p=subprocess.Popen(sys.argv[1:]);peak=0;peak_one=0;minavail=1<<60
while p.poll() is None:
 entries={}
 for f in Path('/proc').iterdir():
  if not f.name.isdigit():continue
  try:
   d={}
   for l in (f/'status').read_text().splitlines():
    k,_,v=l.partition(':')
    if k in ('PPid','VmRSS'):d[k]=int(v.split()[0])
   entries[int(f.name)]=(d.get('PPid',0),d.get('VmRSS',0))
  except (OSError,ValueError):pass
 seen={p.pid}
 while True:
  extra={pid for pid,(parent,rss) in entries.items() if parent in seen}
  if extra<=seen:break
  seen|=extra
 rss=[entries.get(pid,(0,0))[1] for pid in seen]
 peak=max(peak,sum(rss));peak_one=max(peak_one,max(rss,default=0))
 try:
  avail=next(int(l.split()[1]) for l in Path('/proc/meminfo').read_text().splitlines() if l.startswith('MemAvailable:'));minavail=min(minavail,avail)
 except Exception:pass
 time.sleep(0.25)
metrics={'elapsed_s':round(time.monotonic()-start,3),'exit':p.returncode,'peak_aggregate_RSS_MiB':round(peak/1024,2), 'peak_single_RSS_MiB':round(max(peak_one,resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)/1024,2),'minimum_system_available_MiB':round(minavail/1024,2),'cpu_affinity':sorted(os.sched_getaffinity(0))}
print(json.dumps(metrics),flush=True)
sys.exit(p.returncode)
