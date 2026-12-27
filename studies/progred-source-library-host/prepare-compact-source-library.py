#!/usr/bin/env python3
"""Repack independently native-verified implementation snapshots, no compiler-artifact claim."""
import argparse,hashlib,json,subprocess
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument("--repo",type=Path,required=True);p.add_argument("--pretty",type=Path,required=True);p.add_argument("--out",type=Path,required=True);p.add_argument("--evidence",type=Path,required=True);p.add_argument("--importer",type=Path);p.add_argument("--probe",type=Path);a=p.parse_args()
repo=a.repo.resolve();pretty=a.pretty.resolve();out=a.out.resolve();ev=a.evidence.resolve()
out.mkdir(parents=True,exist_ok=False);ev.mkdir(parents=True,exist_ok=False)
importer=(a.importer or repo/".lake/build/bin/progred_lean").resolve()
probe=(a.probe or repo/".lake/build/bin/source_library_probe").resolve()
manifest=json.loads((pretty/"source-library.json").read_bytes())
assert manifest["sourceCommit"]=="1c30609006e8c4f6db0e87a42b276d66f58c4ec5" and manifest["schema"]=="imported-source-snapshot"
manifest["gidLayout"]="compact"
def sha(b):return hashlib.sha256(b).hexdigest()
def run(args,log):
 r=subprocess.run([str(x) for x in args],cwd=repo,stdout=subprocess.PIPE,stderr=subprocess.STDOUT);log.write_bytes(r.stdout);assert r.returncode==0,(args,log);return r.stdout.decode()
for r in manifest["modules"]:
 slug=r["id"];file=r["file"];src=pretty/"examples"/(slug+".gid");dst=out/(slug+".gid");folder=ev/slug;folder.mkdir()
 b=src.read_bytes();assert len(b)==r["gidBytes"] and sha(b)==r["gidSha256"]
 original=subprocess.check_output(["git","-C",str(repo),"show",manifest["sourceCommit"]+":"+file]);assert len(original)==r["sourceBytes"] and sha(original)==r["sourceSha256"]
 run([importer,"compact",src,dst],folder/"compact.log")
 run([importer,"export",dst,folder/"exported.lean"],folder/"export.log")
 assert (folder/"exported.lean").read_bytes()==original
 check=run([importer,"check",dst,"--trusted"],folder/"trusted.log")
 assert f"exported text elaborates: {r['blocks']} blocks, {r['resolvedImportOccurrences']} resolved reference occurrences" in check
 run([probe,dst,file,folder],folder/"probe.log")
 assert (folder/"verified.txt").read_text().strip()=="true"
 outline=json.loads((folder/"outline.json").read_bytes())
 assert outline["file"]==file and outline["blocks"]==r["blocks"] and outline["sameModuleReferences"]==r["sameModuleReferences"] and outline["referenceBlocks"]==r["referenceBlocks"] and outline["bytes"]==r["sourceBytes"] and outline["proofChecked"] is False
 run(["lake","env","lean","--run",Path(__file__).resolve().with_name("VerifyCompact.lean"),src,dst],folder/"graph.log")
 c=dst.read_bytes();assert len(c)<=2*1024*1024
 r.update(canonicalGidBytes=len(b),canonicalGidSha256=sha(b),gidBytes=len(c),gidSha256=sha(c),outlineSha256=sha(json.dumps(outline,sort_keys=True,separators=(",",":"),ensure_ascii=False).encode()))
(out/"source-library.json").write_text(json.dumps(manifest,indent=2)+"\n")
