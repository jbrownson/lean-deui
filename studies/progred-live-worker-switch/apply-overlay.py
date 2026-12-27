#!/usr/bin/env python3
"""Apply exact study-only transforms in the isolated CI checkout."""
import hashlib,json,subprocess,sys
from pathlib import Path
PIN="d58fe55ad5e3dadf6b14091e4aba4b6409afeecf"
repo=Path(sys.argv[1]).resolve(); overlay_path=Path(sys.argv[2]).resolve()
def git(*a):return subprocess.check_output(["git","-C",str(repo),*a]).decode().strip()
assert git("rev-parse","HEAD")==PIN,"Wrong study base"
raw=overlay_path.read_bytes();overlay=json.loads(raw)
assert isinstance(overlay,dict)
def blob(b):return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
updated={};files={}
for name,entry in sorted(overlay.items()):
    assert name.startswith("studies/wasm-port/") and not any(c==".." for c in name.split("/")),name
    path=repo/name
    assert path.resolve().is_relative_to(repo) and not path.is_symlink(),name
    if entry["baseBlob"] is None:
        assert not path.exists() and "content" in entry,name
        new=entry["content"].encode("utf-8")
        before=None
    else:
        old=path.read_bytes();before=hashlib.sha256(old).hexdigest()
        assert blob(old)==entry["baseBlob"]==git("rev-parse",PIN+":"+name),"Wrong original blob "+name
        new=old
        for a,b in entry["transforms"]:
            a,b=a.encode("utf-8"),b.encode("utf-8")
            assert new.count(a)==1,"Unexpected anchor "+name+": "+repr(a[:80])
            new=new.replace(a,b,1)
    updated[path]=new
    files[name]={"beforeSha256":before,"afterSha256":hashlib.sha256(new).hexdigest()}
# Validate whole transaction before writes. Only isolated runner checkout.
for path,new in updated.items():
    path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(new)
proof={"baseCommit":PIN,"baseTree":git("rev-parse",PIN+"^{tree}"),"overlaySha256":hashlib.sha256(raw).hexdigest(),"files":files}
text=json.dumps(proof,sort_keys=True,indent=2)+"\n"
out=repo/"studies/wasm-port/recovery/ci-live-switch-overlay.json"
out.write_text(text,encoding="utf-8")
print(text)
