#!/usr/bin/env python3
import json,math,pathlib,statistics,struct,sys
out=pathlib.Path(sys.argv[1])
def read(path):
    items=path.read_text().splitlines()
    title=items[0].split("\t")
    assert title[0]=="REPORT1" and len(title)==3
    res,reps=map(int,title[1:]);head=items[1].split("\t")[1:]
    metrics=[];samples={};images={};cache=[];end=None
    for line in items[2:]:
        row=line.split("\t");tag=row[0]
        if tag=="R":
            assert len(row)-1==len(head),(len(row),len(head),line)
            metrics.append(dict(zip(head,row[1:])))
        elif tag=="S":
            key=tuple(row[1:3]);assert key not in samples
            arr=[struct.unpack("<f",int(v,16).to_bytes(4,"little"))[0] for v in row[3:]]
            assert len(arr)==4913;samples[key]=arr
        elif tag=="I":
            key=tuple(row[1:3]);assert key not in images and len(row)==5
            depths=[int(row[3][i:i+4],16) for i in range(0,len(row[3]),4)]
            rgba=bytes.fromhex(row[4]);assert len(depths)==res*res and len(rgba)==res*res*4
            images[key]=(depths,rgba)
        elif tag=="C":
            assert len(row)==7;cache.append(row[1:])
        elif tag=="END":
            assert end is None and len(row)==2;end=int(row[1])
        else:raise ValueError(line)
    assert len(metrics)==17*3*reps and len(samples)==len(images)==17 and len(cache)==3*reps and end is not None
    keys={(m["family"],m["case"],m["rep"],m["mode"]) for m in metrics}
    assert len(keys)==len(metrics)
    return dict(res=res,reps=reps,metrics=metrics,samples=samples,images=images,cache=cache,end=end)
a=read(out/"native.tsv");b=read(out/"browser.tsv")
assert (a["res"],a["reps"])==(b["res"],b["reps"])
assert set(a["samples"])==set(b["samples"])
def sample_diff(x,y):
    d=[];far=bad=sign=0
    for i,j in zip(x,y):
        if not math.isfinite(i) or not math.isfinite(j):bad+=1;continue
        e=abs(i-j);d.append(e);tol=max(0.0002,0.00001*max(abs(i),abs(j)))
        if e>tol:bad+=1
        if (i<0)!=(j<0):
            sign+=1
            if max(abs(i),abs(j))>tol:far+=1
    return dict(max=max(d,default=0),rms=math.sqrt(sum(i*i for i in d)/max(len(d),1)),bad=bad,sign=sign,far=far)
cross={}
for k in sorted(a["samples"]):
    p=sample_diff(a["samples"][k],b["samples"][k]);da,ra=a["images"][k];db,rb=b["images"][k]
    p.update(depth_diff=sum(x!=y for x,y in zip(da,db)),occupancy_diff=sum((x!=0)!=(y!=0) for x,y in zip(da,db)),
       rgba_pixel_diff=sum(ra[i:i+4]!=rb[i:i+4] for i in range(0,len(ra),4)),
       rgba_max_channel_diff=max((abs(x-y) for x,y in zip(ra,rb)),default=0),exact_rgba=ra==rb)
    cross["/".join(k)]=p
def summarize(data):
    groups={}
    for m in data["metrics"]:
        key="/".join((m["family"],m["case"],m["mode"]))
        groups.setdefault(key,[]).append(m)
    result={}
    for k,rows in groups.items():
        def stats(name):
            a=sorted(float(m[name]) for m in rows)
            return {"median":statistics.median(a),"p95":a[math.ceil(.95*len(a))-1]}
        result[k]={f:stats(f) for f in ("parse_ms","key_ms","compile_ms","bind_ms","point_ms","small_bulk_ms","bulk_ms","raster_ms","shade_ms")}
        result[k].update(hits=sum(int(m["hit"]) for m in rows),vars=max(int(m["vars"]) for m in rows),
            max_ref=max(float(m["ref_max"]) for m in rows),max_dense_diff=max(float(m["dense_max"]) for m in rows),
            max_depth_diff=max(int(m["depth_diff"]) for m in rows),max_normal_diff=max(float(m["normal_max"]) for m in rows),
            max_rgba_diff=max(int(m["rgba_diff"]) for m in rows))
    return result
summary={"source_commit":"0f363af206d5087e814d8bf5c2ba6f239640ea83","res":a["res"],"reps":a["reps"],
    "native_failures":a["end"],"browser_failures":b["end"],"native":summarize(a),"browser":summarize(b),
    "cross":cross,"native_cache":a["cache"],"browser_cache":b["cache"]}
summary["sample_verified"]=all(x["bad"]==x["far"]==0 for x in cross.values())
summary["cross_exact_depth"]=all(x["depth_diff"]==0 for x in cross.values())
summary["cross_exact_rgba"]=all(x["exact_rgba"] for x in cross.values())
summary["within_backend_verified"]=a["end"]==b["end"]==0
summary["verified"]=summary["sample_verified"] and summary["within_backend_verified"]
(out/"summary.json").write_text(json.dumps(summary,indent=2))
print("Within-backend verified",summary["within_backend_verified"],"cross sample verified",summary["sample_verified"],
      "cross exact depth",summary["cross_exact_depth"],"exact RGBA",summary["cross_exact_rgba"])
for x in ("native","browser"):
    print(x)
    for case in ("cube/base","cube/size36","cube/revert","cube/density8","cube/brass","orb/frequency072","orb/revert"):
        for mode in ("fresh","all","selective"):
            key=case+"/"+mode;k=summary[x][key]
            print(f"{key:27} hit={k['hits']} vars={k['vars']:2} compile={k['compile_ms']['median']:.3f}ms bulk={k['bulk_ms']['median']:.3f}ms raster={k['raster_ms']['median']:.2f}ms")
assert summary["verified"],"study comparisons did not pass; see full artifacts"
