#!/usr/bin/env python3
import json,pathlib,sys
native=pathlib.Path(sys.argv[1]).read_text()
browser=json.loads(pathlib.Path(sys.argv[2]).read_text())
natives=[]
for l in native.splitlines():
    if not l.startswith("{"):continue
    try:r=json.loads(l)
    except ValueError:continue
    if isinstance(r,dict) and "verified" in r and "cases" in r:natives.append(r)
assert len(natives)==1
def summarize(x):
    assert x["verified"] and x["exactRows"] and x["exactGrid"] and x["exactGraphics"]
    results={}
    for c in x["cases"]:
        row={"typedPathsMs":c["typedPathsNs"]/1e6,"typed36Ms":c["typed36Ns"]/1e6,
             "typed64Ms":c["typed64Ns"]/1e6,"paths":c["paths"],"segments":c["segments"]}
        for k in ["grid36","grid64"]:
            g=c[k];assert g["exact"]
            for old,new,key in [("oldBaseNs","frozenBaseNs","base"),("oldStampNs","preparedStampNs","stamp")]:
                assert g[old]>0 and g[new]>0
                row[k+"-"+key]={"oldMs":g[old]/1e6,"newMs":g[new]/1e6,"ratio":g[old]/g[new]}
        r=c["raster"];assert r["exact"]
        row["raster"]={"oldMs":r["oldRenderNs"]/1e6,"newMs":(r["packedRenderNs"]+r["packedPrepNs"])/1e6,
            "ratio":r["oldRenderNs"]/max(1,r["packedRenderNs"]+r["packedPrepNs"])}
        row["wire"]={"oldMs":r["legacyValueDecodeNs"]/1e6,"newMs":r["directCompactNs"]/1e6}
        if r["lighting"]:
            assert r["lighting"]["exact"]
            row["material"]={k:v/1e6 for k,v in r["lighting"].items() if k.endswith("Ns")}
        if c["export"] is not None:assert c["export"]["exact"]
        results[c["case"]]=row
    assert set(results)=={"default","size36","depth16","density16-samples120","brass"}
    return results
result={"source":"d58fe55ad5e3dadf6b14091e4aba4b6409afeecf","verified":True,
        "native":summarize(natives[0]),"browser":summarize(browser)}
pathlib.Path(sys.argv[3]).write_text(json.dumps(result,indent=2)+"\n")
for platform in ("native","browser"):
    print(platform)
    for name,r in result[platform].items():
        print(name,"paths",r["paths"],"segments",r["segments"],"typedPath ms",round(r["typedPathsMs"],2),
          "base64 ratio",round(r["grid64-base"]["ratio"],3),"stamp64 ratio",round(r["grid64-stamp"]["ratio"],3),
          "packed raster ratio",round(r["raster"]["ratio"],3),"legacy wire ms",round(r["wire"]["oldMs"],3),
          "compact wire ms",round(r["wire"]["newMs"],3))
