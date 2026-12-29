#!/usr/bin/env python3
"""Artifact-specific native-core notices and link inventory; no deployment.

Run collect after the actual link and module pack. Only confirmed local
pinned source/toolchain files are used. This does not decide the project's
license terms or certify legal compliance. Missing evidence fails closed.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import zipfile

PINS = {
    "libcxx-CREDITS.txt": ("emsdk/upstream/emscripten/system/lib/libcxx/CREDITS.TXT", "054e099bf5954c8821b880f5751d2fbf221bf43cf7c57ac1c2c5ff6263d6d9c3"),
    "libcxxabi-CREDITS.txt": ("emsdk/upstream/emscripten/system/lib/libcxxabi/CREDITS.TXT", "a259fff28a51623f14917dd68f97f3af7804984087ddc1bfd8196d08ebb75b83"),
    "compiler-rt-CREDITS.txt": ("emsdk/upstream/emscripten/system/lib/compiler-rt/CREDITS.TXT", "a9901f47a089da41e4690682d00ce4cedaa2baf41fedbe79beee366d43ac2461"),
    "Lean-LICENSE.txt": ("lean4-cauli/LICENSE", "8b28515ffffc5c0fe2807d8ae3735b00b324d9b7ce807dd63ff6ac8922fbce7e"),
    "Lean-LICENSES.txt": ("lean4-cauli/LICENSES", "00cce2ac071f63d470a287438a7c6bbc4334706be244384e9af4fc9ead11cdce"),
    "Emscripten-LICENSE.txt": ("emsdk/upstream/emscripten/LICENSE", "620a78084fc7ca97c0b5dea9abf891f3ffcadfdbf305276f099c9c4e12fc1d86"),
    "Emscripten-AUTHORS.txt": ("emsdk/upstream/emscripten/AUTHORS", "8585fa1b981f576f52806833481323007ccac5c00f31a873215e31c0f42820f0"),
    "musl-COPYRIGHT.txt": ("emsdk/upstream/emscripten/system/lib/libc/musl/COPYRIGHT", "f9bc4423732350eb0b3f7ed7e91d530298476f8fec0c6c427a1c04ade22655af"),
    "libcxx-LICENSE.txt": ("emsdk/upstream/emscripten/system/lib/libcxx/LICENSE.TXT", "539dd7aed86e8a4f12cbdd0e6c50c189c7d74847e4fecc64ce2c6ee3a01da38b"),
    "libcxxabi-LICENSE.txt": ("emsdk/upstream/emscripten/system/lib/libcxxabi/LICENSE.TXT", "e2b35be49f7284a45b7baca8fc7b3ab7440e7902392b2528a457816b5bb2a15c"),
    "libunwind-LICENSE.txt": ("emsdk/upstream/emscripten/system/lib/libunwind/LICENSE.TXT", "b5efebcaca80879234098e52d1725e6d9eb8fb96a19fce625d39184b705f7b6d"),
    "compiler-rt-LICENSE.txt": ("emsdk/upstream/emscripten/system/lib/compiler-rt/LICENSE.TXT", "1a8f1058753f1ba890de984e48f0242a3a5c29a6a8f2ed9fd813f36985387e8d"),
    "libuv-LICENSE.txt": ("aot-spike/libuv/LICENSE", "16de0c32b265cb7d46a6d3bd614f259dd4d693a5e26b3407b04aae8d73041f0c"),
    "libuv-LICENSE-extra.txt": ("aot-spike/libuv/LICENSE-extra", "262c44bd2cdba037e6d2a82fba15f5800d292bc993a6f5d6b6ea487744d02836"),
    "NotoSans-OFL.txt": ("project/assets/NotoSans-LICENSE.txt", "47b8d1c1c6ce6d954f30b9355665d170a54eec74e0d0d5594a61c3575318b2d0"),
}
CAULI = "5d697411f611214daee70d86b50613b25370d187"
LIBUV = "e9f29cb984231524e3931aa0ae2c5dae1a32884e"
PROJECT_LICENSE_BLOB = "4701c3b8f12265888907cc6d8e0ffd57389b66da"
PROJECT_LICENSE_REVISION = "46b3d7ad3ff2c625585ab790ba63eb1913a43e28"
PROJECT_LICENSE_FILE = "Progred-LICENSE.txt"

def project_license(data):
    require(hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==PROJECT_LICENSE_BLOB,"Project MIT license bytes drift")
    return {"spdx":"MIT","gitBlob":PROJECT_LICENSE_BLOB,"sourceRevision":PROJECT_LICENSE_REVISION,"sha256":sha(data),"bytes":len(data)}

EXTRA = (PROJECT_LICENSE_FILE, "THIRD_PARTY_NOTICES.txt", "source-recipe.json", "link-inventory.json",
         "native-core-source-manifest.json", "Lean-runtime.patch", "libuv-build.patch")
FILES = tuple(sorted((*PINS, *EXTRA)))
MANIFEST = "manifest.json"
MAX = 4*1024*1024
ARCHIVE = re.compile(r"(?<![A-Za-z0-9_.+/-])([A-Za-z0-9_.+/-]+\.a)(?=[\s(:)]|$)", re.M)
GMP = re.compile(r"(?i)(?<![A-Za-z0-9_])(?:__gmp[A-Za-z0-9_]*|gmp_[A-Za-z0-9_]+|libgmp(?:xx)?(?:\.|[-_]|$))")
# Deliberately bounded: new or unrecognized libraries require a reviewed
# source and notice entry. The exact Emscripten link is inventoried below.
SYSTEM = re.compile(r"^lib(?:c(?:xx|cxxabi|\+\+|\+\+abi)?|unwind|compiler_rt|dlmalloc|emmalloc|pthread|m|stubs|syscall|wasmfs|html5|sockets|noexit|standalonewasm|printf_long_double|atomic)(?:[-_][A-Za-z0-9_.+-]+)?\.a$")
LEAN = ("libleancpp.a", "libInit.a", "libStd.a", "libLean.a", "libleanrt.a", "libuv.a")
RUNTIME = ("aot-spike/app/lean.wasm", "aot-spike/app/lean.js",
           "browser-spike/library-aot.tar.gz", "project/assets/NotoSans-Regular.ttf",
           "project/assets/NotoSansMono-Regular.ttf")
PRIVATE = (b"libfile_fde3_", b"chatgpt.com/library", b"/workspace/scratch/", b"/home/agent/", b"/home/runner/", b"/Users/")

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def meta_bytes(b):
    return {"bytes":len(b), "sha256":sha(b)}

def meta_file(p):
    h=hashlib.sha256(); n=0
    with p.open("rb") as f:
        while data:=f.read(1024*1024):
            h.update(data); n+=len(data)
    return {"bytes":n,"sha256":h.hexdigest()}

def text_json(value):
    return (json.dumps(value,sort_keys=True,indent=2)+"\n").encode()

def safe_file(base,rel):
    p=base/rel
    require(p.is_file() and not p.is_symlink() and p.resolve().is_relative_to(base.resolve()),
            "Missing or unsafe pinned input: "+rel)
    return p

def tool_file(base,rel):
    p=(base/rel).resolve()
    require(p.is_file() and p.is_relative_to(base.resolve()),"Missing/unsafe tool: "+rel)
    return p

def checked_git(base,rel,commit):
    path=base/rel
    actual=subprocess.check_output(["git","-C",str(path),"rev-parse","HEAD"],text=True).strip()
    require(actual==commit,"Pinned source revision changed: "+rel)

def archive_inventory(base, trace, link_map, nm):
    # A positive control prevents a missing/empty trace from masquerading
    # as a successful no-GMP result. Every explicitly linked archive must
    # occur in actual linker trace; check both trace and actual map.
    require(trace and link_map and "progred_fidget_render" in link_map,
            "Missing actual linked CAD positive control")
    require(not GMP.search(trace) and not GMP.search(link_map), "GMP found in actual link")
    names={}
    for raw in ARCHIVE.findall(trace):
        p=Path(raw)
        if not p.is_absolute(): p=base/p
        p=p.resolve()
        require(p.is_relative_to(base.resolve()) and p.is_file(),
                "Unresolved linker archive input: "+Path(raw).name)
        name=str(p.relative_to(base.resolve()))
        names[name]=p
    require(set(LEAN)<=set(p.name for p in names.values()), "Missing pinned Lean/libuv archive trace")
    records=[]
    positives={"lean_nat_big_add":False,"uv_run":False}
    for name,p in sorted(names.items()):
        leaf=p.name
        if leaf in LEAN:
            require(name.startswith(("toolchain-wasm/lib/lean/","aot-spike/runtime-fixed/",
                                     "aot-spike/libuv-build/")), "Unexpected archive provenance")
        else:
            require(name.startswith("emsdk/upstream/emscripten/cache/") and SYSTEM.fullmatch(leaf),
                    "Unreviewed linked system archive: "+leaf)
        symbols=subprocess.check_output([str(nm), "--defined-only", str(p)])
        require(not GMP.search(symbols.decode(errors="replace")),
                "GMP symbol found in actual archive: "+leaf)
        for key in positives:
            if key.encode() in symbols: positives[key]=True
        records.append({"path":name,**meta_file(p),"definedSymbolsSha256":sha(symbols)})
    require(all(positives.values()), "Archive symbol positive controls absent")
    # Test the detector itself: absence alone is not a useful negative.
    require(GMP.search("__gmpz_add") and GMP.search("libgmp.a") and not GMP.search("lean_nat_big_add"),
            "GMP detector negative/positive controls")
    return {"archives":records,"linkedMapSha256":sha(link_map.encode()),
            "linkTraceSha256":sha(trace.encode()),"positiveSymbols":positives,
            "gmpExternalArchiveAndSymbolCheck":True,
            "gmpEvidenceScope":"pinned GMP-off source configuration, actual link trace/map and actual defined archive symbol scan",
            "runtimeFinalMapPositive":"progred_fidget_render"}

def collect(base):
    base=base.resolve()
    out=base/"compliance"
    require(not out.exists(),"Compliance directory already exists")
    checked_git(base,"lean4-cauli",CAULI)
    checked_git(base,"aot-spike/libuv",LIBUV)
    ci=safe_file(base,"lean4-cauli/.github/workflows/ci.yml").read_text()
    require('"name": "Web Assembly"' in ci and "-DSTAGE0_USE_GMP=OFF" in ci and "-DUSE_GMP=OFF" in ci,
            "Pinned GMP-off CI configuration absent")
    require("4.0.22" in subprocess.check_output([str(tool_file(base,"emsdk/upstream/emscripten/emcc")),"--version"],text=True,env=dict(os.environ,EM_CONFIG=str(base/"emsdk/local-config.py"))),
            "Emscripten version drift")
    trace=safe_file(base,"recovery/app-link.log").read_text()
    link_map=safe_file(base,"aot-spike/app/native-core-link.map").read_text()
    require("function signature mismatch" not in trace,"Wasm signature mismatch")
    inventory=archive_inventory(base, trace, link_map, tool_file(base,"emsdk/upstream/bin/llvm-nm"))
    runtime={rel:meta_file(safe_file(base,rel)) for rel in RUNTIME}
    source=safe_file(base,"native-core-source-manifest.json").read_bytes()
    src=json.loads(source)
    require(src["profile"]["profile"]=="current-native-core","Wrong source manifest")
    project=safe_file(base,"project-LICENSE.txt").read_bytes()
    license=project_license(project)
    require(src["projectLicense"]==license,"Project license not bound to staged source")
    # Preserve exact, public build provenance and original patch bytes.
    lean_patch=safe_file(base,"aot-spike/string-list-nil.patch").read_bytes()
    libuv_patch=subprocess.check_output(["git","-C",str(base/"aot-spike/libuv"),"diff","--binary","--","CMakeLists.txt"])
    require(lean_patch and libuv_patch,"Missing modified runtime/library patch")
    recipe={
      "projectLicense":license,"publicationReady":False,
      "profile":"current-native-core","nativeDonor":src["profile"]["donorCommit"],"nativeDonorTree":src["profile"]["donorTree"],
      "buildRevision":os.environ.get("GITHUB_SHA"),"leanFork":{"repository":"https://github.com/cauli/lean4","commit":CAULI,"actionsRun":40356593359,
        "wasmToolchainZipSha256":"3cb6c512b589d6780c8853b0ac5714f96c1e617cb180b30b96d4f59cd082f093","lean32ToolchainZipSha256":"9b215f3dd820b83909ab5a27472cffb08be137a06848575bbba2bfd59b701ff2",
        "modifiedObjectCpp":meta_file(safe_file(base,"lean4-cauli/src/runtime/object.cpp")),"patch":"Lean-runtime.patch"},
      "emscripten":{"version":"4.0.22","sdkBuild":"bebaf7e50e31865b0724f17eaa52e161e2dfef5a","repository":"https://github.com/emscripten-core/emscripten"},
      "libuv":{"version":"1.48.0","commit":LIBUV,"repository":"https://github.com/libuv/libuv","patch":"libuv-build.patch"},
      "sourceManifestSha256":sha(source),"linkScript":meta_file(safe_file(base,"recovery/link-aot-app.sh")),
      "moduleManifest":meta_file(safe_file(base,"browser-spike/manifest-aot.json")),
      "rebuild":"See exact public lean-deui build revision, studies/progred-browser-native-core/README.md and workflow; native source export, pinned toolchains, staged prepare, compiler/link and static pack. Native source remains GID-authoritative. No runtime deployment authorized."
    }
    require(isinstance(recipe["buildRevision"],str) and re.fullmatch(r"[0-9a-f]{40}",recipe["buildRevision"]),
            "Missing exact build revision")
    contents={}
    for name,(rel,want) in PINS.items():
        contents[name]=safe_file(base,rel).read_bytes()
        require(sha(contents[name])==want,"License bytes drift: "+name)
    contents.update({PROJECT_LICENSE_FILE:project,"native-core-source-manifest.json":source,
                     "source-recipe.json":text_json(recipe), "link-inventory.json":text_json(inventory),
                     "Lean-runtime.patch":lean_patch,"libuv-build.patch":libuv_patch})
    contents["THIRD_PARTY_NOTICES.txt"]=NOTICES.encode()
    require(set(contents)==set(FILES),"Internal notice inventory mismatch")
    for name,data in contents.items():
        require(data and len(data)<=MAX and not any(x in data for x in PRIVATE),"Unsafe notice/source metadata: "+name)
    # No packable output until all archive, runtime and source checks pass.
    manifest={"schema":"ProgredNativeCoreCompliance/1","publicationReady":False,
              "projectLicense":license,"runtime":runtime,
              "files":{name:meta_bytes(data) for name,data in sorted(contents.items())}}
    out.mkdir()
    for name,data in contents.items(): (out/name).write_bytes(data)
    (out/MANIFEST).write_bytes(text_json(manifest))
    print(json.dumps({"notices":len(contents),"linkedArchives":len(inventory["archives"]),
                      "GMPExternalCheck":True,"publicationReady":False},sort_keys=True))

NOTICES = """Experimental Progred browser-native-core package — no distribution approval claimed.

Progred project source uses the owner-selected MIT license; see Progred-LICENSE.txt.
The following notices identify third-party components and their separate terms.
License selection is not authorization to publish this experimental runtime.

Lean: cauli/lean4 5d697411f611214daee70d86b50613b25370d187,
Apache-2.0; see Lean-LICENSE.txt and Lean-LICENSES.txt (upstream umbrella
notices; inclusion in that list does not itself establish linking).
Our build modifies Lean runtime object.cpp; Lean-runtime.patch and
source-recipe.json identify exact source, revision and modification.
Static Lean runtime/library objects and the module archive are covered.

Emscripten 4.0.22: MIT or University of Illinois/NCSA; see Emscripten-LICENSE.txt
and Emscripten-AUTHORS.txt. Generated Wasm/glue incorporates linked runtime
and C/C++ system libraries. musl-COPYRIGHT.txt, libcxx-LICENSE.txt,
libcxxabi-LICENSE.txt, libunwind-LICENSE.txt and compiler-rt-LICENSE.txt
preserve upstream notices; the associated CREDITS texts accompany them, and
actual linked archives are in link-inventory.json.
Doug Lea dlmalloc 2.8.6 is dedicated to the public domain (CC0 stated in
Emscripten system/lib/dlmalloc.c); Emscripten adaptations use its license.

libuv 1.48.0 (e9f29cb984231524e3931aa0ae2c5dae1a32884e): MIT and additional
third-party notices in libuv-LICENSE.txt and libuv-LICENSE-extra.txt.
The Emscripten CMake build modification is in libuv-build.patch.

Noto Sans Regular and Noto Sans Mono Regular: SIL Open Font License
1.1, copyright as in NotoSans-OFL.txt and the unmodified font metadata.
Both exact delivered font bytes are pinned in manifest.json.

GMP is disabled in the pinned cauli Web Assembly build configuration,
and the actual link trace/map and archive symbol scans passed the
external GMP negative check with positive linked-symbol controls.
This is artifact inventory evidence, not a legal determination.
Do not enable GMP or another unreviewed library without its
distribution/source/relink requirements being reviewed.

Exact source and build pins: source-recipe.json, native-core-source-manifest.json.
Actual linked archive inventory and runtime asset hashes: link-inventory.json,
manifest.json. No binary release/deployment permission is established here.
"""

def compliance_inputs(root):
    folder=root/"compliance"
    manifest=json.loads(safe_file(root,"compliance/"+MANIFEST).read_bytes())
    require(set(manifest["files"])==set(FILES),"Notice manifest inventory mismatch")
    require(set(p.name for p in folder.iterdir())==set(FILES)|{MANIFEST},
            "Unexpected notice directory contents")
    return ["compliance/"+name for name in (*FILES,MANIFEST)]

def verify_contents(manifest_bytes,read_names,reader,runtime):
    m=json.loads(manifest_bytes)
    require(m.get("schema")=="ProgredNativeCoreCompliance/1" and m.get("projectLicense")==project_license(reader(PROJECT_LICENSE_FILE))
            and m.get("publicationReady") is False,"Bad or prematurely approved license manifest")
    require(set(m["files"])==set(FILES) and set(read_names)==set(FILES),"Exact notice list mismatch")
    require(m["runtime"]==runtime,"Notice manifest not bound to actual runtime")
    for name in FILES:
        data=reader(name)
        require(0<len(data)<=MAX and meta_bytes(data)==m["files"][name],"Notice digest mismatch: "+name)
        if name in PINS: require(sha(data)==PINS[name][1],"Unreviewed license bytes: "+name)
        require(not any(x in data for x in PRIVATE),"Private source metadata: "+name)
    inventory=json.loads(reader("link-inventory.json"))
    require(inventory["gmpExternalArchiveAndSymbolCheck"] is True and all(inventory["positiveSymbols"].values())
            and set(LEAN)<={Path(r["path"]).name for r in inventory["archives"]},"Missing actual archive audit")
    recipe=json.loads(reader("source-recipe.json"))
    source_manifest=json.loads(reader("native-core-source-manifest.json"))
    require(recipe["publicationReady"] is False and recipe["projectLicense"]==m["projectLicense"] and source_manifest["projectLicense"]==m["projectLicense"],"Unapproved publication metadata or license mismatch")
    return {"path":"compliance/manifest.json",**meta_bytes(manifest_bytes)}

def pack_notices(z,root,raw,js,modules,fonts):
    runtime={RUNTIME[0]:raw,RUNTIME[1]:{k:js[k] for k in ("bytes","sha256")},
             RUNTIME[2]:{k:modules[k] for k in ("bytes","sha256")},
             **{rel:{k:font[k] for k in ("bytes","sha256")} for rel,font in zip(RUNTIME[3:],fonts)}}
    require(len(fonts)==2,"Unexpected delivered font count")
    names=[p.removeprefix("compliance/") for p in z.namelist() if p.startswith("compliance/")]
    require(set(names)==set(FILES)|{MANIFEST} and len(names)==len(FILES)+1,"Missing/extra notice ZIP entries")
    for name in names: require(0<z.getinfo("compliance/"+name).file_size<=MAX,"Oversized notice: "+name)
    m=z.read("compliance/"+MANIFEST)
    reader=lambda name:z.read("compliance/"+name)
    desc=verify_contents(m,FILES,reader,runtime)
    out=root/"compliance";out.mkdir()
    for name in FILES: (out/name).write_bytes(reader(name))
    (out/MANIFEST).write_bytes(m)
    # Independent pack-time negative controls, not fake hosted evidence.
    for label,bad_names,bad_reader in (
        ("missing notice",FILES[:-1],reader),
        ("altered notice",FILES,lambda name:reader(name)+b"!" if name==FILES[0] else reader(name)),
        ("missing project license",tuple(n for n in FILES if n!=PROJECT_LICENSE_FILE),reader),
        ("altered MIT license",FILES,lambda name:reader(name)+b"!" if name==PROJECT_LICENSE_FILE else reader(name))):
        try: verify_contents(m,bad_names,bad_reader,runtime)
        except ValueError: pass
        else: raise ValueError("Notice verification accepted "+label)
    return desc

def verify_dist(dist):
    root=dist/"wasm-v1"
    cfg=safe_file(root,"browser-spike/release-config.js").read_text()
    require(cfg.startswith("self.PROGRED_RELEASE=") and cfg.endswith(";\n"),"Unknown release config")
    pin=json.loads(cfg.removeprefix("self.PROGRED_RELEASE=").removesuffix(";\n"))
    require(pin["profile"]=="current-native-core" and re.fullmatch(r"runtime/manifest-[0-9a-f]{24}\.json",pin["path"]),
            "Wrong packaged native-core manifest")
    manifest=safe_file(root,pin["path"]).read_bytes()
    require(sha(manifest)==pin["sha256"],"Runtime manifest digest")
    desc=json.loads(manifest)
    def pair(v):return {k:v[k] for k in ("bytes","sha256")}
    require(len(desc["fonts"])==2 and [v["id"] for v in desc["fonts"]]==["sans","mono"],"Delivered font inventory")
    runtime={RUNTIME[0]:desc["wasmRaw"],RUNTIME[1]:pair(desc["script"]),
             RUNTIME[2]:pair(desc["modules"]),
             **{p:pair(v) for p,v in zip(RUNTIME[3:],desc["fonts"])}}
    folder=root/"compliance"
    m=safe_file(root,"compliance/"+MANIFEST).read_bytes()
    names=[p.name for p in folder.iterdir() if p.name!=MANIFEST]
    reader=lambda name:safe_file(root,"compliance/"+name).read_bytes()
    require(verify_contents(m,names,reader,runtime)==desc["compliance"],
            "Notice manifest absent or not bound to runtime")
    require("wasm-v1/compliance/THIRD_PARTY_NOTICES.txt" in safe_file(dist,"index.html").read_text(),"No visible notices link")
    print("Native-core package notices and runtime binding verified; publicationReady=false.")

def main():
    p=argparse.ArgumentParser()
    mode=p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--base",type=Path)
    mode.add_argument("--dist",type=Path)
    a=p.parse_args()
    if a.base: collect(a.base)
    else: verify_dist(a.dist)

if __name__=="__main__":main()
