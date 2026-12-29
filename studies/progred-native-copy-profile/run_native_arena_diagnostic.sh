#!/usr/bin/env bash
# Targeted explicit native POD arena diagnostic only. Run entirely in a disposable
# native environment; no git writes, raw profile upload, or user Mac access.
set -euo pipefail
repo=$(cd "$1" && pwd)
src=$(cd "$2" && pwd)   # exact reviewed copy_probe.h/.c/.lean files
parent=$(cd "$3" && pwd)
out=$4
mkdir -p "$(dirname "$out")"
work=$(mktemp -d "$parent/progred-native-copy-probe.XXXXXX")
printf 'pin\n' > "$work/stage"
cleanup() {
  local rc=$?
  trap - EXIT
  if [[ "$rc" != 0 && ! -e "$out" ]]; then
    local stage
    stage=$(cat "$work/stage")
    if [[ ! "$stage" =~ ^[a-z-]+$ ]]; then stage=diagnostic; fi
    printf '{"schema":1,"correctness_passed":false,"stage":"%s","exit":%s}\n' "$stage" "$rc" > "$out"
    printf 'Diagnostic stopped: %s (exit %s)\n' "$stage" "$rc"
    if [[ "$stage" == *-build ]]; then
      # Only static diagnostic locations/messages, no generated C/source
      # lines, raw logs, stack addresses, graphs or runtime payload.
      python3 - "$work/${stage/-/.}.private.log" <<'DIAGNOSTIC'
import pathlib,re,sys
p=pathlib.Path(sys.argv[1])
if p.exists():
    # Lean/Lake emits both "error: path:line:col: message" and the
    # compiler-style "path:line:col: error: message". Preserve only exact
    # allowed source locators and one bounded static diagnostic line.
    loc=r"(?:Spike/IdealRevisionCopyProbe\.lean|copy_probe\.[ch]|Progred/IdealTimelineRender\.lean|Progred/NativeRasterWorkspace\.lean|native/field\.c|IdealTimelineRender\.c|NativeRasterWorkspace\.c|IdealRevision\.c|lakefile\.lean)"
    for raw in p.read_text(errors="replace").splitlines():
        line=re.sub(r"\x1b\[[0-9;]*m","",raw)
        m=re.search(r"("+loc+r"):(\d+):(\d+):\s*(?:fatal )?error:\s*(.*)",line)
        if not m:
            m=re.search(r"(?:fatal )?error:\s*[^\n]*?("+loc+r"):(\d+):(\d+):\s*(.*)",line)
        if m:
            path,lineno,col,msg=m.groups()
            # Do not relay temporary host paths or address-like hex values.
            msg=re.sub(r"/[^\s:]+/(?:[^\s:]+)","<path>",msg)
            msg=re.sub(r"0x[0-9a-fA-F]{10,}","<hex>",msg)
            print(("Static diagnostic: "+path+":"+lineno+":"+col+": error: "+msg)[:300])
    # Never relay arbitrary compiler input or private paths. Classify compiler,
    # linker, and Lake errors, and only name the already public probe helper ABI.
    data=p.read_text(errors="replace")
    classes={
        "missing-header":r"(?:fatal )?error:.*file not found",
        "conflicting-declaration":r"error:.*(?:conflicting types|redefinition|static declaration)",
        "undeclared-helper":r"error:.*(?:undeclared function|undeclared identifier)",
        "incompatible-type":r"error:.*(?:incompatible|cannot convert)",
        "undefined-link-symbol":r"(?:Undefined symbols|undefined symbol|symbol\(s\) not found)",
        "duplicate-link-symbol":r"(?:duplicate symbol|multiply defined)",
        "linker-error":r"(?m)(?:^ld:|linker command failed)",
        "other-compiler-or-lake-error":r"(?m)(?:error:|^Error:|^error )",
    }
    for label,pattern in classes.items():
        n=len(re.findall(pattern,data,re.I))
        if n: print(f"Static diagnostic category: {label} count={n}")
    for symbol in sorted(set(re.findall(r"\b_?pp_(?:array|byte_array|float_array)_(?:set|uset|fset|push)\b",data))):
        print(f"Known probe ABI symbol in build diagnostic: {symbol.lstrip('_')}")
DIAGNOSTIC
    fi
    # Runtime evidence remains private; disclose only fixed known static
    # gate/error tags and counts of exact PASS/counter markers.
    if [[ "$stage" =~ ^(arena)-(control-run|wrapped-run|disabled-native-fallback)$ ]]; then
      local label=${BASH_REMATCH[1]}
      local which=${BASH_REMATCH[2]}
      case "$which" in
        control-run) which=control ;;
        wrapped-run) which=wrapped ;;
        disabled-native-fallback) which=fallback ;;
      esac
      python3 - "$work/$label.$which.private.out" "$work/$label.$which.private.err" <<'RUNTIME'
import pathlib,sys
out=pathlib.Path(sys.argv[1])
err=pathlib.Path(sys.argv[2])
stdout=out.read_text(errors="replace") if out.exists() else ""
stderr=err.read_text(errors="replace") if err.exists() else ""
tags={
    "protocol-unavailable":"Protocol workspace unavailable",
    "protocol-fresh-visit":"Fresh native workspace not empty",
    "protocol-expected-error":"Expected checked native workspace error",
    "protocol-source-zero":"Native protocol source signed zero mismatch",
    "protocol-source-nan":"Native protocol source NaN canonicalization mismatch",
    "protocol-color-presence":"Native protocol color presence mismatch",
    "protocol-visited-mask":"Native protocol visited mask mismatch",
    "protocol-absent-lighting":"Native protocol absent lighting mismatch",
    "protocol-present-lighting":"Native protocol present lighting missing",
    "protocol-decoded-zero":"Native protocol decoded signed zero mismatch",
    "protocol-decoded-nan":"Native protocol decoded canonical NaN mismatch",
    "protocol-codec-offsets":"Native protocol immutable codec offsets mismatch",
    "protocol-codec-roundtrip":"Native protocol immutable codec roundtrip mismatch",
    "protocol-payload":"Native payload counters wrong",
    "protocol-seed-unavailable":"Seed workspace unavailable",
    "protocol-snapshot-immutability":"Mutable native write changed immutable snapshot",
    "protocol-seed-payload":"Native seed counters wrong",
    "draft-cancel":"Owned draft canceled",
    "draft-missing-counters":"Missing draft native counters",
    "draft-counter":"Owned draft native account incorrect",
    "resume-cancel":"Owned draft resume canceled",
    "resume-missing-counters":"Missing resume native counters",
    "resume-counter":"Owned draft resume account incorrect",
    "cancel-published":"Owned canceled render published result",
    "native-disabled-used":"Disabled native workspace used",
    "missing-native-counters":"Missing actual native raster counters",
    "raw-lighting-parity":"Probe raw binary64 lighting mismatch",
    "full-rgba-parity":"Probe independent full RGBA mismatch",
    "probe-selected-raster":"Missing probe selected raster",
    "probe-lattice":"Probe did not finish exact selected raster",
    "future-hit-account":"Not actual future-only all-reuse diagnostic",
    "cold-hit-account":"Not the actual prior 160-square scrub-start workload",
    "selected-canceled":"Unexpected baseline product cancellation",
    "selected-time":"Product baseline not exact final selected time",
    "arena-unavailable":"Owned raster workspace unavailable",
    "arena-dimensions":"Owned raster dimensions invalid",
    "arena-capacity":"Owned raster capacity overflow",
    "arena-allocation":"Owned raster allocation failed",
    "arena-data-allocation":"Owned raster data allocation failed",
    "arena-mutex":"Owned raster mutex failed",
    "arena-class":"Owned raster external class failed",
    "arena-closed":"Owned raster workspace closed or invalid",
    "arena-index":"Owned raster index invalid",
    "arena-record":"Owned raster record invalid",
    "arena-duplicate":"Owned raster duplicate visit",
    "arena-seed":"Owned raster seed invalid",
    "arena-seed-record":"Owned raster seed record invalid",
    "arena-handle":"Owned raster workspace invalid",
    "arena-color-width":"Owned raster color out of range",
    "arena-color-presence":"Owned raster color/light presence mismatch",
    "arena-seed-shape":"Owned raster seed shape invalid",
    "arena-seed-visit":"Owned raster seed visit invalid",
    "arena-seed-presence":"Owned raster seed color/light presence mismatch",
    "arena-snapshot-shape":"Owned raster snapshot shape invalid",
    "arena-snapshot-record":"Owned raster snapshot record invalid",
    "arena-stats-shape":"Owned raster counter shape invalid",
    "lean-exception":"uncaught exception",
    "lean-panic":"PANIC",
}
for tag,known in tags.items():
    n=(stdout+"\n"+stderr).count(known)
    if n: print(f"Runtime diagnostic tag: {tag} count={n}")
markers={
    "protocol-pass":"PASS owned POD protocol bits, immutable seed, checked errors and close",
    "draft-cancel-pass":"PASS owned actual draft resume and cancellation",
    "fallback-pass":"PASS disabled native workspace retains exact pure raster",
    "raw-pass":"PASS actual renderer copy diagnostics and independent raw/RGBA",
}
lines=stdout.splitlines()
for tag,known in markers.items():
    print(f"Runtime diagnostic marker: {tag} count={lines.count(known)}")
print("Runtime diagnostic marker: native-counter-rows count="+str(sum(x.startswith("OWNEDWORK ") for x in lines)))
print("Runtime diagnostic marker: completed-metric-rows count="+str(sum(x.startswith("COPYPROBE ") for x in lines)))
for baseid,name in ((1,"local-edit-160"),(3,"cold-start-160"),(6,"future-delete-256")):
    actual=sum(x.startswith("COPYPROBE ") and (" name="+name+" ") in x for x in lines)
    counters=sum(any(x.startswith("OWNEDWORK id="+str(10*baseid+i)+" ") for i in range(4)) for x in lines)
    print(f"Runtime diagnostic marker: {name}-completed count={actual}")
    print(f"Runtime diagnostic marker: {name}-native-counters count={counters}")
RUNTIME
    fi
  fi
  rm -rf -- "$work"
  exit "$rc"
}
trap cleanup EXIT
# Raw evidence is disposable; only the final aggregate JSON escapes.
printf 'Diagnostic disposable workspace created.\n'
base=dbdb83abd217cef74047ff34f2bb5b9ec0215dc9
packed=b140aa17c948337afc8cd57111016ecca9c5a121
structural=33299fdde8622334eb1ef04796e212c331391c2b
test "$(git -C "$repo" rev-parse "$base^{tree}")" = af4f719c41864540de3775dced1ebeb1e5851c43
test "$(git -C "$repo" rev-parse "$packed^{tree}")" = 2a81f551e6463705be63e1b103d706086b7309a8
test "$(git -C "$repo" rev-parse "$structural^{tree}")" = 008fdac4b4d716914a8dd03d8ca32acf64f7f8f1
test "$(git -C "$repo" rev-parse "$packed:Spike/IdealRevisionProductPerf.lean")" = 3cc07ff27b29fdf2178690094ba60469873538c9
test "$(uname -m)" = arm64
while read -r sha file; do
  test "$(git -C "$repo" hash-object --no-filters "$src/$file")" = "$sha"
done <<'PROBE_FILES'
bdff235be869d464180faa22b36207620fc304fc copy_probe.h
8ff9ef66232e298553872a86c059be491a417fb9 copy_probe.c
1f37cbcf54b6174ee3f98c2df5d017bbed25b708 copy_probe.lean
fdc01579686505c1289d1447151af16b55b2002f inspect_emitted.py
5a8aa4024cd3b1cc9a325b1363c49a030168589f aggregate_probe.py
26bea1efcd52cfa3ad876d1dd69fd5e6ee4a5e40 native_arena_overlay.json
12059974c5a158e04e7b7ba0485d47c663af0da6 native_arena_aggregate.py
PROBE_FILES
# Existing verified SDK/toolchain directory supplied by caller; no install
# or user computer. Use each archive's native env script.
: "${PROGRED_MACOS_DEPS:?existing disposable pinned native dependencies required}"
test -x "$PROGRED_MACOS_DEPS/lean/bin/lean"
for pair in "arena:$structural"; do
  label=${pair%%:*}
  commit=${pair#*:}
  dir="$work/$label"
  mkdir -p "$dir"
  git -C "$repo" archive "$commit" | tar -xf - -C "$dir"
  # Archive integrity against exact tracked inputs, including Lake config.
  case "$label" in
    baseline) expected_lake=f41146084b4552644937fd27ab42639e478a86ff; expected_render=dd447f81e4f21a3224c22c783ed9ab69bbb6412c; expected_timeline=ccb47a4c54000b078fe859866ee76edbc493cda6; expected_revision=absent ;;
    packed) expected_lake=641128d45ff10dde01318263edc22f1335621699; expected_render=bff0bdb58248d2b3e2db56107e1b0ecac11734b2; expected_timeline=013667bf7432abe004bc30e26698da4563f078e6; expected_revision=a33e13571111d4a5dbec9d4b4aca16ad8e133da0 ;;
    arena) expected_lake=641128d45ff10dde01318263edc22f1335621699; expected_render=c35369c2d1681a6017f3adc328cec1721c7939d5; expected_timeline=013667bf7432abe004bc30e26698da4563f078e6; expected_revision=a33e13571111d4a5dbec9d4b4aca16ad8e133da0 ;;
  esac
  while read -r sha path; do
    test "$(git -C "$repo" hash-object --no-filters "$dir/$path")" = "$sha"
  done <<PINNED
$expected_lake lakefile.lean
$expected_render Progred/IdealTimelineRender.lean
892fa9e9b78178bcd833d26196bd5d057c22bf37 native/field.c
$expected_timeline Progred/IdealTimeline.lean
0d0446a4a82f4110396ed42c0cad852dd549a354 Progred/ProgressiveRaster.lean
abdb205d76c22662c21ce2f2117ad94bb287b990 Progred/CAD.lean
2ed926202d7769a09480dc6f443b99b8f4a081c0 Progred/NativeExactField.lean
965083b47f6b85217de9c2e3356665a11b1ec1bd examples/fidget-cube-ideal-timeline.gid
12359f928f18e4a89ebd1444a0310b025931b17d lean-toolchain
6947e635197fbe4ffe12c98254b16bdd8a04aeba scripts/native-macos-deps.sh
026b97a2f7b1040ff084e0ccdb1dbf68dafa3b47 scripts/native-macos-env.sh
PINNED
  if [[ "$expected_revision" == absent ]]; then
    test ! -e "$dir/Progred/IdealRevision.lean"
  else
    test "$(git -C "$repo" hash-object --no-filters "$dir/Progred/IdealRevision.lean")" = "$expected_revision"
  fi
  test "$(cat "$dir/lean-toolchain")" = "leanprover/lean4:v4.34.0"
  (
    cd "$dir"
    source scripts/native-macos-env.sh > "$work/$label.env.private.log" 2>&1
    test "$(lean --version | cut -d, -f1)" = "Lean (version 4.34.0"
    # Same linked control object in both binaries. No alias header included
    # in the C backend itself, which invokes original official helpers.
    printf '%s-probe-build\n' "$label" > "$work/stage"
    # Probe uses macOS system headers outside the bundled Lean compiler sysroot.
    # Official LEAN_CC override preserves Lean include/ABI flags, but selects
    # the host SDK only for this test object. Generated Lean C stays unchanged.
    probe_cc=$(xcrun --sdk macosx --find clang)
    probe_sdk=$(xcrun --sdk macosx --show-sdk-path)
    test -x "$probe_cc"
    test -f "$probe_sdk/usr/include/inttypes.h"
    LEAN_CC="$probe_cc" "$PROGRED_MACOS_DEPS/lean/bin/leanc" -isysroot "$probe_sdk" -O2 -std=gnu11 -fPIC -DLEAN_EXPORTING -c "$src/copy_probe.c" -o "$work/$label-probe.o" > "$work/$label.probe-build.private.log" 2>&1
    # Verify the exact linked object actually defines all twelve wrappers and
    # the two Lean FFI control functions, without exposing symbol addresses.
    printf '%s-probe-object-definitions\n' "$label" > "$work/stage"
    nm -gU "$work/$label-probe.o" > "$work/$label.probe-defs.private.txt"
    for kind in array byte_array float_array; do
      for op in set uset fset push; do
        grep -Eq "[[:space:]]_pp_${kind}_${op}$" "$work/$label.probe-defs.private.txt"
      done
    done
    for op in begin end; do
      grep -Eq "[[:space:]]_progred_copy_probe_${op}$" "$work/$label.probe-defs.private.txt"
    done
    cp "$src/copy_probe.lean" Spike/IdealRevisionCopyProbe.lean
    printf '%s-exact-source-overlay\n' "$label" > "$work/stage"
    python3 - "$src/native_arena_overlay.json" <<'OVERLAY'
import hashlib,json,pathlib,sys
def blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
v=json.loads(pathlib.Path(sys.argv[1]).read_text())
if v["schema"]!=1 or v["structuralBase"]!="33299fdde8622334eb1ef04796e212c331391c2b":
    raise SystemExit("unexpected ownership overlay base")
files=v["source"]
if [f["path"] for f in files]!=["Progred/IdealTimelineRender.lean","native/field.c",
        "Progred/NativeRasterWorkspace.lean","Spike/IdealRevisionCopyProbe.lean"]:
    raise SystemExit("unexpected exact arena overlay paths")
for f in files:
    p=pathlib.Path(f["path"])
    if f["before"] is None:
        if p.exists() or set(f)!={"path","before","after","content"}:
            raise SystemExit("arena overlay new path invalid")
        raw=f["content"].encode("utf-8")
    else:
        original=p.read_bytes()
        if blob(original)!=f["before"]:
            raise SystemExit("arena overlay original blob mismatch")
        if "append" in f:
            if f["path"]!="native/field.c" or set(f)!={"path","before","after","append"}:
                raise SystemExit("arena overlay append invalid")
            raw=original+f["append"].encode("utf-8")
        else:
            s=original.decode("utf-8")
            for h in f["hunks"]:
                if s.count(h["before"])!=1:
                    raise SystemExit("arena overlay anchor mismatch")
                s=s.replace(h["before"],h["after"])
            raw=s.encode("utf-8")
    if blob(raw)!=f["after"]:
        raise SystemExit("arena overlay candidate blob mismatch")
    p.write_bytes(raw)
OVERLAY
    python3 - "$work/$label-probe.o" <<'LAKE'
import pathlib, json, sys
p=pathlib.Path("lakefile.lean")
with p.open("a") as f:
    # Lake's package extern_lib is included by both the static final link and
    # any intermediate precompiled-library/module dynamic link. The prior
    # exe-only object argument cannot supply an intermediate link if requested.
    f.write("\ntarget copyProbeObject pkg : System.FilePath := do\n  inputFile (System.FilePath.mk "+json.dumps(sys.argv[1])+") false\n")
    f.write("\nextern_lib libcopyprobe pkg := do\n  buildStaticLib (pkg.staticLibDir / nameToStaticLib \"copyprobe\") #[← copyProbeObject.fetch]\n")
    f.write("\nlean_exe ideal_revision_copy_probe where\n  root := `Spike.IdealRevisionCopyProbe\n  supportInterpreter := true\n")
LAKE
    printf '%s-control-build\n' "$label" > "$work/stage"
    lake -v build ideal_revision_copy_probe > "$work/$label.control-build.private.log" 2>&1
    printf '%s-control-native-arena-definitions\n' "$label" > "$work/stage"
    # Darwin nm -u (and -j) emits symbol names without a type/address
    # prefix. Explicit names-only output permits exact whole-symbol checks.
    nm -j -gU .lake/build/native/field.o > "$work/$label.arena-defs.private.txt"
    printf '%s-control-native-arena-references\n' "$label" > "$work/stage"
    # An extern declaration can be called directly by the renderer rather
    # than emitted as a wrapper in its declaring module (notably close).
    nm -j -u .lake/build/ir/Progred/NativeRasterWorkspace.c.o.export .lake/build/ir/Progred/IdealTimelineRender.c.o.export > "$work/$label.arena-refs.private.txt"
    if grep -Eq 'pp_(array|byte_array|float_array)_' "$work/$label.arena-refs.private.txt"; then exit 2; fi
    for op in create seen write seed snapshot stats close; do
      if ! grep -Fxq "_progred_owned_raster_${op}" "$work/$label.arena-defs.private.txt"; then
        printf 'Missing native arena definition: progred_owned_raster_%s\n' "$op"; exit 2
      fi
      if ! grep -Fxq "_progred_owned_raster_${op}" "$work/$label.arena-refs.private.txt"; then
        printf 'Missing control generated reference: progred_owned_raster_%s\n' "$op"; exit 2
      fi
    done
    printf '%s-control-unwrapped-renderer-refs\n' "$label" > "$work/stage"
    nm -u .lake/build/ir/Progred/IdealTimelineRender.c.o.export > "$work/$label.control-refs.private.txt"
    if grep -Eq 'pp_(array|byte_array|float_array)_' "$work/$label.control-refs.private.txt"; then exit 2; fi
    printf '%s-control-static-probe-link\n' "$label" > "$work/stage"
    otool -L .lake/build/bin/ideal_revision_copy_probe > "$work/$label.control-libs.private.txt"
    if grep -q 'libcopyprobe' "$work/$label.control-libs.private.txt"; then exit 2; fi
    cp .lake/build/bin/ideal_revision_copy_probe "$work/$label-control"
    printf '%s-control-run\n' "$label" > "$work/stage"
    .lake/build/bin/ideal_revision_copy_probe structural > "$work/$label.control.private.out" 2> "$work/$label.control.private.err"
    printf '%s-disabled-native-fallback\n' "$label" > "$work/stage"
    PROGRED_DISABLE_OWNED_RASTER=1 .lake/build/bin/ideal_revision_copy_probe structural --pure-fallback > "$work/$label.fallback.private.out" 2> "$work/$label.fallback.private.err"
    printf '%s-control-emitted-inspection\n' "$label" > "$work/stage"
    python3 "$src/inspect_emitted.py" .lake/build/ir/Progred "$work/$label.emitted-before.private.json"
    # Rebuild generated native objects only: Lean definitions / C output
    # must be unchanged. This setting is part of Lake C artifact trace.
    python3 - "$src/copy_probe.h" <<'LAKE'
import pathlib, json, sys
p=pathlib.Path("lakefile.lean")
s=p.read_text()
anchor="lean_lib Progred\n"
if s.count(anchor)!=1:
    raise SystemExit("unexpected actual library target")
s=s.replace(anchor,"lean_lib Progred where\n  moreLeancArgs := #[\"-include\", "+json.dumps(sys.argv[1])+"]\n")
p.write_text(s)
LAKE
    printf '%s-wrapped-build\n' "$label" > "$work/stage"
    lake -v build ideal_revision_copy_probe > "$work/$label.wrapped-build.private.log" 2>&1
    printf '%s-wrapped-emitted-inspection\n' "$label" > "$work/stage"
    python3 "$src/inspect_emitted.py" .lake/build/ir/Progred "$work/$label.emitted-after.private.json"
    printf '%s-emitted-identity\n' "$label" > "$work/stage"
    cmp -s "$work/$label.emitted-before.private.json" "$work/$label.emitted-after.private.json"
    # Actual generated ownership/ABI and symbol check, not just assumed
    # macro hit. Inspect local C and symbols before interpreting counts.
    printf '%s-wrapped-static-probe-link\n' "$label" > "$work/stage"
    otool -L .lake/build/bin/ideal_revision_copy_probe > "$work/$label.wrapped-libs.private.txt"
    if grep -q 'libcopyprobe' "$work/$label.wrapped-libs.private.txt"; then exit 2; fi
    printf '%s-wrapped-binary-symbols\n' "$label" > "$work/stage"
    nm .lake/build/bin/ideal_revision_copy_probe > "$work/$label.symbols.private.txt"
    printf '%s-wrapped-probe-symbol\n' "$label" > "$work/stage"
    grep -q 'pp_byte_array_set' "$work/$label.symbols.private.txt"
    # Actual Lean module object references, not merely linked probe symbols.
    printf '%s-wrapped-renderer-object-symbols\n' "$label" > "$work/stage"
    nm -u .lake/build/ir/Progred/IdealTimelineRender.c.o.export > "$work/$label.renderer-refs.private.txt"
    printf '%s-wrapped-renderer-probe-references\n' "$label" > "$work/stage"
    grep -Eq 'pp_(array|byte_array|float_array)_' "$work/$label.renderer-refs.private.txt"
    printf '%s-wrapped-native-arena-object-symbols\n' "$label" > "$work/stage"
    nm -j -u .lake/build/ir/Progred/NativeRasterWorkspace.c.o.export > "$work/$label.arena-wrapped-module-refs.private.txt"
    nm -j -u .lake/build/ir/Progred/NativeRasterWorkspace.c.o.export .lake/build/ir/Progred/IdealTimelineRender.c.o.export > "$work/$label.arena-wrapped-refs.private.txt"
    printf '%s-wrapped-native-arena-references\n' "$label" > "$work/stage"
    for op in create seen write seed snapshot stats close; do
      if ! grep -Fxq "_progred_owned_raster_${op}" "$work/$label.arena-wrapped-refs.private.txt"; then
        printf 'Missing wrapped generated reference: progred_owned_raster_%s\n' "$op"; exit 2
      fi
    done
    grep -Eq 'pp_(array|byte_array)_' "$work/$label.arena-wrapped-module-refs.private.txt"
    if [[ "$label" != baseline ]]; then
      printf '%s-wrapped-revision-object-symbols\n' "$label" > "$work/stage"
      nm -u .lake/build/ir/Progred/IdealRevision.c.o.export > "$work/$label.packed-refs.private.txt"
      printf '%s-wrapped-revision-probe-references\n' "$label" > "$work/stage"
      grep -Eq 'pp_(byte_array|float_array)_' "$work/$label.packed-refs.private.txt"
    fi
    printf '%s-wrapped-run\n' "$label" > "$work/stage"
    .lake/build/bin/ideal_revision_copy_probe structural --wrapped > "$work/$label.wrapped.private.out" 2> "$work/$label.wrapped.private.err"
  )
done
printf 'aggregate\n' > "$work/stage"
python3 "$src/native_arena_aggregate.py" "$work" "$out"
printf 'All diagnostic cases complete; sanitized aggregate only.\n'
