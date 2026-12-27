#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
root="$PWD"; repo="$(cd ../.. && pwd)"
tp="$root/text-port"; work="$tp/parity-build"; ev="$work/evidence"
sdk="$root/emsdk/upstream/emscripten"
cc="$sdk/emcc"; cxx="$sdk/em++"; ar="$sdk/emar"
export EM_CONFIG="$root/emsdk/local-config.py" EMCC_CORES=1 NODE_OPTIONS='--max-old-space-size=2048'
export LC_ALL=C
mkdir -p "$work"/{deps,build,native,wasm,data,evidence,generated/project/assets,generated/text-port}
nflags=(-O2 -DNDEBUG -pthread -fPIC -ffp-contract=off)
wflags=("${nflags[@]}" -fwasm-exceptions)
# The dependency source commits are independently pinned, not current HEAD.
checkout() {
  local url="$1" tag="$2" sha="$3" dest="$4"
  if [ ! -d "$dest/.git" ]; then
    GIT_LFS_SKIP_SMUDGE=1 git clone --depth 1 --branch "$tag" "$url" "$dest"
  fi
  test "$(git -C "$dest" rev-parse HEAD)" = "$sha"
}
hb="$work/deps/harfbuzz"; icurepo="$work/deps/icu"; icu="$icurepo/icu4c/source"
checkout https://github.com/harfbuzz/harfbuzz.git 10.2.0 7b27c8edd46c674e01dd226fa9e1aa7549f5c436 "$hb"
checkout https://github.com/unicode-org/icu.git release-76-1 8eca245c7484ac6cc179e3e5f7c1ea7680810f39 "$icurepo"
test "$(git -C "$icurepo" hash-object KEYS)" = 9523c0beaf609fc2c276dd8b4478c9471a9bbdec
# Verify actual asset against SIGNED official checksum manifest and detached
# archive signature, with trusted keys from exact pinned ICU release commit.
# Digest is read from the authenticated manifest, never guessed/hard-coded.
release=https://github.com/unicode-org/icu/releases/download/release-76-1
asset=icu4c-76_1-data-bin-l.zip
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
mkdir -m 700 "$tmp/gnupg"
gpg --batch --homedir "$tmp/gnupg" --import "$icurepo/KEYS"
gpg --batch --homedir "$tmp/gnupg" --export > "$tmp/icu-release-keys.gpg"
for f in "$asset" "$asset.asc" SHASUM512.txt SHASUM512.txt.asc; do
  curl --proto '=https' -fL --retry 3 -o "$tmp/$f" "$release/$f"
done
gpgv --homedir "$tmp/gnupg" --keyring "$tmp/icu-release-keys.gpg" --status-fd 1 "$tmp/SHASUM512.txt.asc" "$tmp/SHASUM512.txt" | tee "$ev/icu-checksum-signature.log"
gpgv --homedir "$tmp/gnupg" --keyring "$tmp/icu-release-keys.gpg" --status-fd 1 "$tmp/$asset.asc" "$tmp/$asset" | tee "$ev/icu-data-signature.log"
grep -q 'VALIDSIG' "$ev/icu-checksum-signature.log"
grep -q 'VALIDSIG' "$ev/icu-data-signature.log"
python3 - "$tmp" "$work/data" "$ev" <<'PY'
import hashlib,json,pathlib,re,sys,zipfile
tmp,out,ev=map(pathlib.Path,sys.argv[1:])
name='icu4c-76_1-data-bin-l.zip'
lines=[m for line in (tmp/'SHASUM512.txt').read_text().splitlines()
       if (m:=re.fullmatch(r'([0-9A-Fa-f]{128})\s+\*?(.+)',line.strip()))
       and m[2] in (name,'./'+name)]
assert len(lines)==1, 'expected exactly one signed checksum for ICU asset'
expected=lines[0][1].lower()
actual=hashlib.sha512((tmp/name).read_bytes()).hexdigest()
assert actual==expected,'ICU signed release data SHA512 mismatch'
with zipfile.ZipFile(tmp/name) as z:
    paths=[p for p in z.namelist() if pathlib.PurePosixPath(p).name=='icudt76l.dat']
    assert len(paths)==1,paths
    payload=z.read(paths[0])
assert len(payload)>32 and payload[2:4]==bytes([0xda,0x27]),'not common ICU data'
(out/'icudt76l.dat').write_bytes(payload)
info={'asset': name, 'signed_sha512':expected,'sha512':actual,
      'dat_bytes':len(payload),'dat_sha256':hashlib.sha256(payload).hexdigest()}
(ev/'icu-data.json').write_text(json.dumps(info,indent=2)+'\n')
print(info)
PY
cp "$tmp/SHASUM512.txt" "$ev/icu-official-SHASUM512.txt"
data="$work/data/icudt76l.dat"; bytes="$(stat -c%s "$data")"
# Build both platforms' pinned HB and ICU, with identical font/Unicode defaults.
hbopts=(-DHB_BUILD_UTILS=OFF -DHB_BUILD_SUBSET=OFF -DHB_HAVE_FREETYPE=OFF
 -DHB_HAVE_CAIRO=OFF -DHB_HAVE_GRAPHITE2=OFF -DHB_HAVE_GLIB=OFF -DHB_HAVE_ICU=OFF
 -DHB_HAVE_GOBJECT=OFF -DHB_HAVE_INTROSPECTION=OFF -DCMAKE_BUILD_TYPE=Release
 -DCMAKE_POSITION_INDEPENDENT_CODE=ON)
cmake -S "$hb" -B "$work/build/hb-native" "${hbopts[@]}" -DBUILD_SHARED_LIBS=ON \
 -DCMAKE_C_FLAGS="${nflags[*]}" -DCMAKE_CXX_FLAGS="${nflags[*]}"
cmake --build "$work/build/hb-native" --target harfbuzz -j2
# CMake's Linux shared library version symlink varies by version. Native uses
# exact libharfbuzz.so.0 name; use a private symlink if CMake didn't provide it.
if [ ! -e "$work/build/hb-native/libharfbuzz.so.0" ]; then
  test -e "$work/build/hb-native/libharfbuzz.so"
  ln -s libharfbuzz.so "$work/build/hb-native/libharfbuzz.so.0"
fi
# HarfBuzz deliberately appends -fno-exceptions. Keep that policy; select
# Wasm SjLj explicitly so the Emscripten driver never inserts JS SjLj.
# Other Wasm code and final link still use -fwasm-exceptions.
hbwflags=("${nflags[@]}" -sSUPPORT_LONGJMP=wasm)
cmake -S "$hb" -B "$work/build/hb-wasm" "${hbopts[@]}" -DBUILD_SHARED_LIBS=OFF \
 -DCMAKE_TOOLCHAIN_FILE="$sdk/cmake/Modules/Platform/Emscripten.cmake" \
 -DCMAKE_AR="$ar" -DCMAKE_C_FLAGS="${hbwflags[*]}" -DCMAKE_CXX_FLAGS="${hbwflags[*]}"
cmake --build "$work/build/hb-wasm" --target harfbuzz -j2
test -s "$work/build/hb-wasm/libharfbuzz.a"
# ICU common/sources.txt is upstream release's build list (not a guessed glob).
icuflags=(-std=c++17 -DU_STATIC_IMPLEMENTATION=1 -DU_USING_ICU_NAMESPACE=0
 -DU_NO_DEFAULT_INCLUDE_UTF_HEADERS=1 -DUNISTR_FROM_CHAR_EXPLICIT=explicit
 -DUNISTR_FROM_STRING_EXPLICIT=explicit -I"$icu/common")
build_icu(){
  local compiler="$1" dest="$2"; shift 2
  local f
  mkdir -p "$dest"
  while IFS= read -r f || [ -n "$f" ]; do
    [ -n "$f" ] || continue
    test -f "$icu/common/$f"
    echo "ICU $(basename "$dest") $f"
    "$compiler" "$@" "${icuflags[@]}" -DU_COMMON_IMPLEMENTATION=1 \
      -c "$icu/common/$f" -o "$dest/${f%.cpp}.o"
  done < "$icu/common/sources.txt"
  "$compiler" "$@" "${icuflags[@]}" -c "$icu/stubdata/stubdata.cpp" -o "$dest/stubdata.o"
}
build_icu c++ "$work/build/icu-native" "${nflags[@]}"
c++ -shared -Wl,--no-undefined -Wl,-soname,libicuuc.so.76 \
 "$work/build/icu-native/"*.o -pthread -ldl -lm -o "$work/build/libicuuc.so.76"
build_icu "$cxx" "$work/build/icu-wasm" "${wflags[@]}"
"$ar" rcs "$work/build/libicucommon.a" "$work/build/icu-wasm/"*.o
# Prepare exact current checked-out native text source, with actual project fonts,
# in isolated generation tree. Reuse historical prepare.py without rewriting it.
gen="$work/generated/text-port"
cp "$tp/prepare.py" "$gen/prepare.py"
cp "$repo/native/text.c" "$repo/native/text.h" "$gen/"
cp "$repo/assets/NotoSans-Regular.ttf" "$repo/assets/NotoSansMono-Regular.ttf" "$work/generated/project/assets/"
if [ -f "$repo/assets/NotoSans-SemiBold.ttf" ]; then
  cp "$repo/assets/NotoSans-SemiBold.ttf" "$work/generated/project/assets/"
fi
python3 "$gen/prepare.py"
# Direct-link adapter explicitly refuses ICU failures; original native_dynamic
# baseline retains native behavior. Missing ICU data must not produce fallback.
python3 - "$gen/text-static.c" <<'PY'
import sys,pathlib
p=pathlib.Path(sys.argv[1]);s=p.read_text()
needle='  if (it == NULL || U_FAILURE(err)) {\n'
assert s.count(needle)==1
p.write_text(s.replace(needle,needle+'    dt_die("ICU break iterator/data failed");\n',1))
PY
mkdir -p "$work/build/include"
ln -sfn "$hb/src" "$work/build/include/harfbuzz"
inc=(-I"$work/build/include" -I"$icu/common" -I"$gen")
assets="$work/generated/project/assets"
sha256sum "$gen/text.c" "$gen/text-static.c" "$assets/"*.ttf "$data" > "$ev/source-and-data-sha256.txt"
# Native comparison uses the actual official desktop-version Lean C runtime.
native="$work/lean-native"
# Same native pinned ICU SO has stub symbol + actual installed release data.
# Native direct adapter links it and pinned HB directly; native original text
# resolves same SOs via native dlopen. Both use actual Lean String/Array ABI.
for variant in dynamic direct; do
  if [ "$variant" = dynamic ]; then
    src="$gen/text.c"
    fontdefs=(-DDEUI_FONT_SANS="\"$assets/NotoSans-Regular.ttf\"" -DDEUI_FONT_MONO="\"$assets/NotoSansMono-Regular.ttf\"")
    if [ -f "$assets/NotoSans-SemiBold.ttf" ]; then fontdefs+=(-DDEUI_FONT_STRONG="\"$assets/NotoSans-SemiBold.ttf\""); fi
  else
    src="$gen/text-static.c"; fontdefs=()
  fi
  cc "${nflags[@]}" "${inc[@]}" -I"$native/include" -DU_STATIC_IMPLEMENTATION=1 \
   "${fontdefs[@]}" -c "$src" -o "$work/build/text-$variant.o"
  cc "${nflags[@]}" "${inc[@]}" -I"$native/include" -DU_STATIC_IMPLEMENTATION=1 \
   -c "$tp/web-text.c" -o "$work/build/web-text-native.o"
  cc "${nflags[@]}" "${inc[@]}" -I"$native/include" -DU_STATIC_IMPLEMENTATION=1 \
   -DTEXT_DATA_BYTES="$bytes" -c "$tp/parity-probe.c" -o "$work/build/probe-native.o"
  cc "$work/build/probe-native.o" "$work/build/web-text-native.o" "$work/build/text-$variant.o" \
   -L"$work/build" -l:libicuuc.so.76 -L"$work/build/hb-native" -l:libharfbuzz.so.0 \
   -L"$native/lib/lean" -l:libleanshared.so -pthread -ldl -lm \
   -Wl,-rpath,"$work/build:$work/build/hb-native:$native/lib/lean:$native/lib" \
   -o "$work/native/$variant"
done
# Corrected 32-bit runtime object: same fix from verified historical browser CI;
# no Lean compiler or generated editor modules required.
fork="$work/deps/lean4-cauli"
if [ ! -d "$fork/.git" ]; then
  git clone --depth 1 --no-checkout --branch reinstate-wasm https://github.com/cauli/lean4.git "$fork"
  git -C "$fork" sparse-checkout init --cone
  git -C "$fork" sparse-checkout set src
  git -C "$fork" fetch --depth 1 origin 5d697411f611214daee70d86b50613b25370d187
  git -C "$fork" checkout --detach 5d697411f611214daee70d86b50613b25370d187
fi
test "$(git -C "$fork" rev-parse HEAD)" = 5d697411f611214daee70d86b50613b25370d187
git -C "$fork" apply --check "$root/aot-spike/string-list-nil.patch"
git -C "$fork" apply "$root/aot-spike/string-list-nil.patch"
rt="$work/lean-wasm"
"$cxx" -I"$rt/include" -I"$fork/src" -DLEAN_MULTI_THREAD -DLEAN_EMSCRIPTEN -DLEAN_EXPORTING \
 '-DLEAN_BUILD_TYPE="Release"' -DNDEBUG -std=c++20 -O3 -pthread -fwasm-exceptions -fPIC \
 -c "$fork/src/runtime/object.cpp" -o "$work/build/object.cpp.o"
cp "$rt/lib/lean/libleanrt.a" "$work/build/libleanrt-fixed.a"
"$sdk/../bin/llvm-ar" rcs "$work/build/libleanrt-fixed.a" "$work/build/object.cpp.o"
# Pinned libuv, same reviewed patch as existing recovery/build-libuv.sh.
uv="$work/deps/libuv"
checkout https://github.com/libuv/libuv.git v1.48.0 e9f29cb984231524e3931aa0ae2c5dae1a32884e "$uv"
python3 - "$uv/CMakeLists.txt" <<'PY'
import pathlib,sys
p=pathlib.Path(sys.argv[1]);s=p.read_text()
a='if(CMAKE_SYSTEM_NAME STREQUAL "Linux")\n  list(APPEND uv_defines'
assert a in s
p.write_text(s.replace(a,'if(CMAKE_SYSTEM_NAME STREQUAL "Emscripten")\n  list(APPEND uv_sources src/unix/no-proctitle.c)\nendif()\n\n'+a,1))
PY
cmake -S "$uv" -B "$work/build/uv" -DCMAKE_BUILD_TYPE=Release -DLIBUV_BUILD_TESTS=OFF -DLIBUV_BUILD_SHARED=OFF \
 -DCMAKE_AR="$ar" -DCMAKE_TOOLCHAIN_FILE="$sdk/cmake/Modules/Platform/Emscripten.cmake" \
 -DCMAKE_POSITION_INDEPENDENT_CODE=ON -DCMAKE_C_FLAGS='-pthread -fwasm-exceptions'
cmake --build "$work/build/uv" -j2
# True Wasm C bridge+text adapter+probe; link strict and fail on undefined
# symbols rather than letting the JS runtime silently install stubs.
for src in "$gen/text-static.c" "$tp/web-text.c" "$tp/parity-probe.c"; do
  "$cc" "${wflags[@]}" "${inc[@]}" -I"$rt/include" -DU_STATIC_IMPLEMENTATION=1 \
   -DLEAN_EMSCRIPTEN -DTEXT_DATA_BYTES="$bytes" -c "$src" \
   -o "$work/build/$(basename "$src" .c)-wasm.o"
done
libs="$rt/lib/lean"
"$cxx" --no-entry "$work/build/text-static-wasm.o" "$work/build/web-text-wasm.o" "$work/build/parity-probe-wasm.o" \
 -Wl,--start-group "$work/build/hb-wasm/libharfbuzz.a" "$work/build/libicucommon.a" \
 "$work/build/libleanrt-fixed.a" "$libs/libInit.a" "$libs/libStd.a" "$libs/libLean.a" "$libs/libleancpp.a" \
 "$work/build/uv/libuv.a" -Wl,--end-group \
 -pthread -fwasm-exceptions -O1 -ldl -sMAIN_MODULE=2 -sERROR_ON_UNDEFINED_SYMBOLS=1 \
 -sENVIRONMENT=web,worker \
 -sINCOMING_MODULE_JS_API=print,printErr,locateFile,mainScriptUrlOrBlob,noInitialRun,onRuntimeInitialized,onAbort,onExit \
 -sEXIT_RUNTIME=0 -sFORCE_FILESYSTEM=1 -sPTHREAD_POOL_SIZE=2 \
 -sINITIAL_MEMORY=134217728 -sMAXIMUM_MEMORY=1073741824 -sALLOW_MEMORY_GROWTH=1 \
 -sSTACK_SIZE=16777216 \
 -sEXPORTED_FUNCTIONS=_deui_probe_run,_deui_probe_bad_data,_deui_web_text_install,_deui_web_outline \
 --preload-file "$data@/icudt76l.dat" -o "$work/wasm/probe.js"
test -s "$work/wasm/probe.wasm"
ls -lh "$work/wasm"
