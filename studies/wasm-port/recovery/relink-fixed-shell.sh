#!/usr/bin/env bash
# Serialize this heavy link with other expensive processes.
set -eu
cd "$(dirname "$0")/.."
export EM_CONFIG="$PWD/emsdk/local-config.py" EMCC_CORES=1 NODE_OPTIONS='--max-old-space-size=2500'
mkdir -p aot-spike/fixed-shell
printf '#define LEAN_GITHASH "5d697411f611214daee70d86b50613b25370d187"\n' > aot-spike/fixed-shell/githash.h
printf '{"type":"commonjs"}\n' > aot-spike/fixed-shell/package.json
cpp=emsdk/upstream/emscripten/em++; libs=toolchain-wasm/lib/lean
flags=(-I "$PWD/toolchain-wasm/include" -I "$PWD/lean4-cauli/src" -I "$PWD/aot-spike/fixed-shell" -DLEAN_MULTI_THREAD -DLEAN_EMSCRIPTEN -DLEAN_EXPORTING '-DLEAN_BUILD_TYPE="Release"' -DNDEBUG -std=c++20 -O3 -pthread -fwasm-exceptions -fPIC)
"$cpp" "${flags[@]}" -c lean4-cauli/src/util/shell.cpp -o aot-spike/fixed-shell/shell.o
"$cpp" "${flags[@]}" -c lean4-cauli/src/shell/lean.cpp -o aot-spike/fixed-shell/main.o
# Slim export manifest retains mandatory boxed externs, dramatically reduces JS glue.
"$cpp" aot-spike/fixed-shell/main.o aot-spike/fixed-shell/shell.o \
 -Wl,--start-group "$libs/libleancpp.a" "$libs/libInit.a" "$libs/libStd.a" "$libs/libLean.a" aot-spike/runtime-fixed/libleanrt.a aot-spike/libuv-build/libuv.a -Wl,--end-group \
 -pthread -fwasm-exceptions -O1 --profiling-funcs -lnodefs.js -sEXIT_RUNTIME=1 -sMAIN_MODULE=2 -sERROR_ON_UNDEFINED_SYMBOLS=0 \
 "-sEXPORTED_FUNCTIONS=@$PWD/lean4-cauli/src/emscripten-exports-slim.txt" \
 -sEXPORTED_RUNTIME_METHODS=ccall,callMain,FS,ENV,getValue,setValue,stringToNewUTF8,UTF8ToString \
 -sSTACK_SIZE=16777216 -sINITIAL_MEMORY=67108864 -sMAXIMUM_MEMORY=4294967296 -sPTHREAD_POOL_SIZE=4 -sALLOW_MEMORY_GROWTH=1 \
 -sINCOMING_MODULE_JS_API=print,printErr,setStatus,locateFile,mainScriptUrlOrBlob,INITIAL_MEMORY,wasmMemory,noInitialRun,preRun,onRuntimeInitialized,onAbort,onExit,arguments,ENV \
 -sEXCEPTION_STACK_TRACES=1 -o aot-spike/fixed-shell/lean.js
ls -lh aot-spike/fixed-shell/lean.*
