#!/usr/bin/env bash
# Run sequentially. Matching SDK, patched runtime and libuv are required.
set -eu
cd "$(dirname "$0")/.."
export EM_CONFIG="$PWD/emsdk/local-config.py" EMCC_CORES=2 NODE_OPTIONS='--max-old-space-size=2048'
cpp=emsdk/upstream/emscripten/em++; cc=emsdk/upstream/emscripten/emcc; libs=toolchain-wasm/lib/lean
"$cc" -I "$PWD/toolchain-wasm/include" -DLEAN_EMSCRIPTEN -O2 -pthread -fwasm-exceptions -c aot-spike/runtime-fixed/string_list_regression.c -o aot-spike/runtime-fixed/string_list_regression_wasm.o
printf '{"type":"commonjs"}\n' >aot-spike/runtime-fixed/package.json
for variant in before after;do
 rt="$libs/libleanrt.a";[ "$variant" != after ] || rt=aot-spike/runtime-fixed/libleanrt.a
 "$cpp" aot-spike/runtime-fixed/string_list_regression_wasm.o -Wl,--start-group "$rt" "$libs/libleancpp.a" "$libs/libInit.a" "$libs/libLean.a" "$libs/libStd.a" aot-spike/libuv-build/libuv.a -Wl,--end-group -pthread -fwasm-exceptions -O2 -ldl -sERROR_ON_UNDEFINED_SYMBOLS=0 -sEXIT_RUNTIME=1 -sMAIN_MODULE=2 -sPTHREAD_POOL_SIZE=2 -sSTACK_SIZE=16777216 -sINITIAL_MEMORY=67108864 -sMAXIMUM_MEMORY=4294967296 -sALLOW_MEMORY_GROWTH=1 -o "aot-spike/runtime-fixed/wasm-regression-$variant.js"
 set +e
 timeout 30s node "aot-spike/runtime-fixed/wasm-regression-$variant.js" > "aot-spike/runtime-fixed/wasm-regression-$variant.log" 2>&1
 code=$?
 set -e
 cat "aot-spike/runtime-fixed/wasm-regression-$variant.log"
 if [ "$variant" = before ];then test "$code" -eq 1;else test "$code" -eq 0;fi
done
