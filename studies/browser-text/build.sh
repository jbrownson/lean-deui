#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sdk="$PWD/../wasm-port/emsdk/upstream/emscripten"
export EM_CONFIG="$PWD/../wasm-port/emsdk/local-config.py" EMCC_CORES=1
mkdir -p out
"$sdk/emcc" probe.c --js-library library.js --no-entry \
 -O2 -pthread -fwasm-exceptions -sASSERTIONS=2 -sPTHREADS_DEBUG=1 -sPTHREAD_POOL_SIZE=2 -sPTHREAD_POOL_SIZE_STRICT=2 \
 -sENVIRONMENT=web,worker -sERROR_ON_UNDEFINED_SYMBOLS=1 -sEXIT_RUNTIME=0 \
 -sEXPORTED_FUNCTIONS=_deui_browser_probe,_deui_browser_probe_start,_deui_browser_probe_poll \
 -sINCOMING_MODULE_JS_API=noInitialRun,mainScriptUrlOrBlob,locateFile,print,printErr,onRuntimeInitialized,onAbort \
 -o out/probe.js
cp core.js out/
ls -lh out/
