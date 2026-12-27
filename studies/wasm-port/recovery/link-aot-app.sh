#!/usr/bin/env bash
# Run alone (no concurrent big links). Requires successful complete build32 --emit-c
# and compile-objects.py. Slim core exports plus all generated project functions.
set -eu
cd "$(dirname "$0")/.."
export EM_CONFIG="$PWD/emsdk/local-config.py" EMCC_CORES=1 NODE_OPTIONS='--max-old-space-size=2500'
test -f aot-spike/obj/Progred.WasmExecutable.o
mkdir -p aot-spike/app
text_backend=$(cat project/wasm-text-backend)
text_objs=();text_link=()
case "$text_backend" in
 fallback)
   rm -f aot-spike/app/browser-text.json browser-spike/browser-text-core.js ;;
 browser)
   "$PWD/emsdk/upstream/emscripten/emcc" -I "$PWD/toolchain-wasm/include" -DLEAN_EMSCRIPTEN -pthread -fwasm-exceptions -fPIC -O2 \
    -c ../browser-text/lean-bridge.c -o aot-spike/browser-text.o
   text_objs=(aot-spike/browser-text.o)
   text_link=(--js-library ../browser-text/library.js)
   python3 recovery/browser-text-assets.py ;;
 *) echo "Unknown text backend: $text_backend" >&2; exit 2;;
esac
export PROGRED_LINK_TEXT="$text_backend"
cc=emsdk/upstream/emscripten/emcc;cpp=emsdk/upstream/emscripten/em++;libs=toolchain-wasm/lib/lean
"$cc" -I "$PWD/toolchain-wasm/include" -DLEAN_EMSCRIPTEN -pthread -fwasm-exceptions -O2 -c aot-spike/save-stub.c -o aot-spike/save-stub.o
python3 - <<'PY'
from pathlib import Path
import subprocess,os
p=Path('.');ex=set((p/'lean4-cauli/src/emscripten-exports-slim.txt').read_text().splitlines())
ex.discard('_main')
for f in (p/'aot-spike/obj').glob('*.o'):
 s=subprocess.check_output([str(p/'emsdk/upstream/bin/llvm-nm'),'--defined-only','--extern-only',str(f)],text=True)
 for l in s.splitlines():
  a=l.split()
  if len(a)>=3 and a[-1].startswith(('l_','initialize_','runtime_initialize_','progred_')):ex.add('_'+a[-1])
ex.update(['_progred_release_result','_progred_start','_progred_step','_initialize_Progred_WasmExecutable','_lean_init_task_manager_using','_lean_initialize_runtime_module','_lean_init_search_path','_lean_enable_initializer_execution','_lean_io_mark_end_initialization','_lean_io_result_show_error','_lean_mk_string','_free','_malloc','_emscripten_runtime_keepalive_push'])
if os.environ['PROGRED_LINK_TEXT']=='browser':
 ex.update('_'+s for s in ['deui_text_width','deui_text_height','deui_text_rise','deui_text_carets','deui_text_breaks','deui_browser_text_ready'])
(p/'aot-spike/app/exports.txt').write_text('\n'.join(sorted(ex))+'\n')
print('export symbol count',len(ex))
PY
"$cpp" --no-entry aot-spike/obj/*.o aot-spike/save-stub.o aot-spike/fixed-shell/shell.o "${text_objs[@]}" "${text_link[@]}" \
 -Wl,--start-group "$libs/libleancpp.a" "$libs/libInit.a" "$libs/libStd.a" "$libs/libLean.a" aot-spike/runtime-fixed/libleanrt.a aot-spike/libuv-build/libuv.a -Wl,--end-group \
 -pthread -fwasm-exceptions -O1 --profiling-funcs -lnodefs.js -sEXIT_RUNTIME=1 -sMAIN_MODULE=2 -sERROR_ON_UNDEFINED_SYMBOLS=0 \
 "-sEXPORTED_FUNCTIONS=@$PWD/aot-spike/app/exports.txt" \
 -sEXPORTED_RUNTIME_METHODS=ccall,callMain,FS,ENV,getValue,setValue,stringToNewUTF8,UTF8ToString \
 -sSTACK_SIZE=16777216 -sINITIAL_MEMORY=67108864 -sMAXIMUM_MEMORY=4294967296 -sPTHREAD_POOL_SIZE=4 -sALLOW_MEMORY_GROWTH=1 \
 -sINCOMING_MODULE_JS_API=print,printErr,setStatus,locateFile,mainScriptUrlOrBlob,INITIAL_MEMORY,wasmMemory,wasmBinary,noInitialRun,preRun,onRuntimeInitialized,onAbort,onExit,arguments,ENV \
 -sEXCEPTION_STACK_TRACES=1 -o aot-spike/app/lean.js
# Static worker now supplies verified raw bytes through the standard
# incoming Module API. Fail before packaging if glue omits that contract.
python3 - <<'PY'
from pathlib import Path
import re
s=Path('aot-spike/app/lean.js').read_text()
assert re.search(r'\bwasmBinary\s*=\s*Module(?:\["wasmBinary"\]|\.wasmBinary)',s), 'Emscripten glue missing Module.wasmBinary assignment'
assert re.search(r'\binstantiateAsync\(\s*wasmBinary\s*,\s*wasmBinaryFile\s*,',s), 'Unexpected Emscripten main instantiate path'
print('Verified Emscripten incoming wasmBinary hook')
PY
printf '{"type":"commonjs"}\n' >aot-spike/app/package.json
ls -lh aot-spike/app/lean.*
