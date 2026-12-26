#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
mkdir -p aot-spike
if [ ! -d aot-spike/libuv ];then
 git clone --depth 1 --branch v1.48.0 https://github.com/libuv/libuv.git aot-spike/libuv
 python3 - <<'PY'
p='aot-spike/libuv/CMakeLists.txt';s=open(p).read();a='if(CMAKE_SYSTEM_NAME STREQUAL "Linux")\n  list(APPEND uv_defines';assert a in s;s=s.replace(a,'if(CMAKE_SYSTEM_NAME STREQUAL "Emscripten")\n  list(APPEND uv_sources src/unix/no-proctitle.c)\nendif()\n\n'+a,1);open(p,'w').write(s)
PY
fi
: "${CMAKE:=cmake}"
export EM_CONFIG="$PWD/emsdk/local-config.py" EMCC_CORES=2
"$CMAKE" -S aot-spike/libuv -B aot-spike/libuv-build -DCMAKE_BUILD_TYPE=Release -DLIBUV_BUILD_TESTS=OFF -DLIBUV_BUILD_SHARED=OFF -DCMAKE_AR="$PWD/emsdk/upstream/emscripten/emar" -DCMAKE_TOOLCHAIN_FILE="$PWD/emsdk/upstream/emscripten/cmake/Modules/Platform/Emscripten.cmake" -DCMAKE_POSITION_INDEPENDENT_CODE=ON -DCMAKE_C_FLAGS='-pthread -fwasm-exceptions'
"$CMAKE" --build aot-spike/libuv-build -j2
