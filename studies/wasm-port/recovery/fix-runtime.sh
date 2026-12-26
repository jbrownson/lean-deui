#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
if [ ! -d lean4-cauli ];then
 git clone --depth 1 --no-checkout --branch reinstate-wasm https://github.com/cauli/lean4.git lean4-cauli
 git -C lean4-cauli sparse-checkout init --cone
 git -C lean4-cauli sparse-checkout set src docker-wasm .github/workflows
 git -C lean4-cauli fetch --depth 1 origin 5d697411f611214daee70d86b50613b25370d187
 git -C lean4-cauli checkout --detach 5d697411f611214daee70d86b50613b25370d187
fi
if git -C lean4-cauli apply --check "$PWD/aot-spike/string-list-nil.patch";then git -C lean4-cauli apply "$PWD/aot-spike/string-list-nil.patch";fi
export EM_CONFIG="$PWD/emsdk/local-config.py" EMCC_CORES=2
mkdir -p aot-spike/runtime-fixed
emsdk/upstream/emscripten/em++ -I "$PWD/toolchain-wasm/include" -I "$PWD/lean4-cauli/src" -DLEAN_MULTI_THREAD -DLEAN_EMSCRIPTEN -DLEAN_EXPORTING '-DLEAN_BUILD_TYPE="Release"' -DNDEBUG -std=c++20 -O3 -pthread -fwasm-exceptions -fPIC -c lean4-cauli/src/runtime/object.cpp -o aot-spike/runtime-fixed/object.cpp.o
cp toolchain-wasm/lib/lean/libleanrt.a aot-spike/runtime-fixed/libleanrt.a
emsdk/upstream/bin/llvm-ar rcs aot-spike/runtime-fixed/libleanrt.a aot-spike/runtime-fixed/object.cpp.o
