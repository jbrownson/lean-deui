#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
mkdir -p emsdk/upstream
curl -fL --retry 2 -o emsdk-4.0.22.tar.xz https://storage.googleapis.com/webassembly/emscripten-releases-builds/linux/bebaf7e50e31865b0724f17eaa52e161e2dfef5a/wasm-binaries.tar.xz
tar -xJf emsdk-4.0.22.tar.xz -C emsdk/upstream --strip-components=1
rm emsdk-4.0.22.tar.xz
cat >emsdk/local-config.py <<CONFIG
LLVM_ROOT = '$PWD/emsdk/upstream/bin'
BINARYEN_ROOT = '$PWD/emsdk/upstream'
EMSCRIPTEN_ROOT = '$PWD/emsdk/upstream/emscripten'
NODE_JS = ['$(command -v node)']
CACHE = '$PWD/emsdk/upstream/emscripten/cache'
CONFIG
EM_CONFIG="$PWD/emsdk/local-config.py" emsdk/upstream/emscripten/emcc --version
