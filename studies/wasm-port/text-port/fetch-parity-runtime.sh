#!/usr/bin/env bash
# Run from any dir. Exact known release/CI SHA256; extract only C headers and
# needed runtime libraries, never the Lean compiler/editor module closure.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p parity-build/{lean-native,lean-wasm}
cd parity-build
native_sha=caaa98356098c85dc0fcbbd28e1ec66f39eb6551829972b752ff20e1286b646b
wasm_sha=3cb6c512b589d6780c8853b0ac5714f96c1e617cb180b30b96d4f59cd082f093
case "${1:-}" in
fetch)
  curl -fL --retry 3 -o native.tar.zst https://github.com/leanprover/lean4/releases/download/v4.34.0/lean-4.34.0-linux.tar.zst
  printf '%s  %s\n' "$native_sha" native.tar.zst | sha256sum -c -
  tar --zstd -tf native.tar.zst | awk '/\/include\// || /\/lib\/.*\.so(\.[0-9]+)*$/' > native.files
  tar --zstd -xf native.tar.zst -C lean-native --strip-components=1 --no-recursion -T native.files
  rm native.tar.zst native.files
  # Same exact fork/run and archive hash already used in verified Wasm recovery.
  curl -fL --retry 3 -o wasm.zip https://nightly.link/cauli/lean4/actions/runs/40356593359/build-Web%20Assembly.zip
  printf '%s  %s\n' "$wasm_sha" wasm.zip | sha256sum -c -
  unzip -p wasm.zip | tar --zstd -tf - | awk '/\/include\// || /\/lib\/lean\/(libLean|libInit|libStd|libleanrt|libleancpp)\.a$/' > wasm.files
  unzip -p wasm.zip | tar --zstd -xf - -C lean-wasm --strip-components=1 --no-recursion -T wasm.files
  rm wasm.zip wasm.files
  for d in lean-native lean-wasm; do
    (cd "$d"; find . -type f ! -name ci-sha256.txt -print0 | sort -z | xargs -0 sha256sum > ci-sha256.txt)
  done
  ;;
verify)
  for d in lean-native lean-wasm; do (cd "$d"; sha256sum -c ci-sha256.txt --quiet); done
  test -s lean-native/include/lean/lean.h
  test -s lean-native/lib/lean/libleanshared.so
  test -s lean-wasm/include/lean/lean.h
  for lib in leanrt leancpp Lean Init Std; do test -s "lean-wasm/lib/lean/lib$lib.a"; done
  ;;
*) echo "usage: $0 fetch|verify" >&2; exit 1;;
esac
