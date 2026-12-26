#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
run=40356593359
fetch() {
 local name="$1" dir="$2" zip="$2.zip"
 mkdir -p "$dir"
 curl -fL --retry 2 -o "$zip" "https://nightly.link/cauli/lean4/actions/runs/$run/$name.zip"
 unzip -p "$zip" | tar --zstd -tf - | awk '/\/bin\// || /\/include\// || /\/lib\/lean\/.*\.(olean|ir)(\.(private|server|sig))?$/ || /\/lib\/.*\.so(\.[0-9]+)*$/ || /\/lib\/lean\/(libLean|libInit|libStd|libleanrt|libleancpp|libleanmanifest)\.a$/' > "$dir.files"
 unzip -p "$zip" | tar --zstd -xf - -C "$dir" --strip-components=1 --no-recursion -T "$dir.files"
 rm "$zip"
}
case ${1:-both} in
  native) fetch build-Linux%2032bit toolchain32;;
  wasm) fetch build-Web%20Assembly toolchain-wasm;;
  both) fetch build-Linux%2032bit toolchain32;fetch build-Web%20Assembly toolchain-wasm;;
esac
if [ -d toolchain-wasm/bin ];then printf '{"type":"commonjs"}\n' > toolchain-wasm/bin/package.json;fi
