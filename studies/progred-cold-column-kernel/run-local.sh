#!/usr/bin/env bash
# Opt-in isolated study only. No remote writes, no machine interaction.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "${1:?repository path}" && pwd)
parent=$(cd "${2:?existing disposable-work parent directory}" && pwd)
snapshot=89ffc673851cd81ad5786d1dc556b98c98fae451
export LEAN_NUM_THREADS=2
lean --version | grep -F 'version 4.34.0'
test "$(git -C "$repo" rev-parse "$snapshot^{commit}")" = "$snapshot"
project=$(mktemp -d "$parent/progred-cold-column.XXXXXXXX")
echo "Isolated project: $project"
git -C "$repo" archive "$snapshot" | tar -xf - -C "$project"
test "$(cat "$project/lean-toolchain")" = 'leanprover/lean4:v4.34.0'
cp "$here/ColdColumnExport.lean" "$project/Spike/ColdColumnExport.lean"
cat >> "$project/lakefile.lean" <<'LAKE'

lean_exe cold_column_export where
  root := `Spike.ColdColumnExport
  supportInterpreter := true
LAKE
cd "$project"
mkdir -p cold-column-study
git -C "$repo" show "$snapshot:studies/progred-field-wasm-kernel/kernel.cjs" > cold-column-study/original-kernel.cjs
echo '60a5ad889d42be20e9d328a12af744c5c1b0085a2d4b450ea7c6bccbedda02cf  cold-column-study/original-kernel.cjs' | sha256sum -c -
cp "$here/prepare-columns.cjs" "$here/compare-columns.cjs" cold-column-study/
node cold-column-study/prepare-columns.cjs cold-column-study/original-kernel.cjs cold-column-study/column-kernel.cjs
lake build cold_column_export 2>&1 | tee cold-column-study/build.log
.lake/build/bin/cold_column_export export examples/fidget-cube.gid cold-column-study/evidence 2>&1 | tee cold-column-study/export.log
(
  cd cold-column-study
  node compare-columns.cjs evidence 2>&1 | tee compare.log
)
.lake/build/bin/cold_column_export verify examples/fidget-cube.gid cold-column-study/evidence 2>&1 | tee cold-column-study/verify.log
echo "Evidence: $project/cold-column-study"
