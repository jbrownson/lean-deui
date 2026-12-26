#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
mkdir -p module-cad
python3 - <<'PY'
from pathlib import Path
import re
# Control only: verify imported actual project's math/runtime code via the
# fork's public-only module compiler, retaining theorem statements. Explicitly
# exposing private helpers is NOT a proposed production migration.
s=Path('project/Progred/CAD.lean').read_text()
s='module\n\n'+s.replace('import Lean\n','public import Lean\n\n@[expose] public section\n',1)
s=re.sub(r'\bprivate (?=(?:partial |unsafe |noncomputable )?(?:def|theorem|abbrev|structure|inductive|instance))','',s)
Path('module-cad/CAD.lean').write_text(s)
PY
(cd module-cad; ../lean32 -j 1 -o CAD.olean CAD.lean)
cp module-cad/CAD.{olean,ir,ir.sig} toolchain-wasm/lib/lean/
python3 browser-spike/prepare-manifests.py
python3 browser-spike/pack.py cad
