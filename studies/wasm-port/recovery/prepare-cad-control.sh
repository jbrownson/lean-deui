#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
mkdir -p module-cad
python3 - <<'PY'
from pathlib import Path
import re
# Controls only: compare imports with the same actual project math/runtime
# declarations via the fork's public-only module compiler, retaining laws.
# Explicit public exposure is NOT a proposed production source migration.
for m,imports in [('CAD','Lean'),('CADNarrowPublic','Init')]:
 s=Path('project/Progred/CAD.lean').read_text()
 s='module\n\n'+re.sub(r'^import (Lean|Init)\n',
  'public import '+imports+'\n\n@[expose] public section\n',s,count=1)
 s=re.sub(r'\bprivate (?=(?:partial |unsafe |noncomputable )?(?:def|theorem|abbrev|structure|inductive|instance))','',s)
 Path('module-cad/'+m+'.lean').write_text(s)
PY
for m in CAD CADNarrowPublic; do
 (cd module-cad; ../lean32 -j 1 -o "$m.olean" "$m.lean")
 cp "module-cad/$m.olean" "module-cad/$m.ir" "module-cad/$m.ir.sig" toolchain-wasm/lib/lean/
done
python3 browser-spike/prepare-manifests.py
python3 browser-spike/pack.py cad
python3 browser-spike/pack.py cadnarrow
