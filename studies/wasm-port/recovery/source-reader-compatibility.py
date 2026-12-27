"""Current/browser/source profile only: native folds plus source export/read checks."""
from pathlib import Path
import shutil
root=Path(__file__).resolve().parent.parent
shutil.copyfile(root/'recovery/WasmSourceChecks.lean',root/'project/Progred/WasmSourceChecks.lean')
p=root/'project/Progred/WasmSession.lean';s=p.read_text()
def replace(a,b):
    global s
    assert s.count(a)==1,'Unexpected source-reader anchor: '+a
    s=s.replace(a,b,1)
replace('import Progred.Outside\n','import Progred.Outside\nimport Progred.WasmSourceChecks\n')
# Same function and initial view state as native Outside.syncPass. No
# fixture-specific folding or model replacement in the host frontend.
replace('  let model : Model := { doc, preset, file := some "document.gid" }',
'''  let model : Model := { doc, preset, file := some "document.gid" }
  let folds := LeanData.initialFolds doc
  let model := if folds.isEmpty then model else model.folding folds''')
replace('  if op == "checkNonogramFixture" then', '''  if op == "checkSourceFixture" then
    emit (← WasmSourceChecks.check s.window.m)
  else if op == "exportLeanSource" then
    emit (← WasmSourceChecks.exportSource s.window.m.doc)
  else if op == "checkNonogramFixture" then''')
p.write_text(s)
