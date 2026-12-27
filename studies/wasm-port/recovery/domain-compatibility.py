"""Optional domain-fixture CI overlay: read-only checks on the live GID."""
from pathlib import Path
import shutil
root=Path(__file__).resolve().parent.parent
shutil.copyfile(root/'recovery/WasmDomainChecks.lean',root/'project/Progred/WasmDomainChecks.lean')
p=root/'project/Progred/WasmSession.lean';s=p.read_text()
def replace(a,b):
    global s
    assert s.count(a)==1,'Unexpected WasmSession domain anchor: '+a
    s=s.replace(a,b,1)
replace('import Progred.Outside\n','import Progred.Outside\nimport Progred.WasmDomainChecks\n')
replace('  if op == "checkBrowserText" then', '''  if op == "checkNonogramFixture" then
    emit (← WasmDomainChecks.checkNonogram s.runtime s.window.m.doc)
  else if op == "checkEvidenceFixture" then
    emit (← WasmDomainChecks.checkEvidence s.runtime s.window.m.doc)
  else if op == "checkSliceFixture" then
    emit (← WasmDomainChecks.checkSlice s.runtime s.window.m.doc)
  else if op == "checkBrowserText" then''')
p.write_text(s)
