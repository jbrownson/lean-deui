"""Browser profile only: retain original externs and add host input/test operations."""
from pathlib import Path
import shutil
root=Path(__file__).resolve().parent.parent
shutil.copyfile(root/'recovery/WasmTextChecks.lean',root/'project/Progred/WasmTextChecks.lean')
p=root/'project/Progred/WasmSession.lean';s=p.read_text()
def replace(a,b):
    global s
    assert s.count(a)==1,'Unexpected WasmSession source: '+a
    s=s.replace(a,b,1)
replace('import Progred.Outside\n','import Progred.Outside\nimport Progred.WasmTextChecks\n')
replace('  if op == "export" then','  if op == "checkBrowserText" then\n    emit WasmTextChecks.check\n  else if op == "export" then')
replace('    let w ← Outside.batch s.effects s.window (App.batches (Screen.readEvents (words j)).toList)', '''    if op == "pasteText" then
      let text ← match (j.getObjVal? "text").bind Json.getStr? with
        | .ok t => pure t
        | .error _ => throw (IO.userError "Paste requires text")
      let delivered ← s.effects.copy (Clip.plain text)
      unless delivered do
        throw (IO.userError "Could not stage browser clipboard text")
    let w ← Outside.batch s.effects s.window (App.batches (Screen.readEvents (words j)).toList)''')
p.write_text(s)
