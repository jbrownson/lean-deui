"""Current-snapshot changes only at unavailable platform boundaries."""
from pathlib import Path
root=Path(__file__).resolve().parent.parent/'project'
def replace_exact(path,old,new):
    f=root/path;s=f.read_text()
    if s.count(old)!=1:raise SystemExit(f'Unexpected source in {path}: {old}')
    f.write_text(s.replace(old,new))
replace_exact('Progred/NativeField.lean','''@[extern "progred_fidget_render"]
opaque renderNative (graph : @& String) (resolution : UInt32)
    (scale : Float) (rgb : UInt32) : IO ByteArray''','''/-- The Wasm study has no native Fidget backend. The existing fulfillWith
handler deliberately runs the same pure reference field and labels it. -/
def renderNative (_graph : @& String) (_resolution : UInt32)
    (_scale : Float) (_rgb : UInt32) : IO ByteArray :=
  throw (IO.userError "Native Fidget unavailable in browser Wasm")''')
replace_exact('Progred/WasmSession.lean','import Progred.Outside\n',
    'import Progred.Outside\nimport Progred.WasmForwardChecks\n')
replace_exact('Progred/WasmSession.lean','  async : Outside.AsyncEval\n',
    '  async : Outside.AsyncEval\n  runtime : Run.Runtime\n')
replace_exact('Progred/WasmSession.lean','session.set (some ⟨w.sent, effects, a⟩)',
    'session.set (some ⟨w.sent, effects, a, rt⟩)')
replace_exact('Progred/WasmSession.lean','''  let rt : Run.Runtime := ⟨← importModules #[{ module := `Init }, { module := `Progred.Prelude }]
    {} (loadExts := true) (level := .private), true⟩''','''  let rt : Run.Runtime := ⟨← importModules (Run.Runtime.imports true false)
    {} (loadExts := true) (level := .private), true⟩''')
replace_exact('Progred/WasmSession.lean','''      ("dirty", toJson s.window.m.dirty)])
  else
    let w ← Outside.batch''','''      ("dirty", toJson s.window.m.dirty)])
  else if op == "checkCncFixture" then
    emit (← WasmForwardChecks.checkCncFixture s.runtime s.window.m.doc)
  else
    let w ← Outside.batch''')
