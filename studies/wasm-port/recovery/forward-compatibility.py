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
  else if op == "checkProgressiveReference" then
    emit (← WasmForwardChecks.checkProgressiveReference s.runtime s.window.m)
  else
    let w ← Outside.batch''')
# Current-only actual scene metadata. Historical baseline has no progress variant.
replace_exact('Progred/WasmSession.lean',
  '   ("slim", toJson (w.m.preset == .slim)), ("busy", toJson busy),\n',
  '''   ("slim", toJson (w.m.preset == .slim)), ("busy", toJson busy),
   ("progressive", .arr ((w.m.layouts.val.filterMap fun
      | .layer _ _ (.progress g n total _) => some (Json.mkObj
          [("generation",toJson g),("samples",toJson n),("total",toJson total)])
      | _ => none).toArray)),
''')

# Diagnostic, current profile only: distinguish parsing, canonical file
# serialization, effect evaluation/layout, packet construction and JSON output.
replace_exact('Progred/WasmSession.lean',
  'private def emit (j : Json) : IO Unit := IO.println ("@@PROGRED@@" ++ j.compress)',
  '''private def emit (j : Json) : IO Unit := do
  IO.println "WASM DEBUG emit compress begin"
  let wire := j.compress
  IO.println "WASM DEBUG emit compress complete"
  IO.println ("@@PROGRED@@" ++ wire)
  IO.println "WASM DEBUG emit stdout complete"''')
replace_exact('Progred/WasmSession.lean','  let doc ← match ← GidText.parse source with',
  '  IO.println "WASM DEBUG parse begin"\n  let doc ← match ← GidText.parse source with')
replace_exact('Progred/WasmSession.lean','  let a ← Outside.AsyncEval.new',
  '  IO.println "WASM DEBUG parse complete"\n  let a ← Outside.AsyncEval.new')
replace_exact('Progred/WasmSession.lean','  let _ ← files.write "document.gid" (GidText.write doc Builtin.library)',
  '  IO.println "WASM DEBUG initial canonical write begin"\n  let _ ← files.write "document.gid" (GidText.write doc Builtin.library)\n  IO.println "WASM DEBUG initial canonical write complete"')
replace_exact('Progred/WasmSession.lean','  let w := (← Outside.given effects w).1',
  '  IO.println "WASM DEBUG Outside.given begin"\n  let w := (← Outside.given effects w).1\n  IO.println "WASM DEBUG Outside.given complete"')
replace_exact('Progred/WasmSession.lean','  emit (frame w (← a.busy) (WebWire.resetPacket w.scene Editor.paper))',
  '  IO.println "WASM DEBUG reset packet begin"\n  let packet := WebWire.resetPacket w.scene Editor.paper\n  IO.println "WASM DEBUG reset packet complete"\n  emit (frame w (← a.busy) packet)')
replace_exact('Progred/WasmSession.lean','  enableInitializersExecution\n  let rt : Run.Runtime',
  '  IO.println "WASM DEBUG dynamic runtime import begin"\n  enableInitializersExecution\n  let rt : Run.Runtime')
replace_exact('Progred/WasmSession.lean','  startIn rt source preset',
  '  IO.println "WASM DEBUG dynamic runtime import complete"\n  startIn rt source preset')

# Confirmed canonical spelling stack overflow; kernel-proved compiler rewrite
# preserves the existing definitional equations used by downstream proofs.
replace_exact('Progred/GidText/Token.lean', "/-! ## Reading -/", "/-- Stack-safe spelling: append each piece and its exact word separator to\nthe reverse accumulator, then reverse once. The specification above is\nunchanged and the theorem below identifies the two byte-for-byte. -/\ndef spellFast.go : List Piece → List Char → List Char\n  | [], acc => acc.reverse\n  | p :: rest, acc =>\n    let chunk := p.chars ++ (if p.wordy && (rest.head?.any (·.wordy)) then [' '] else [])\n    go rest (List.reverseAux chunk acc)\n\ndef spellFast (ps : List Piece) : List Char := spellFast.go ps []\n\nprivate theorem spellFast_go_eq (ps : List Piece) (acc : List Char) :\n    spellFast.go ps acc = acc.reverse ++ spell ps := by\n  induction ps generalizing acc with\n  | nil => simp [spellFast.go, spell]\n  | cons p rest ih =>\n    rw [spellFast.go, ih]\n    simp [List.reverseAux_eq, List.append_assoc, spell]\n\ntheorem spellFast_eq (ps : List Piece) : spellFast ps = spell ps := by\n  simp [spellFast, spellFast_go_eq]\n\n/-- Use the proved stack-safe algorithm in compiled code, retaining the original\nspecification for kernel reduction and existing proofs. -/\n@[csimp] theorem spell_eq_spellFast : @spell = @spellFast :=\n  funext (fun ps => (spellFast_eq ps).symm)\n\n/-! ## Reading -/")

# CI inspection of the actual session's outside memo, after visible settling.
# The production static worker does not allow this diagnostic operation.
replace_exact('Progred/WasmSession.lean','  runtime : Run.Runtime\n',
    '  runtime : Run.Runtime\n  projectionCache : IO.Ref Outside.Projections\n')
replace_exact('Progred/WasmSession.lean',
    '  let effects := Outside.editsAsync rt (← IO.mkRef []) (← IO.mkRef {}) a files .none\n',
    '  let cache ← IO.mkRef ({} : Outside.Projections)\n  let effects := Outside.editsAsync rt (← IO.mkRef []) cache a files .none\n')
replace_exact('Progred/WasmSession.lean','session.set (some ⟨w.sent, effects, a, rt⟩)',
    'session.set (some ⟨w.sent, effects, a, rt, cache⟩)')
replace_exact('Progred/WasmSession.lean','  else if op == "checkProgressiveReference" then',
    '  else if op == "checkStockPreview" then\n    let memo ← s.projectionCache.get\n    emit (← WasmForwardChecks.checkStockPreview s.runtime s.window.m.doc memo.stock memo.analytic)\n  else if op == "checkProgressiveReference" then')
