import Progred.LeanAuthoritative.Capture
import Progred.LeanCompilerStore

/-! Actual fixed-ID full projection equivalence and strict capture guards.
The edited-document decoder must still support a valid retired-anchor suffix. -/
open Lean Progred Progred.LeanSyntax Progred.LeanCompile Progred.LeanAuthoritative
namespace PieceCursorCheck

def expectError {α : Type} (r : Except String α) (needle : String) : IO Unit :=
  match r with
  | .ok _ => throw (IO.userError s!"Unexpected acceptance: {needle}")
  | .error e => check (e.contains needle) s!"Wrong negative: {e}"

def compareAuthority (path : System.FilePath) : IO Unit := do
  let t ← IO.monoMsNow
  let saved ← loadGid path
  let raw ← getOK (toCompiler saved)
  let m ← getOK (decodeDocument raw)
  let editor ← getOK (toEditor raw)
  let entries ← getOK (rootEntries editor)
  let anchors := m.decoded.anchors
  let some finalId := anchors.getLast?.map Prod.snd | throw (IO.userError "Missing final anchor")
  let commands := (#[⟨⟨0⟩,m.header⟩] : Array Captured) ++ m.commands
  check (entries.length == commands.size) "Capture command count differed"
  let bytes := m.decoded.source.toUTF8
  let mut cursor ← getOK (PieceCursor.initial m.decoded.source anchors)
  let mut count := 0
  let mut rebuilt := editor.cells
  for i in [:commands.size] do
    let some c := commands[i]? | throw (IO.userError "Missing command")
    let id := entries[i]!
    let final := i+1 == commands.size
    let stop := (commands[i+1]?.map (·.beginPos.byteIdx)).getD bytes.size
    let piece := LeanImport.syntaxPiece bytes c.beginPos.byteIdx stop c.stx
    let (old,oldStop) ← getOK (anchoredPiece raw anchors c.beginPos.byteIdx piece)
    let (new,newStop,rest) ← getOK (PieceCursor.piece raw cursor c.beginPos.byteIdx piece)
    check (old == new && oldStop == newStop && newStop == stop) "Actual full Piece graph/identity changed"
    cursor := rest
    let actual ← getOK (defnOf editor id)
    let (_,ast) ← getOK (astSlot actual)
    let name ← getOK (textOf (← getOK (fieldOf actual Kinds.name)))
    let legacy := blockValue ⟨id,c.beginPos.byteIdx,c.stx,ast,name⟩ old
      (if final then some (leafValue "trivia" finalId []) else none)
    -- Reference metadata and all other unchanged compiler cells remain as
    -- produced by toEditor. Replace just the exact source/AST disclosure.
    let some legacyRecord := actual.setStep (.key LeanData.syntaxTree)
      (← getOK (fieldOf legacy LeanData.syntaxTree)) |
      throw (IO.userError "Missing actual syntax disclosure")
    rebuilt := rebuilt.insert id legacyRecord
    count := count + 1
  check cursor.isEmpty "Remaining anchor pairs after actual final block"
  let legacyEditor := {editor with cells := rebuilt}
  check (editor.root == legacyEditor.root && editor.cells.toList == legacyEditor.cells.toList)
    "Complete editor graph differs from legacy leaf alignment"
  let decoded ← getOK (decodeEditor editor)
  assertCommands m.header m.commands decoded
  checkByteExport decoded bytes
  check (decoded.decoded.anchors == anchors) "Full capture anchor sequence changed"
  IO.println s!"Actual {m.moduleName}: whole fixed-ID editor graph, {count} blocks, {anchors.length} anchors, {bytes.size} bytes, full Syntax/SourceInfo exact; {(← IO.monoMsNow)-t}ms"

unsafe def small : IO Unit := do
  let a ← CellId.new
  let b ← CellId.new
  let c ← CellId.new
  let anchors : Anchors := [(0,a),(2,b),(3,c)]
  let cellMap : Std.ExtTreeMap CellId Value := ({} : Std.ExtTreeMap CellId Value)
    |>.insert a (.blob "λ".toUTF8.data.toList)
    |>.insert b (.blob "x".toUTF8.data.toList)
    |>.insert c (.blob [])
  let doc : Document := {root := none,cells := cellMap}
  let pairs ← getOK (PieceCursor.initial "λx" anchors)
  let pieces := [LeanData.Piece.leaf "empty" [], .leaf "unicode" "λ".toUTF8.data.toList,
    .node "emptyNode" [], .leaf "ascii" "x".toUTF8.data.toList, .leaf "tail" []]
  let whole := LeanData.Piece.node "root" pieces
  let (old,finish) ← getOK (anchoredPiece doc anchors 0 whole)
  let (new,finish',remaining) ← getOK (PieceCursor.piece doc pairs 0 whole)
  check (old == new && finish == 3 && finish' == 3 && remaining.isEmpty)
    "Unicode/zero-width nested leaves differed"
  expectError (PieceCursor.initial "λx" [(0,a),(1,b),(3,c)]) "UTF-8"
  expectError (PieceCursor.initial "λx" [(0,a),(2,b),(2,c),(3,a)]) "strictly increasing"
  expectError (PieceCursor.initial "λx" [(0,a),(3,b),(2,c),(3,a)]) "strictly increasing"
  expectError (PieceCursor.initial "λx" [(0,a),(4,b)]) "out-of-range"
  expectError (PieceCursor.initial "λx" [(2,a),(3,b)]) "Missing"
  expectError (PieceCursor.piece doc pairs 0 (.leaf "overshoot" [0xce])) "align"
  expectError (PieceCursor.piece doc pairs 0 (.leaf "overflow" [0xce,0xbb,0x78,0x78])) "changed original bytes"
  expectError (PieceCursor.piece doc pairs 0 (.leaf "wrong spelling" [0x61,0x62])) "changed original bytes"
  let bad := {doc with cells := doc.cells.insert a (.blob [0xce])}
  expectError (PieceCursor.piece bad pairs 0 (.leaf "wrong chunk" [0xce,0xbb])) "Wrong original chunk length"
  -- Initial decode validates unique anchor identity, independent of position.
  let root := Value.ofKind Kinds.notebook [(chunksKey,Value.listOf [.cell a,.cell a,.cell c])]
  expectError (decodeSource {doc with root := some root}) "Duplicate/missing"
  IO.println "Unicode, empty leaf/node, zero-width final anchor parity; nonmonotone, duplicate position/identity, UTF8, range, overshoot, source/chunk tamper rejected"

unsafe def main (args : List String) : IO Unit := do
  Lean.enableInitializersExecution
  Lean.initSearchPath (← Lean.findSysroot)
  if args == ["--small"] then small
  else for p in args do compareAuthority p

#print axioms PieceCursor.select_eq_filter
#print axioms PieceCursor.advance

end PieceCursorCheck

unsafe def main (args : List String) : IO Unit := PieceCursorCheck.main args
