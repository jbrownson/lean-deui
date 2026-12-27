import Progred.NativeCheck
import Progred.LeanAuthoritative
import Progred.Spec
import Spike.Shown
import Spike.Script
import Deui.WebWire

open Lean Progred Deui
open Progred.LeanSyntax Progred.LeanCompile Progred.LeanAuthoritative
namespace Progred.LinkedTextCheck

def sameDoc (a b : Document) : Bool := a.root == b.root && a.cells.toList == b.cells.toList

def pointVisible (w : Boxed.Window) (p : Point) : Bool :=
  p.x.count ≥ 0 && p.y.count ≥ 0 && p.x.count < w.width.count && p.y.count < w.height.count

def snapshot (out : System.FilePath) (label : String) (w : Boxed.Window) : IO Unit := do
  IO.FS.writeFile (out / (label ++ "-scene.json")) (WebWire.scene w.scene).compress

def checkWindow (w : Boxed.Window) : IO Unit := do
  check (w.m.log.isEmpty && (w.m.selection.isNone || w.reading.drawn w.m)) "Selection stranded"
  let fresh := Boxed.pieces w.setting w.m.doc w.m.seen w.m.selection
  check (w.page.pieces.length == fresh.length &&
    (w.page.pieces.zip fresh).all (fun (a,b) =>
      a.fitted.extent == b.fitted.extent && a.fitted.placed.rooms == b.fitted.placed.rooms &&
      a.fitted.occs == b.fitted.occs && a.lines == b.lines && plainOf a.fitted.placed == plainOf b.fitted.placed))
    "Incremental view/actual visible marks differ from fresh view"

unsafe def play (give : Outside.Effects) (start : Boxed.Window) (keys : String) : IO Boxed.Window := do
  let mut w := start
  for e in script keys do
    let (next,left) ← Outside.given give (← give.input w e)
    check (!left && Deui.run sceneEdits next.frame w.scene == next.scene) s!"Actual physical event failed: {keys}"
    w := next.sent
    checkWindow w
  return w

def deleteEntry (doc : Document) (id : CellId) : Except String Document := do
  let root ← rootOf doc
  let some (.list xs) := root.field? Kinds.entries | throw "Missing entries"
  let some (pos,_) := xs.toList.find? (fun (_,v) => v == .cell id) | throw "Missing actual entry"
  let some result := doc.delete [.key Kinds.entries,.element pos] | throw "Cannot retire entry"
  return result

def links (w : Boxed.Window) : List (TextLink × Point × Boxes.Extent) :=
  w.presented.placed.flatMap fun (base,piece) =>
    piece.fitted.placed.rooms.filterMap fun
      | (.textLink link,origin,room) => some (link,w.origin + base + origin,room)
      | _ => none

def linkPoint (w : Boxed.Window) (path : Path) : IO (TextLink × Point) := do
  for (link,origin,room) in links w do
    if link.path == path then
      let p := origin + (⟨room.width.half,0⟩ : Point)
      if pointVisible w p && (Boxed.textLinkUnder w.m w.presented (p - w.origin)).any (fun (l,_,_) => l == link) then
        return (link,p)
  throw (IO.userError "No actual unique visible authorized text link")

unsafe def clickTarget (give : Outside.Effects) (w : Boxed.Window) (target : Boxed.Target) : IO Boxed.Window := do
  let some (at_,room) := w.laid.roomOf target | throw (IO.userError "Missing actual overlay control")
  let p := at_ + (⟨room.width.half,0⟩ : Point)
  check (pointVisible w p && w.laid.targetAt p == some target) "Overlay point not visible/actual"
  play give w s!"@{p.x.count},{p.y.count}"

unsafe def choose (give : Outside.Effects) (w : Boxed.Window) (name : String) (id : CellId) : IO Boxed.Window := do
  let picker ← play give w ("<c-j> " ++ name)
  let some (.browse b) := picker.m.prompt | throw (IO.userError "Outline prompt absent")
  let some i := (picker.m.browseRows b).findIdx? (fun row => row.cell == some id) |
    throw (IO.userError s!"Actual declaration missing from outline: {name}")
  check (b.view == .outline && i < Boxed.browserCapacity picker.look picker.height b.view) "Outline row not visible"
  clickTarget give picker (.prompt (Model.browserRow + i))

unsafe def opened (give : Outside.Effects) (width : Nat) (file : String) : IO Boxed.Window := do
  let m : Model := { preset := .slim }
  let w : Boxed.Window := { m := m.taken,d := ⟨1,1⟩,width := .ofDevice width,height := .ofDevice 900 }
  let start := (← Outside.given give w).1.sent
  let w ← play give start ("<c-o> <c-a> " ++ file ++ " <enter>")
  check (w.m.file == some file && w.m.prompt.isNone && w.m.preset == .slim) "Actual File Open failed"
  return w

unsafe def toolpath (rt : Run.Runtime) (doc : Document) (out : System.FilePath) (width : Nat) : IO Unit := do
  let paths ← getOK (editablePaths doc)
  let some (anchor,cmd,token) := paths.find? (fun (_,_,p) => doc.at? p == some (Value.text "1e-12")) |
    throw (IO.userError "Missing actual Toolpaths tolerance")
  let some ⟨.cell id,_⟩ := doc.location? cmd | throw (IO.userError "Missing owner")
  let original ← getOK (decodeEditor doc)
  check (LeanData.activeEditableSpelling? doc anchor == some token) "UI authorization differs from real compiler occurrence"
  let files ← Outside.Files.inMemory (some (GidText.writeCompact doc Builtin.library))
  let give := NativeCheck.withCheck (Outside.edits rt (← IO.mkRef {}) (← IO.mkRef []) (← IO.mkRef {}) files .none
    (← Outside.Clipboard.inMemory))
  let opened ← opened give width "Toolpaths.lean.gid"
  check (sameDoc opened.m.doc doc) "File Open changed original graph"
  let focused ← choose give opened "unitDirection" id
  check (focused.m.focus.any (·.path == cmd) && focused.m.trail.length == 1 &&
    Display.containerClosed focused.m.paneFolds (cmd ++ [.key LeanData.syntaxTree]))
    "Actual outline focus missing, source tree not folded"
  let (link,p) ← linkPoint focused token
  check (link.address.anchor == some anchor && link.owner == cmd) "Rendered link does not retain the exact active anchor"
  IO.println s!"Toolpaths {width}×900: visible physical token at ({p.x.count},{p.y.count}), raw tree folded"
  snapshot out s!"toolpaths-{width}-visible" focused
  let ordinary ← play give focused s!"@{p.x.count},{p.y.count}"
  check (ordinary.m.focus == focused.m.focus && ordinary.m.trail.length == focused.m.trail.length &&
    sameDoc ordinary.m.doc doc) "Plain click incorrectly activated text link"
  let (link,p) ← linkPoint ordinary token
  let selected ← play give ordinary s!"@c:{p.x.count},{p.y.count}"
  check (selected.m.focus.any (·.path == token) && selected.m.selection.any (·.path == token) &&
    selected.m.trail.length == focused.m.trail.length + 1 && sameDoc selected.m.doc doc &&
    !selected.m.dirty && selected.m.undo.isEmpty) "Command-click did not enter actual live field without a write"
  snapshot out s!"toolpaths-{width}-focused-token" selected
  let edited ← play give selected "<c-a> 1e-8 <enter>"
  let some expected := doc.set token (.text "1e-8") | throw (IO.userError "Missing original source field")
  check (sameDoc edited.m.doc expected && edited.m.undo.length == 1 && edited.m.dirty &&
    !LeanData.textLinkAllowed edited.m.doc edited.m.library link) "Wrong exact graph change, history or stale-link authorization"
  let back ← play give edited "<c-[>"
  check (back.m.focus.any (·.path == cmd) && back.m.trail.length == focused.m.trail.length &&
    sameDoc back.m.doc expected && Display.containerClosed back.m.paneFolds (cmd ++ [.key LeanData.syntaxTree]))
    "Back lost prior view, edit or raw tree fold"
  let (newLink,_) ← linkPoint back token
  check (newLink.expected == "1e-8" && newLink.address.anchor == some anchor) "Reprojection did not retain anchor with new spelling"
  snapshot out s!"toolpaths-{width}-back" back
  let undone ← play give back "<c-z>"
  check (sameDoc undone.m.doc doc && undone.m.redo.length == 1) "Undo did not restore exact source"
  let redone ← play give undone "<c-s-z>"
  check (sameDoc redone.m.doc expected && redone.m.undo.length == 1) "Redo did not restore exact edit"
  -- Native explicit trusted check and ordinary save, in the actual public path.
  let draft ← play give redone "<c-s-k>"
  let report ← clickTarget give draft (.prompt Model.browserRow)
  let some (.browse b) := report.m.prompt | throw (IO.userError "Check report missing")
  let .checkResults result := b.view | throw (IO.userError "Actual direct compiler report missing")
  check (result.checked && result.errors == 0 && sameDoc report.m.doc expected) "Trusted direct check rejected edited graph"
  let dismissed ← play give report "<esc>"
  let saved ← play give dismissed "<c-s>"
  let .ok bytes ← files.read "Toolpaths.lean.gid" | throw (IO.userError "Actual Save failed")
  let reread ← getOK (← GidText.parse bytes)
  check (!saved.m.dirty && sameDoc reread expected) "Actual Save failed to retain exact edit"
  let updated ← getOK (decodeEditor reread)
  check (updated.decoded.source == original.decoded.source.replace "1e-12" "1e-8" &&
    updated.decoded.anchors.map Prod.snd == original.decoded.anchors.map Prod.snd) "Exact export or anchor identity changed"
  IO.FS.writeFile (out / s!"toolpaths-{width}.lean.gid") bytes
  IO.FS.writeFile (out / s!"toolpaths-{width}-export.lean") updated.decoded.source
  check ((← getOK (rootEntries doc)) == (← getOK (rootEntries reread))) "Command IDs changed"

unsafe def repeatFixture : IO Document := do
  let source := "def pair : Nat := 7 + 7\n\ndef trailing : Nat := 9\n"
  let (h,cs) ← captureTrusted "AddressedTextFixture.lean" source `AddressedTextFixture
  let old ← makeDocument "AddressedTextFixture.lean" `AddressedTextFixture source h cs
  getOK (toEditor old)

unsafe def repeated (rt : Run.Runtime) (doc : Document) : IO Unit := do
  let paths ← getOK (editablePaths doc)
  let hits := paths.filter fun (_,_,p) => doc.at? p == some (Value.text "7")
  let [(a,cmd,p),(b,cmd₂,q)] := hits | throw (IO.userError "Expected two real identical editable tokens")
  check (cmd == cmd₂ && p != q && a != b) "Same-spelling source anchor fixture not independent"
  let some ⟨.cell id,_⟩ := doc.location? cmd | throw (IO.userError "Missing owner")
  let files ← Outside.Files.inMemory (some (GidText.writeCompact doc Builtin.library))
  let give := Outside.edits rt (← IO.mkRef {}) (← IO.mkRef []) (← IO.mkRef {}) files .none (← Outside.Clipboard.inMemory)
  let w ← opened give 1000 "Repeat.lean.gid"
  let w ← choose give w "pair" id
  let (l₁,p₁) ← linkPoint w p
  let (l₂,p₂) ← linkPoint w q
  check (l₁.address.anchor == some a && l₂.address.anchor == some b && p₁ != p₂) "Duplicate text lost actual stable paths"
  let first ← play give w s!"@c:{p₁.x.count},{p₁.y.count}"
  let first ← play give first "<c-a> 8 <enter> <c-[>"
  check (first.m.at? p == some (Value.text "8") && first.m.at? q == some (Value.text "7")) "Identical token clicked wrong occurrence"
  let (_,p₂) ← linkPoint first q
  let second ← play give first s!"@c:{p₂.x.count},{p₂.y.count}"
  let second ← play give second "<c-a> 9 <enter> <c-[>"
  check (second.m.at? p == some (Value.text "8") && second.m.at? q == some (Value.text "9") &&
    second.m.undo.length == 2) "Second identical token selected wrong anchor"
  let restored ← play give second "<c-z> <c-z>"
  check (sameDoc restored.m.doc doc) "Repeated token undo not exact"
  let some (nameAnchor,_,namePath) := paths.find? (fun (_,owner,path) =>
    owner == cmd && doc.at? path == some (Value.text "pair")) |
    throw (IO.userError "Missing actual editable declaration identifier")
  -- Undo restores the graph and may reveal its old deep selection.
  -- Read the same declaration anew through the actual public Outline.
  let sourceView ← choose give (← opened give 1000 "Repeat.lean.gid") "pair" id
  let (nameLink,namePoint) ← linkPoint sourceView namePath
  check (nameLink.address.anchor == some nameAnchor) "Visible identifier lost its exact source anchor"
  let nameFocus ← play give sourceView s!"@c:{namePoint.x.count},{namePoint.y.count}"
  let renamed ← play give nameFocus "<c-a> «renamedPair» <enter> <c-[>"
  let some renamedDoc := doc.set namePath (.text "«renamedPair»") |
    throw (IO.userError "Identifier target not writable")
  check (sameDoc renamed.m.doc renamedDoc && renamed.m.undo.length == 1) "Visible identifier edit was not the exact ordinary field write"
  let updated ← getOK (decodeEditor renamed.m.doc)
  check (updated.decoded.source.startsWith "def «renamedPair» : Nat := 7 + 7") "Checked identifier export not exact"
  let undoName ← play give renamed "<c-z>"
  check (sameDoc undoName.m.doc doc) "Visible identifier Undo not exact"
  -- Duplicate anchor in the active tree is rejected (even though each
  -- individual spelling still has valid visible data).
  let some ambiguous := doc.set (q.dropLast ++ [.key LeanData.anchorKey]) (.cell a) |
    throw (IO.userError "Could not construct ambiguous anchor fixture")
  check ((LeanData.activeEditableSpelling? ambiguous a).isNone &&
    !LeanData.textLinkAllowed ambiguous Builtin.library {l₁ with record := (ambiguous.at? cmd).getD l₁.record})
    "Ambiguous active anchor linked a field"
  let some (tailAnchor,tailCmd,tailToken) := paths.find? (fun (_,_,path) => doc.at? path == some (Value.text "9")) |
    throw (IO.userError "Missing real trailing editable anchor")
  let some ⟨.cell tailId,_⟩ := doc.location? tailCmd | throw (IO.userError "Tail owner absent")
  let tail ← getOK (deleteEntry doc tailId)
  let _ ← getOK (decodeEditor tail)
  check ((LeanData.activeEditableSpelling? tail tailAnchor).isNone && (tail.at? tailToken).isNone)
    "Retired anchor remained linked"
  -- Fixed token and snapshot data cannot become authoring links.
  let fixed := l₁.record
  let some piece := LeanData.blockPiece? fixed | throw (IO.userError "Malformed fixture")
  let some (fixedAddr,_) := piece.addressedRuns.findSome? (fun run => do
    guard (run.spelling == "def")
    let origin ← run.origin
    return (origin,run.spelling)) | throw (IO.userError "No fixed source token origin")
  let fixedLink : TextLink := ⟨cmd,fixedAddr,"def",fixed⟩
  check (!LeanData.textLinkAllowed doc Builtin.library fixedLink) "Fixed token obtained editable link"
  let snapshotPiece : LeanData.Piece := .leaf "identifier" "pair".toUTF8.data.toList
  let snapshot := LeanData.blockValue "Snapshot" snapshotPiece
  check (!(LeanData.blockPiece? snapshot).any (fun (piece : LeanData.Piece) => piece.addressedRuns.any (·.origin.isSome)))
    "Read-only snapshot obtained an authoritative provenance mark"
  IO.println "Identical real numeral occurrences, visible identifier, exact individual write/undo, stale/ambiguous/retired/fixed/snapshot guards passed"

-- Actual non-Lean computed projection. The address is an ordinary
-- GID value; its nested position comes from actual list storage.
def genericDocument (mode : Nat := 0) : Document × Path := Id.run do
  let kind := cell! "c1d68bf244c3bf12d0c265a6441fb911"
  let parm := cell! "c1d68bf244c3bf12d0c265a6441fb912"
  let addrField := cell! "c1d68bf244c3bf12d0c265a6441fb913"
  let field := fun key => Prelude.call Builtin.Layout.field
    [(Builtin.Layout.fieldOf,.cell parm),(Builtin.Layout.fieldLabel,.cell key)]
  let elements := Prelude.call (cell! "c61b2a9658bc2efe71baaf6fa617adec")
    [(cell! "c1b15a8f3150beaad673e0df3ea74f06",field Kinds.value)]
  let head := Prelude.call (cell! "776b70fdb9e865facfba2df47e3de392")
    [(cell! "4c29563a2fb2a56cedc1c26bb590a803",elements),
     (cell! "7af78f07d8c88def525cf489890c10f4",field Kinds.name)]
  let content := Prelude.call (cell! "1f69ef36f064749137baf0e16c170696")
    [(cell! "afc20324d18afae369e9409eba08b433",head)]
  let linked := Prelude.call Builtin.Layout.linkedMono
    [(Builtin.Layout.monoContent,if mode == 2 then Value.text "alp" else content),(Builtin.Layout.monoTone,Value.text "ink"),
     (Builtin.Layout.monoAddress,field addrField)]
  let projection := Value.ofKind Kinds.lambda
    [(Kinds.params,Value.listOf [.cell parm]),(Kinds.body,if mode == 1 then Prelude.column [linked,linked] else linked)]
  let definition := (Builtin.kind "Nested list link" [Kinds.value,addrField]).set
    [.key Kinds.projection] projection |>.getD (.record .nil)
  let values := Value.listOf [Value.text "alpha",Value.text "alpha"]
  let .list xs := values | return ({},[])
  let some (pos,_) := xs.toList.head? | return ({},[])
  let addr : TextAddress := ⟨[.key Kinds.value,.element pos],none⟩
  let root := Value.ofKind kind [(Kinds.value,values),(addrField,addr.encode)]
  let cells := ({} : Std.ExtTreeMap CellId Value).insert kind definition |>.insert parm (Builtin.named "record")
  return (⟨some root,cells⟩,addr.steps.map TreeStep.step)

unsafe def generic (rt : Run.Runtime) : IO Unit := do
  let (doc,path) := genericDocument 0
  check (!path.isEmpty && doc.at? path == some (Value.text "alpha")) "Generic initial nested field absent"
  let give := Outside.edits rt (← IO.mkRef {}) (← IO.mkRef []) (← IO.mkRef {}) (← Outside.Files.inMemory)
    .none (← Outside.Clipboard.inMemory)
  let w : Boxed.Window := {m := ({doc,preset := .slim} : Model).taken,d := ⟨1,1⟩,width := .ofDevice 900,height := .ofDevice 700}
  let w := (← Outside.given give w).1.sent
  let (link,p) ← linkPoint w path
  check (link.address.anchor.isNone) "Generic nested list acquired Lean-specific identity"
  let selected ← play give w s!"@c:{p.x.count},{p.y.count}"
  check (selected.m.focus.any (·.path == path) && sameDoc selected.m.doc doc) "Generic projected text did not navigate actual nested list"
  let edited ← play give selected "<c-a> beta <enter> <c-[>"
  let some expected := doc.set path (.text "beta") | throw (IO.userError "Cannot get expected nested item")
  check (sameDoc edited.m.doc expected && edited.m.undo.length == 1) "Generic link did not use ordinary exact field write"
  let (updated,_) ← linkPoint edited path
  check (updated.expected == "beta") "Generic projection did not re-render actual edit"
  let undone ← play give edited "<c-z>"
  check (sameDoc undone.m.doc doc) "Generic exact Undo failed"
  for mode in [1,2] do
    let (fallback,path) := genericDocument mode
    let model : Model := {doc := fallback,preset := .slim}
    let raw : Boxed.Window := {m := model.taken,d := ⟨1,1⟩,width := .ofDevice 900,height := .ofDevice 700}
    let view := (← Outside.given give raw).1.sent
    if mode == 1 then
      let marks := (links view).filter fun (link,_,_) => link.path == path
      check (marks.length == 2) "Actual duplicate projection did not draw both addressed runs"
      for (_,origin,room) in marks do
        let p := origin + (⟨room.width.half,0⟩ : Point)
        check ((Boxed.textLinkUnder view.m view.presented (p - view.origin)).isNone)
          "Ambiguous repeated visible projections linked a field"
    else
      check ((links view).isEmpty && (view.presented.pieces.flatMap fun p => plainOf p.fitted.placed).any
        (·.contains "alp")) "Sliced/generated text did not render read-only"
  IO.println "Actual non-Lean computed projection linked an existing nested list position, exact edit/reprojection/undo and duplicate/sliced fallback passed"

unsafe def main (args : List String) : IO Unit := do
  let [input,out] := args | throw (IO.userError "linked_text_check TOOLPATHS_GID EVIDENCE")
  let out : System.FilePath := out
  IO.FS.createDirAll out
  enableInitializersExecution
  initSearchPath (← findSysroot) [".lake/build/lib/lean"]
  let actual ← loadGid input
  let duplicate ← repeatFixture
  let imported ← LeanImport.importSource "ReadSnapshot.lean" "def same : Nat := 7 + 7\n".toUTF8 false
  let snapshot ← LeanImport.asDocument "ReadSnapshot.lean" imported
  let rt ← Run.Runtime.load
  toolpath rt actual out 1440
  toolpath rt actual out 1000
  repeated rt duplicate
  generic rt
  let files ← Outside.Files.inMemory (some (GidText.writeCompact snapshot Builtin.library))
  let give := Outside.edits rt (← IO.mkRef {}) (← IO.mkRef []) (← IO.mkRef {}) files .none
    (← Outside.Clipboard.inMemory)
  let read ← opened give 1000 "ReadSnapshot.lean.gid"
  check ((links read).isEmpty && (← getOK (LeanData.exportBytes read.m.doc)) ==
    "def same : Nat := 7 + 7\n".toUTF8.data.toList) "Actual parser-only snapshot acquired links or changed bytes"
  IO.FS.writeFile (out / "verified.txt") "true\n"

end Progred.LinkedTextCheck

unsafe def main (args : List String) : IO Unit := do
  if let ["--trusted-check-worker",input,output] := args then Progred.NativeCheck.worker input output
  else if args == ["generic"] then
    enableInitializersExecution
    initSearchPath (← findSysroot) [".lake/build/lib/lean"]
    Progred.LinkedTextCheck.generic (← Run.Runtime.load)
  else if args == ["repeated"] then
    enableInitializersExecution
    initSearchPath (← findSysroot) [".lake/build/lib/lean"]
    let doc ← Progred.LinkedTextCheck.repeatFixture
    Progred.LinkedTextCheck.repeated (← Run.Runtime.load) doc
  else Progred.LinkedTextCheck.main args
