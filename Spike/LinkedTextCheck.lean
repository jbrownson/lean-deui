import Progred.NativeCheck
import Progred.LeanAuthoritative.Capture
import Progred.Spec
import Spike.Shown
import Spike.Script
import Deui.WebWire
import Embedded.Examples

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
  let m : Model := { preset := .all }
  let w : Boxed.Window := { m := m.taken,d := ⟨1,1⟩,width := .ofDevice width,height := .ofDevice 900 }
  let start := (← Outside.given give w).1.sent
  let w ← play give start ("<c-o> <c-a> " ++ file ++ " <enter>")
  check (w.m.file == some file && w.m.prompt.isNone && w.m.preset == .all) "Actual File Open failed"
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
  snapshot out s!"toolpaths-{width}-typed-token" edited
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
  let w : Boxed.Window := {m := ({doc,preset := .all} : Model).taken,d := ⟨1,1⟩,width := .ofDevice 900,height := .ofDevice 700}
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
    let model : Model := {doc := fallback,preset := .all}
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

/-- Read the actual native layout, not a separate explanation of it. -/
def visibleText (w : Boxed.Window) : String :=
  "\n".intercalate (w.page.pieces.flatMap fun p => plainOf p.fitted.placed)

def partText (w : Boxed.Window) (path : Path) : String :=
  "\n".intercalate ((w.page.pieces.filter fun p =>
    p.fitted.placed.rooms.any fun (mark,_,_) => match mark with
      | .text p => p == path
      | _ => false).flatMap fun p => plainOf p.fitted.placed)

def fieldPoint (w : Boxed.Window) (path : Path) : IO Point := do
  for (base,piece) in w.presented.placed do
    for (mark,origin,room) in piece.fitted.placed.rooms do
      if let .text p := mark then
        if p == path then
          let point := w.origin + base + origin + (⟨room.width.half,0⟩ : Point)
          if pointVisible w point then return point
  throw (IO.userError "Missing actual mixed-document editable field")

def appendEntry (xs : Elements) (v : Value) : Elements × Path :=
  let pos := Position.between ((xs.toList.getLast?).map Prod.fst) none
  (xs.set pos trivial v, Display.entryAt pos)

def partOf (field : CellId) : Value :=
  Prelude.call Builtin.Layout.part [(Builtin.Layout.partField,.cell field)]

def withProjection (kind : Value) (projection : Value) : Value :=
  (kind.set [.key Kinds.projection] projection).getD kind

/-- A real parsed Lean declaration, a real existing Evidence domain
projection, a genuine Skinny expression containing a computed custom
projection, and an ordinary scalar share the same notebook. No mode or
filename heuristic is involved. The compiler-authoritative module
fixture remains a separate strictly typed source document. -/
unsafe def mixed (rt : Run.Runtime) (out : System.FilePath) : IO Unit := do
  -- Runtime.load and compiler checks may finish with initializer execution
  -- disabled. This harmless local test explicitly runs Lean's full frontend,
  -- like the native trusted import worker, rather than accepting recovery.
  enableInitializersExecution
  let bytes := "def mixedReading (n : Nat) : Nat := n + 1"
  let parsed ← LeanImport.importSource "MixedReading.lean" bytes.toUTF8 true
  check (!parsed.hasErrors && parsed.recoveredRegions == 0 && parsed.blocks.length == 1 &&
    parsed.blocks.head?.any (·.heading == "def mixedReading"))
    s!"Mixed fixture must be one actual complete parsed declaration, diagnostics: {parsed.diagnostics}"
  let source ← LeanImport.asDocument "MixedReading.lean" parsed
  let some sourceRoot := source.root | throw (IO.userError "Missing imported source")
  let some (.list first) := sourceRoot.field? Kinds.entries | throw (IO.userError "Missing real source entries")
  let .ok ev ← GidText.parse Progred.Embedded.evidence | throw (IO.userError "Evidence fixture malformed")
  let some (.record evidenceFields) := ev.root | throw (IO.userError "Evidence fixture not a record")
  let some claim := evidenceFields.toList.findSome? (fun (_,v) => do
    let k ← v.kind?
    guard (ev.name? Builtin.library k == some "Claim")
    return v) | throw (IO.userError "Missing real Claim value")
  let some claimKind := claim.kind? | throw (IO.userError "Missing Claim kind")
  let some (.record claimFields) := some claim | throw (IO.userError "Claim not record")
  let some (titleField,title) := claimFields.toList.find? (fun (k,v) =>
    ev.name? Builtin.library k == some "Headline" && v.text?.isSome) | throw (IO.userError "Missing real Claim title")

  let (genericDoc,genericRelative) := genericDocument 0
  let some genericRoot := genericDoc.root | throw (IO.userError "Missing computed custom record")
  let some genericKind := genericRoot.kind? | throw (IO.userError "Missing computed custom kind")
  let some genericDef := genericDoc.definition? genericKind | throw (IO.userError "Missing custom definition")
  let some genericProgram := genericDef.field? Kinds.projection | throw (IO.userError "Missing projection program")
  let some genericBody := genericProgram.field? Kinds.body | throw (IO.userError "Missing projection body")
  let amountField ← CellId.new
  let projected := Prelude.column [Prelude.words "Measured specimen",genericBody,partOf amountField]
  let some program := genericProgram.set [.key Kinds.body] projected | throw (IO.userError "Missing editable program")
  let some custom := genericRoot.set [.key amountField] (Value.f64 21.0) | throw (IO.userError "Missing editable amount")
  -- This is an actual expression accepting a record as a Value; its
  -- custom projection must not pick up the enclosing expression's syntax.
  let call := Prelude.call Builtin.Layout.field [(Builtin.Layout.fieldOf,custom),
    (Builtin.Layout.fieldLabel,.cell amountField)]
  let some add := Builtin.functions.find? (·.name == "add") | throw (IO.userError "Missing built-in add")
  let eval := Value.ofKind Kinds.evaluation [(Kinds.expression,
    Prelude.call add.id ((add.params.map Prod.fst).zip [Value.f64 7.0,Value.f64 8.0]))]
  let (first,customPath) := appendEntry first call
  let customPath := customPath ++ [.key Builtin.Layout.fieldOf]
  let (first,claimPath) := appendEntry first claim
  let titlePath := claimPath ++ [.key titleField]
  let (first,plainPath) := appendEntry first (Value.f64 19.0)
  let (first,_) := appendEntry first eval
  let some root := sourceRoot.set [.key Kinds.entries] (.list first) | throw (IO.userError "Cannot append actual entries")
  let mut cells := source.cells
  for (k,v) in ev.cells.toList ++ genericDoc.cells.toList do
    if let some old := cells[k]? then
      check (old == v) "Independent fixture identities collided"
    else cells := cells.insert k v
  cells := cells.insert genericKind (withProjection genericDef program) |>.insert amountField (Builtin.named "amount")
  let doc : Document := {root := some root,cells}
  let files ← Outside.Files.inMemory (some (GidText.writeCompact doc Builtin.library))
  let give := Outside.edits rt (← IO.mkRef {}) (← IO.mkRef []) (← IO.mkRef {}) files .none (← Outside.Clipboard.inMemory)
  -- Open by the real editor action from a deliberately inspected previous
  -- document. A fresh document must not inherit an editing mode.
  let raw : Boxed.Window := {m := ({ preset := .raw } : Model).taken,d := ⟨1,1⟩,width := .ofDevice 1400,height := .ofDevice 1000}
  let empty := (← Outside.given give raw).1.sent
  let w ← play give empty "<c-o> <c-a> mixed.gid <enter>"
  check (sameDoc w.m.doc doc && w.m.preset == .all && w.m.file == some "mixed.gid")
    "Normal File Open did not compose the actual mixed graph"
  let shown := visibleText w
  check (shown.contains "def mixedReading" && shown.contains "Measured specimen" &&
    shown.contains (title.text?.getD "") && shown.contains "Supports" && shown.contains "#eval" &&
    shown.contains "7.0" && shown.contains "8.0" && shown.contains "↦ 15 : Float")
    s!"Mixed natural projections missing: {shown}"
  check ((partText w (customPath ++ [.key amountField])).contains "21 f64" &&
    (partText w plainPath).contains "19 f64")
    s!"Custom or ordinary numeric field inherited code notation: {shown}"
  check (w.m.layouts.val.any fun
      | .computed _ r _ => r == custom
      | _ => false) "Actual custom projection didn't evaluate inside the expression"
  check (w.m.doc.lookup? w.m.library claimKind == ev.lookup? Builtin.library claimKind)
    "Existing domain projection definition changed"
  snapshot out "mixed-normal" w

  -- The address is an actual generic custom projection inside an
  -- expression, not an imitation of a source token.
  let linkedPath := customPath ++ genericRelative
  let (link,p) ← linkPoint w linkedPath
  check (link.address.anchor.isNone) "Generic field accidentally became a source anchor"
  let focused ← play give w s!"@c:{p.x.count},{p.y.count}"
  let edited ← play give focused "<c-a> beta <enter> <c-[>"
  let some expected := doc.set linkedPath (.text "beta") | throw (IO.userError "Missing original actual link")
  check (sameDoc edited.m.doc expected && edited.m.undo.length == 1)
    "Mixed addressed projection edit changed the wrong graph"
  let (newLink,_) ← linkPoint edited linkedPath
  check (newLink.expected == "beta") "Computed custom layout did not recompose"
  let restored ← play give edited "<c-z>"
  check (sameDoc restored.m.doc doc) "Generic mixed link exact undo failed"
  let reopened ← play give restored "<c-o> <c-a> mixed.gid <enter>"
  let point ← fieldPoint reopened titlePath
  let editing ← play give reopened s!"@{point.x.count},{point.y.count}"
  check (editing.m.selection.any (fun sel => sel.path == titlePath)) "Actual Claim title mark did not select its graph occurrence"
  let changed ← play give editing "<enter> <c-a> Measured <space> claim <enter>"
  let some expectedClaim := doc.set titlePath (.text "Measured claim") | throw (IO.userError "Claim not writable")
  check (sameDoc changed.m.doc expectedClaim && (visibleText changed).contains "Measured claim")
    s!"Existing domain projection did not edit its real title, actual={(changed.m.at? titlePath).bind Value.text?}, text={visibleText changed}"
  let backed ← play give changed "<c-z>"
  check (sameDoc backed.m.doc doc) "Existing domain mixed undo failed"
  let sourceOnly := {backed.m.doc with root := source.root}
  check ((← getOK (LeanData.exportBytes sourceOnly)) == bytes.toUTF8.data.toList)
    "Mixed editing changed imported source bytes"
  let plain ← play give backed "<c-2>"
  check (!(visibleText plain).contains "Measured specimen" && sameDoc plain.m.doc doc)
    "Plain inspection failed to reveal stored fields or edited the graph"
  let raw ← play give plain "<c-3>"
  check (!(visibleText raw).contains "Measured specimen" && sameDoc raw.m.doc doc)
    "Raw inspection failed to reveal stored fields or edited the graph"
  let normal ← play give raw "<c-1>"
  check ((visibleText normal).contains "Measured specimen" && sameDoc normal.m.doc doc)
    "General projected view did not recover after inspection"
  IO.println "Mixed actual parser import, computed custom operand, Evidence Claim, ordinary Float/Lean expression, linked edit, domain edit/Undo, exact export and inspection passed"

private unsafe def changedWindow (give : Outside.Effects) (w : Boxed.Window) (key : CellId) (v : Value) :
    IO Boxed.Window := do
  let some changed := w.m.write [.define key v] | throw (IO.userError "Cannot write projection definition")
  let (next,left) ← Outside.given give (w.edited changed.emitted).settled
  check (!left && Deui.run sceneEdits next.frame w.scene == next.scene) "Definition change lost incremental scene"
  let result := next.sent
  checkWindow result
  return result

/-- A kind-definition override of a registered semantic kind, including
an authored root notebook, changes the composition immediately. Pending
or failed graph projections expose the actual record, not another native
projection. Undo restores all identities and the original projection. -/
unsafe def overrides (rt : Run.Runtime) (out : System.FilePath) : IO Unit := do
  let funArg ← CellId.new
  let built := Value.ofKind Kinds.lambda [(Kinds.name,Value.text "scaled"),(Kinds.params,.list .nil),
    (Kinds.body,Value.f64 42.0)]
  let root := Value.ofKind Kinds.notebook [(Kinds.entries,Value.listOf [built])]
  let doc : Document := {root := some root,cells := ({} : Std.ExtTreeMap CellId Value).insert funArg (Builtin.named "record")}
  let give := Outside.edits rt (← IO.mkRef {}) (← IO.mkRef []) (← IO.mkRef {}) (← Outside.Files.inMemory)
    .none (← Outside.Clipboard.inMemory)
  let start : Boxed.Window := {m := ({doc} : Model).taken,d := ⟨1,1⟩,width := .ofDevice 1100,height := .ofDevice 800}
  let w := (← Outside.given give start).1.sent
  snapshot out "registered-kind" w
  check ((visibleText w).contains "def scaled" && (visibleText w).contains "42.0")
    s!"Registered lambda not natural: {visibleText w}"
  let lambdaKind := Builtin.kind "Function" [Kinds.name,Kinds.params,Kinds.body]
  let program := Value.ofKind Kinds.lambda [(Kinds.params,Value.listOf [.cell funArg]),
    (Kinds.body, Prelude.column [Prelude.words "Authored function",
      Prelude.disclose "Derived details" (Prelude.words "Derived content"),partOf Kinds.body])]
  let authored ← changedWindow give w Kinds.lambda (withProjection lambdaKind program)
  check ((visibleText authored).contains "Authored function" && !(visibleText authored).contains "def scaled" &&
    (visibleText authored).contains "42 f64" && authored.m.layouts.val.any (fun
      | .computed _ r _ => r == built
      | _ => false))
    s!"Computed built-in override lost priority or native code context leaked: {visibleText authored}"
  check (authored.m.doc.root == doc.root) "Overriding projection rewrote the data"
  snapshot out "authored-registered-kind" authored
  let some pos := (Display.notebookEntries? doc.root).bind (fun xs => xs.toList.head?.map Prod.fst) |
    throw (IO.userError "No stored lambda occurrence")
  let path := Display.entryAt pos
  let selected := (authored.edited (authored.m.rest path).emitted).settled.sent
  check (selected.m.projectedDisclosure built && selected.m.foldTarget? true == some path &&
    (visibleText selected).contains "Derived content") "Winning computed disclosure not eligible"
  let collapsed ← play give selected "<c-up>"
  check (!(visibleText collapsed).contains "Derived content" && collapsed.m.foldTarget? false == some path &&
    sameDoc collapsed.m.doc authored.m.doc) "Actual keyboard collapse did not use authored layout"
  let plainProgram := Value.ofKind Kinds.lambda [(Kinds.params,Value.listOf [.cell funArg]),
    (Kinds.body, Prelude.column [Prelude.words "Revised function",partOf Kinds.body])]
  let changedDisclosure ← changedWindow give collapsed Kinds.lambda (withProjection lambdaKind plainProgram)
  check (!(changedDisclosure.m.projectedDisclosure built) && changedDisclosure.m.foldTarget? false == none &&
    changedDisclosure.m.foldTarget? true == none && (visibleText changedDisclosure).contains "Revised function")
    "Removed authored disclosure left stale fold eligibility"
  snapshot out "revised-registered-kind" changedDisclosure
  let old ← play give changedDisclosure "<c-z>"
  check (sameDoc old.m.doc authored.m.doc && old.m.projectedDisclosure built)
    "Undo did not restore winning authored disclosure"
  let restored ← play give old "<c-z>"
  check (sameDoc restored.m.doc doc && (visibleText restored).contains "def scaled" &&
    (visibleText restored).contains "42.0") "Undo failed to restore registered notation"
  let invalid ← changedWindow give restored Kinds.lambda (withProjection lambdaKind (Value.text "not a projection"))
  check (!(visibleText invalid).contains "def scaled" && (visibleText invalid).contains "Function" &&
    (visibleText invalid).contains "42 f64" && invalid.m.projectionErrors.val.any (·.1 == Kinds.lambda))
    s!"Invalid declared projection silently used registered code: {visibleText invalid}"
  let restored ← play give invalid "<c-z>"
  let notebook := Builtin.kind "Notebook" [Kinds.entries]
  let bookProjection := Prelude.column [Prelude.words "Authored notebook",partOf Kinds.entries]
  let authoredBook ← changedWindow give restored Kinds.notebook (withProjection notebook bookProjection)
  check ((visibleText authoredBook).contains "Authored notebook" && authoredBook.page.pieces.length == 1 &&
    authoredBook.m.doc.root == doc.root && (visibleText authoredBook).contains "def scaled")
    s!"Authored root notebook split or masked its children: {visibleText authoredBook}"
  snapshot out "authored-root-notebook" authoredBook
  let bookProjection₂ := Prelude.column [Prelude.words "Changed notebook",partOf Kinds.entries]
  let revised ← changedWindow give authoredBook Kinds.notebook (withProjection notebook bookProjection₂)
  check ((visibleText revised).contains "Changed notebook" && !(visibleText revised).contains "Authored notebook")
    "Redefinition didn't recompose root"
  let restored ← play give revised "<c-z> <c-z>"
  check (sameDoc restored.m.doc doc && restored.page.pieces.length == 2 &&
    !(visibleText restored).contains "Authored notebook" && (visibleText restored).contains "def scaled")
    "Root notebook exact Undo didn't restore standard incremental entries"
  IO.println "Computed override of registered lambda, failure fallback, field context invalidation, authored root notebook and exact Undo passed"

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
  mixed rt out
  overrides rt out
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
  else if let ["mixed",out] := args then
    enableInitializersExecution
    initSearchPath (← findSysroot) [".lake/build/lib/lean"]
    IO.FS.createDirAll out
    let rt ← Run.Runtime.load
    Progred.LinkedTextCheck.mixed rt out
    Progred.LinkedTextCheck.overrides rt out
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
