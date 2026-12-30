import Progred.Outside
import Progred.CamExport
import Progred.IdealTimelineRender
import Progred.MaterialReview
import Spike.Script

/-! Native headless window replay of ordinary material-review graphs.
All authored changes are pointer/key actions on the actual editor.
No platform window, machine controller, mock projection, or source writes. -/
namespace Progred.MaterialReviewEditorCheck
open Progred Lean Deui

def check (ok : Bool) (why : String) : IO Unit := unless ok do throw (IO.userError why)

def checked {α : Type} : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError e)

def sameDoc (a b : Document) : Bool :=
  a.root == b.root && a.cells.toList == b.cells.toList

def exported (w : Boxed.Window) : String := GidText.write w.m.doc w.m.library

def visitKey (v : Visit) : Option Display.Focus × Option Path := (v.focus,v.selection)

def sameTrail (a b : List Visit) : Bool := a.map visitKey == b.map visitKey

def coord (n : Int) : Float := if n < 0 then -n.natAbs.toFloat else n.natAbs.toFloat

structure Hit where
  text : String
  point : Deui.Point

partial def texts (origin : Deui.Point) : Scene → List Hit
  | .group p xs | .clip p xs _ _ => xs.flatMap (texts (origin+p))
  | .shape (.text p _ _ _ text) => [⟨text,origin+p⟩]
  | _ => []

def inScene (w : Boxed.Window) (needle : String) : Bool :=
  (texts ⟨0,0⟩ w.scene).any (fun h => h.text.contains needle)

def clickEvent (p : Deui.Point) (mods : UInt32 := 0) : List App.Event :=
  [.press (coord p.x.count) (coord p.y.count) 0 true 1 mods,
   .press (coord p.x.count) (coord p.y.count) 0 false 1 mods]

def visible (w : Boxed.Window) (p : Deui.Point) : Bool :=
  p.x.count ≥ 0 && p.y.count ≥ 0 && p.x.count < w.width.count && p.y.count < w.height.count

structure Context where
  async : Outside.AsyncEval
  effects : Outside.Effects
  cache : IO.Ref Outside.Projections

unsafe def context (rt : Run.Runtime) : IO Context := do
  let work ← SavedOpen.Work.new
  let async ← Outside.AsyncEval.new (savedOpen := some work)
  let cache ← IO.mkRef {}
  let effects := Outside.editsAsync rt (← IO.mkRef []) cache async Outside.Files.onDisk .none
    (← Outside.Clipboard.inMemory)
  return ⟨async,effects,cache⟩

/-- Same async saved-open installation and Scene edit contract as native
Main. Use normal events; no direct authored document mutation. -/
unsafe def tick (ctx : Context) (w : Boxed.Window) (events : List App.Event := []) :
    IO Boxed.Window := do
  let candidate ← Outside.batch ctx.effects w (App.batches events)
  ctx.async.savedViewport candidate
  let edits ← ctx.effects.respond candidate.m
  let ready ← ctx.async.takeSavedReady
  let (edited,_) := if edits.isEmpty then (candidate,false)
    else SavedOpen.installOrEdit candidate edits ready
  let next := if edits.isEmpty then candidate else edited.settled.pruneView
  let frame := if events.isEmpty && edits.isEmpty then [] else next.frame
  check (Deui.run sceneEdits frame w.scene == next.scene) "Native Scene edits differ from full actual scene"
  check (next.m.log.isEmpty && (next.m.selection.isNone || next.reading.drawn next.m))
    "Unaccounted editor edit or undrawn native selection"
  return next.sent

unsafe def keys (ctx : Context) (w : Boxed.Window) (s : String) : IO Boxed.Window := do
  let mut w := w
  for e in script s do w ← tick ctx w [e]
  return w

/-- Identify an actual current grouped timeline; an old revision link
never counts as a fresh preview or fresh raster. -/
def currentReview (w : Boxed.Window) : Option (ViewKey × Nat × Bool × List Graphic) :=
  w.m.layouts.val.findSome? fun
    | .layer _ _ answer =>
      let (partial_,gs) := match answer with
        | .ready gs => (false,gs)
        | .progress _ _ _ gs => (true,gs)
        | _ => (false,[])
      gs.findSome? fun g =>
        match g.linkOf with
        | some (.viewControl key (.focusGroup _ _ _ rev) total _) =>
          if rev == w.m.reviewRevision then some (key,total,partial_,gs) else none
        | some (.viewControl key (.seekRange _ _ rev) total _) =>
          if rev == w.m.reviewRevision then some (key,total,partial_,gs) else none
        | _ => none
    | _ => none

def timelineRaster (w : Boxed.Window) : Option RasterSource := do
  let (_,_,_,gs) ← currentReview w
  gs.findSome? fun
    | .raster _ _ _ _ im _ => some im
    | _ => none

unsafe def settle (ctx : Context) (initial : Boxed.Window) (label : String := "")
    (started : Option Nat := none) : IO Boxed.Window := do
  let now ← IO.monoNanosNow
  let start := started.getD now
  let ack := (now-start)/1000
  let mut first : Option Nat := none
  let mut partialTime : Option Nat := none
  let mut w := initial
  for _ in [:12000] do
    if let some (_,_,partial_,gs) := currentReview w then
      if gs.any (fun g => match g with | .raster .. => true | _ => false) then
        let t := ((← IO.monoNanosNow)-start)/1000
        if first.isNone then first := some t
        if partial_ && partialTime.isNone then partialTime := some t
    if !(← ctx.async.busy) then
      check ((currentReview w).all (fun (_,_,p,_) => !p)) "Settled with partial grouped layer"
      unless label.isEmpty do
        IO.println s!"MATERIAL UI {label}: replay_ack_us={ack} first_current_preview_replay_us={first} first_partial_replay_us={partialTime} settle_replay_us={((← IO.monoNanosNow)-start)/1000}"
      return w
    IO.sleep 10
    w ← tick ctx w
  throw (IO.userError s!"Native material replay timeout: {label}")

unsafe def initial (ctx : Context) : IO Boxed.Window := do
  let w : Boxed.Window := {
    m := ({nativeLibraries := true} : Model).taken
    d := ⟨1,1⟩, width := .ofDevice 1440, height := .ofDevice 900}
  settle ctx (← tick ctx w)

unsafe def openFile (ctx : Context) (w : Boxed.Window) (path : String) : IO Boxed.Window := do
  let asked ← keys ctx w "<c-o>"
  let asked ← if asked.m.prompt matches some (.discard .open_ _) then keys ctx asked "<enter>" else pure asked
  check (asked.m.prompt matches some (.path .open_ _ _)) "Ordinary native Open path chooser missing"
  let typed ← tick ctx (← keys ctx asked "<c-a>") [.text path]
  let t ← IO.monoNanosNow
  let opened ← settle ctx (← keys ctx typed "<enter>") "ordinary Open" (some t)
  check (opened.m.file == some path && !opened.m.dirty && opened.m.undo.isEmpty)
    "Ordinary saved graph did not open cleanly"
  return opened

/-- Use only the actual, writable, drawn occurrence of an exact storage
address. No fallback to a label having the same displayed spelling. -/
def pointAt (w : Boxed.Window) (where_ : Location) : Option (Path × Deui.Point) := Id.run do
  for (base,piece) in w.presented.placed do
    for (mark,origin,room) in piece.fitted.placed.rooms do
      if let some o := mark.stop? then
        if o.kind == .value && w.m.doc.location? o.path == some where_ &&
            w.m.doc.writable w.m.library o.path then
          let p := origin + (⟨room.width.half,0⟩ : Point)
          if (Boxed.hitAt piece p).any (fun h => h.target.path == o.path && h.target.kind == .value) then
            let screen := w.origin+base+p
            if visible w screen then return some (o.path,screen)
  return none

unsafe def selectAt (ctx : Context) (w : Boxed.Window) (loc : Location) :
    IO Boxed.Window := do
  let some (path,point) := pointAt w loc
    | throw (IO.userError "Actual editable occurrence unavailable at requested exact Location")
  let w ← tick ctx w (clickEvent point)
  check (w.m.selection.any (fun s => s.path == path && w.m.doc.location? s.path == some loc))
    "Physical click did not select the exact storage address"
  return w

unsafe def choose (ctx : Context) (w : Boxed.Window) (name detail : String)
    (expected : CellId) : IO Boxed.Window := do
  let some selected := w.m.selection | throw (IO.userError "Select actual value before chooser")
  let some loc := w.m.doc.location? selected.path | throw (IO.userError "Chooser storage address absent")
  let queried ← tick ctx w [.text name]
  let some row := queried.m.offers.findIdx? (fun o => o.text == name && o.detail == detail)
    | throw (IO.userError s!"Actual chooser did not offer {name}/{detail}: {(queried.m.offers.take 8).map (·.text)}")
  let some (p,room) := queried.laid.roomOf (.offer row)
    | throw (IO.userError s!"Actual chooser row not drawn: {name}")
  let point : Point := p + ⟨room.width.half,0⟩
  let picked ← tick ctx queried (clickEvent point)
  let some expectedDoc := w.m.doc.set selected.path (.cell expected)
    | throw (IO.userError "Selected reference not writable")
  check (sameDoc picked.m.doc expectedDoc && picked.m.doc.location? selected.path == some loc &&
    picked.m.undo.length == w.m.undo.length+1) "Chooser did not replace exactly the requested stored reference"
  return picked

unsafe def chooseAt (ctx : Context) (w : Boxed.Window) (loc : Location)
    (name detail : String) (expected : CellId) : IO Boxed.Window := do
  choose ctx (← selectAt ctx w loc) name detail expected

unsafe def boolean (ctx : Context) (w : Boxed.Window) (id : CellId) (value : Bool) :
    IO Boxed.Window := do
  let name := if value then "true" else "false"
  chooseAt ctx w ⟨.cell id,[.key Kinds.value]⟩ name "value wrapper" (if value then Kinds.true_ else Kinds.false_)

unsafe def editNumber (ctx : Context) (w : Boxed.Window) (loc : Location) (word : String)
    (expected : Value) : IO Boxed.Window := do
  let selected ← selectAt ctx w loc
  let some path := selected.m.selection.map (·.path) | throw (IO.userError "Numeric selection vanished")
  let some expectedDoc := selected.m.doc.set path expected | throw (IO.userError "Numeric location not writable")
  let typed ← tick ctx (← keys ctx selected "<c-a>") [.text word]
  let next ← keys ctx typed "<enter>"
  check (sameDoc next.m.doc expectedDoc && next.m.undo.length == w.m.undo.length+1)
    "Numeric edit changed more than its actual literal or failed to commit"
  return next

unsafe def browseDefinition (ctx : Context) (w : Boxed.Window) (name : String) (id : CellId) :
    IO Boxed.Window := do
  let search ← tick ctx (← keys ctx w "<c-l>") [.text name]
  let some (.browse b) := search.m.prompt | throw (IO.userError "Ordinary graph browser missing")
  let some row := (search.m.browseRows b).head? | throw (IO.userError "Definition search yielded no result")
  check (row.cell == some id && row.name == name) "Definition browser did not resolve actual identity"
  let focused ← settle ctx (← keys ctx search "<enter> <enter>")
  check (focused.m.focus.any (fun f => f.place == ⟨.cell id,[]⟩) &&
      sameDoc focused.m.doc w.m.doc) "Ordinary graph browser did not focus actual original definition"
  return focused

unsafe def back (ctx : Context) (w : Boxed.Window) : IO Boxed.Window := do
  settle ctx (← keys ctx w "<c-[>")

unsafe def saveOpen (ctx : Context) (w : Boxed.Window) (path : String) :
    IO Boxed.Window := do
  let exact := exported w
  let saved ← settle ctx (← keys ctx w "<c-s>")
  check (!saved.m.dirty && (← IO.FS.readFile path) == exact) "Actual Save changed canonical graph bytes"
  let blank ← settle ctx (← keys ctx saved "<c-n>")
  check (blank.m.doc.root.isNone && blank.m.doc.cells.isEmpty) "Actual New did not clear document"
  let opened ← openFile ctx blank path
  check (exported opened == exact && opened.m.viewCursors.isEmpty && opened.m.focus.isNone)
    "Actual Save/New/Open changed graph or persisted view state"
  return opened

def controlId (doc : Document) (name : String) : IO CellId := do
  let (id,_) ← checked (CamExport.uniqueNamedCell doc name)
  return id

unsafe def plan (rt : Run.Runtime) (w : Boxed.Window) (id : CellId) :
    IO CAD.MaterialReview.Plan := do
  let t ← IO.monoNanosNow
  let v ← checked (← CamExport.evalAt rt w.m.doc id [] CAD.MaterialReview.Answer
    (mkConst ``CAD.MaterialReview.Answer))
  IO.println s!"MATERIAL independent typed graph plan (conversion + elaboration + strategy evaluation), us={((← IO.monoNanosNow)-t)/1000}"
  return v

unsafe def layer (rt : Run.Runtime) (w : Boxed.Window) (id : CellId) :
    IO Prelude.IdealTimelineRequest := do
  let .idealTimeline r ← CamExport.evalAt rt w.m.doc id [] Prelude.LayerOutput (mkConst ``Prelude.LayerOutput)
    | throw (IO.userError "Current real authored preview did not yield ordinary ideal timeline")
  return r

def exactPixels (r : Prelude.IdealTimelineRequest) (world : CAD.IdealSweep.SweepRows)
    (k : Nat) : ByteArray :=
  StockRender.rgba (CAD.render ((world.prefix k).build.field r.field.run) r.size r.material r.resolution)

def checkPrefix (w : Boxed.Window) (r : Prelude.IdealTimelineRequest)
    (p : CAD.MaterialReview.Plan) (k : Nat) : IO ViewKey := do
  let some (key,total,partial_,_) := currentReview w | throw (IO.userError "Missing current actual timeline")
  check (!partial_ && total == p.prepared.world.sweeps.length &&
    w.m.viewCursor key total == k && inScene w s!"Completed segments  {k} / {total}" &&
    (timelineRaster w).any (fun im => im.rgba.data == (exactPixels r p.prepared.world k).data))
    "Actual current timeline or native pixels differ from independent ideal absolute-prefix reference"
  return key

/-- Discover the bundled noncube from the actual presented Examples menu.
An embedded example opens as a clean unsaved copy, not a path alias. -/
unsafe def bundledNoncube (rt : Run.Runtime) (path : String) : IO Unit := do
  let ctx ← context rt
  let w ← initial ctx
  let command := Command.example .materialReview
  let some menu := Menu.all.findIdx? (fun m => m.commands.contains command)
    | throw (IO.userError "Actual material example menu missing")
  let some index := Menu.all[menu]?.bind (fun m => m.commands.findIdx? (· == command))
    | throw (IO.userError "Actual material example entry missing")
  let click := fun (current : Boxed.Window) (tag : Nat) => do
    let target := Boxed.Target.menu tag
    let some (p,room) := current.laid.roomOf target
      | throw (IO.userError "Material example target not laid out")
    let at_ := p + ⟨room.width.half,0⟩
    check (visible current at_ && current.laid.targetAt at_ == some target)
      "Material example menu target not visibly hittable"
    tick ctx current (clickEvent at_)
  let menuOpen ← click w menu
  check (inScene menuOpen command.label) "Material example label not presented"
  let opened ← settle ctx (← click menuOpen (Menu.entryTag+index))
  check (sameDoc opened.m.doc (← CamExport.readDoc path) &&
    opened.m.file.isNone && !opened.m.dirty && opened.m.undo.isEmpty &&
    opened.m.redo.isEmpty && inScene opened "Material-aware ideal review")
    "Bundled material review did not open as the exact clean notebook copy"
  check ((currentReview opened).any (fun (_,n,p,_) => n == 4 && !p) &&
    (timelineRaster opened).isSome) "Bundled material example timeline not evaluated"
  IO.println "PASS actual Examples menu material review opens exact clean independent notebook and settles timeline"

unsafe def noncube (rt : Run.Runtime) (path : String) : IO Unit := do
  let ctx ← context rt
  let original ← CamExport.readDoc path
  let w ← openFile ctx (← initial ctx) path
  check (sameDoc w.m.doc original && inScene w "Material-aware ideal review" &&
      inScene w "Finite sample witnesses") "Actual ordinary noncube notebook missing"
  let w ← settle ctx (← tick ctx w [.resize 1440 1900])
  let pid ← controlId original "asymmetric material plan"
  let rid ← controlId original "asymmetric review preview"
  let earlier ← controlId original "earlier cut enabled"
  let selectionId ← controlId original "sample-witness selection"
  let enable ← controlId original "show sample evidence"
  let evidenceRow ← controlId original "evidence row"
  let before ← plan rt w pid
  let r ← layer rt w rid
  let _ ← checkPrefix w r before 4
  check (inScene w "Evidence report is off") "Initial report is not visibly lazy"
  let base := exported w
  let t ← IO.monoNanosNow
  let changed ← settle ctx (← boolean ctx w earlier false) "earlier cut off" (some t)
  let p ← plan rt changed pid
  let some stage := p.trace[1]? | throw (IO.userError "Missing edited asymmetric witness stage")
  let some batch := stage.batch | throw (IO.userError "Missing edited asymmetric batch")
  check (p.prepared.world.sweeps.length == 5 &&
    batch.value.groups.map (fun g => g.rows.map (·.witnessed)) == [[21,21,21,21,0],[21]])
    "Actual earlier-stock control failed to change downstream witness decisions"
  let _ ← checkPrefix changed (← layer rt changed rid) p 5
  let restored ← settle ctx (← keys ctx changed "<c-z>")
  check (exported restored == base) "Earlier-stage Undo failed"
  let t ← IO.monoNanosNow
  let all ← settle ctx (← boolean ctx restored selectionId false) "explicit keep all" (some t)
  let pAll ← plan rt all pid
  let some allStage := pAll.trace[1]? | throw (IO.userError "Missing explicit all stage")
  check (allStage.selection == some .all && pAll.prepared.world.sweeps.length == 6) "Explicit full-candidate selection did not retain original rows"
  let _ ← checkPrefix all (← layer rt all rid) pAll 6
  let w ← settle ctx (← keys ctx all "<c-z>")
  check (exported w == base) "Selection Undo failed"
  let w ← settle ctx (← boolean ctx w enable true)
  check (inScene w "3/5 rows witnessed" && inScene w "No material observed at these samples" &&
    inScene w "No witness") "Actual rendered report lacks observed no-witness / uncertainty"
  let w ← settle ctx (← editNumber ctx w ⟨.cell evidenceRow,[.key Kinds.value]⟩ "1" (Value.u64 1))
  check (inScene w "21/21 probes witnessed material" && inScene w "First witness:")
    "Actual rendered report lacks positive sample evidence"
  let positive := exported w
  -- The probe policy is ordinary authored list data. Navigate the actual
  -- definition, edit its first stable list occurrence, then ordinary Back.
  let times ← controlId original "probe times"
  let some (.list items) := (w.m.doc.definition? times).bind (·.field? Kinds.value)
    | throw (IO.userError "Probe list missing")
  let some (pos,_) := items.toList.head? | throw (IO.userError "Probe list empty")
  let w ← browseDefinition ctx w "probe times" times
  let loc : Location := ⟨.cell times,[.key Kinds.value,.element pos]⟩
  let invalid ← editNumber ctx w loc "2" (Value.f64 2)
  let invalid ← back ctx invalid
  check (inScene invalid "Material witness times must be 1..8 finite samples in [0,1]" &&
    (timelineRaster invalid).isNone) "Invalid probe must remove current raster and show explicit failure"
  let bad := exported invalid
  let repaired ← settle ctx (← keys ctx invalid "<c-z>")
  check (exported repaired == positive && inScene repaired "21/21 probes witnessed material")
    "Physical Undo did not repair probe policy and current evidence"
  let invalid2 ← settle ctx (← keys ctx repaired "<c-y>")
  check (exported invalid2 == bad && (timelineRaster invalid2).isNone &&
    inScene invalid2 "Material witness times must be 1..8 finite samples in [0,1]")
    "Physical Redo did not restore exact invalid policy"
  let w ← settle ctx (← keys ctx invalid2 "<c-z>")
  -- Supersede the running actual strategy pass by another ordinary
  -- user edit before any explicit settle; old revision cannot be current.
  let changed ← boolean ctx w earlier false
  let revision := changed.m.reviewRevision
  check (← ctx.async.busy) "Rapid edit test did not overlap an active native evaluation"
  let rapid ← keys ctx changed "<c-z>"
  check (rapid.m.reviewRevision > revision && exported rapid == positive)
    "Rapid Undo did not supersede actual graph edit"
  let w ← settle ctx rapid "rapid edit + Undo"
  check (inScene w "21/21 probes witnessed material" &&
    (currentReview w).any (fun (_,total,partial_,_) => total == 4 && !partial_))
    "Obsolete material pass replaced restored graph or current evidence"
  let _ ← checkPrefix w (← layer rt w rid) (← plan rt w pid) 4
  let w ← saveOpen ctx w path
  check (inScene w "21/21 probes witnessed material" && exported w == positive)
    "Physical Save/New/Open did not restore ordinary evidence and identities"
  IO.println "PASS actual noncube pointer/chooser earlier-stock and selection controls, positive/no-witness report, invalid probe/repair, rapid Undo, Save/New/Open"

/-- Keep the phase2A source fixture as an explicit scheduling negative;
the generic #eval-to-async job limitation is not silently relabeled. -/
def schedulingGate (old now : Document) : IO Unit := do
  let kind := cell! "79b534a4d33794edbd64f0e2c19a99ff"
  let review ← controlId old "asymmetric review preview"
  let expected ← checked (CamExport.callAt old review [])
  check (old.cells.toList.all (fun (id,v) => now.definition? id == some v) &&
    now.cells.size == old.cells.size+1) "Projection fixture correction changed an existing cell"
  let some (.list oldEntries) := old.root.bind (·.field? Kinds.entries)
    | throw (IO.userError "Original notebook entries absent")
  let some (.list newEntries) := now.root.bind (·.field? Kinds.entries)
    | throw (IO.userError "Corrected notebook entries absent")
  check (oldEntries.toList.map Prod.fst == newEntries.toList.map Prod.fst)
    "Projection fixture changed existing entry positions"
  let changed := (oldEntries.toList.zip newEntries.toList).filter (fun (a,b) => a.2 != b.2)
  let [((_,oldEntry),(_,newEntry))] := changed
    | throw (IO.userError "Projection fixture should change exactly one root entry")
  let some previous := oldEntry.field? Kinds.expression | throw (IO.userError "Old drawing evaluation absent")
  let some projection := (now.definition? kind).bind (·.field? Kinds.projection)
    | throw (IO.userError "Ordinary declared drawing projection absent")
  check (oldEntry.kind? == some Kinds.evaluation && newEntry.kind? == some kind &&
    projection == previous) "Declared kind projection did not move the exact old drawing expression"
  check ((Outside.jobs ({doc := old} : Model)).isEmpty)
    "Original evaluated async layout unexpectedly has a normal declared projection job"
  let jobs := Outside.jobs ({doc := now} : Model)
  let [.layer actual request] := jobs | throw (IO.userError "Corrected ordinary record should schedule one actual layer")
  check (actual == kind && request.expression == expected && request.deferred)
    "Ordinary local kind did not discover same actual authored deferred request"
  IO.println "PASS original #eval async drawing has no declared projection job; exact ordinary kind/instance schedules one, old cells and list positions preserved"

structure ClipRect where
  left : Int
  top : Int
  right : Int
  bottom : Int

def ClipRect.intersect (a b : ClipRect) : ClipRect :=
  ⟨max a.left b.left,max a.top b.top,min a.right b.right,min a.bottom b.bottom⟩

partial def visibleLabels (origin : Deui.Point) (clip : ClipRect) : Scene → List String
  | .group p xs => xs.flatMap (visibleLabels (origin+p) clip)
  | .clip p xs width height =>
    let p := origin+p
    xs.flatMap (visibleLabels p (clip.intersect
      ⟨p.x.count,p.y.count,p.x.count+width.count,p.y.count+height.count⟩))
  | .shape (.text p font size _ text) =>
    let p := origin+p
    if clip.left ≤ p.x.count && p.x.count+(font.advance size text).count ≤ clip.right &&
       clip.top ≤ p.y.count-(font.ascent size).count &&
       p.y.count+(font.descent size).count ≤ clip.bottom then [text] else []
  | _ => []

def defaultReading (w : Boxed.Window) (width : Nat) : IO Unit := do
  let labels := visibleLabels ⟨0,0⟩ ⟨0,0,width,900⟩ w.scene
  for name in ["Finish review","Design","Finish settings","Functional assembly",
      "nominalField","knurlStrategy","ordered finish review","initial stock field",
      "finishReview","grouped ideal timeline request","Completed segments  7776 / 7776"] do
    check (labels.contains name) s!"Default first viewport {width} lost {name}"
  for title in ["Finish review","Functional assembly","Design","Finish settings"] do
    check ((labels.filter (· == title)).length == 1) s!"Duplicate default visible heading: {title}"

/-- Same exact ordinary narrow-viewport density edit and Undo on both
original and augmented default documents. Single replay observations,
not a paired build/runtime performance study. -/
unsafe def defaultDensity (ctx : Context) (w : Boxed.Window) :
    IO (Boxed.Window × ByteArray × ByteArray) := do
  defaultReading w 1440
  let original := exported w
  let w ← settle ctx (← tick ctx w [.resize 1000 900])
  defaultReading w 1000
  let some im := timelineRaster w | throw (IO.userError "Default actual raster missing")
  let densityId ← controlId w.m.doc "knurl density"
  let t ← IO.monoNanosNow
  let dense ← settle ctx (← editNumber ctx w ⟨.cell densityId,[.key Kinds.value]⟩ "8" (Value.u64 8))
    "ordinary default density 5→8" (some t)
  let some denseImg := timelineRaster dense | throw (IO.userError "Default density raster missing")
  check ((currentReview dense).any (fun (_,n,p,_) => n == 12960 && !p) &&
    denseImg.rgba != im.rgba) "Default native density edit did not reach shared authored strategy"
  let w ← settle ctx (← keys ctx dense "<c-z>") "ordinary default density Undo"
  defaultReading w 1000
  check (exported w == original && !w.m.dirty && (timelineRaster w).any (fun a => a.rgba == im.rgba))
    "Default density Undo did not restore exact GID/actual raster"
  return (w,im.rgba,denseImg.rgba)

unsafe def oldDefault (rt : Run.Runtime) (path : String) : IO (ByteArray × ByteArray) := do
  let ctx ← context rt
  let w ← openFile ctx (← initial ctx) path
  let (_,before,dense) ← defaultDensity ctx w
  return (before,dense)

/-- Section headers, as drawn with their normal disclosure hit targets.
No direct fold-list mutation or hidden demo mode. -/
def sectionControls (w : Boxed.Window) (page : Boxed.Page) : List (String × Path × Point) := Id.run do
  let mut hits := []
  for (base,piece) in page.placed do
    for (mark,origin,room) in piece.fitted.placed.rooms do
      if let .target .disclosure := mark then
        let p := origin + (⟨room.width.half,0⟩ : Point)
        if let some hit := Boxed.hitAt piece p then
          if let some title := (w.m.at? (hit.target.path ++ [.key Kinds.name])).bind Value.text? then
            hits := hits ++ [(title,hit.target.path,w.origin+base+p)]
  return hits

unsafe def openSection (ctx : Context) (w : Boxed.Window) (title : String) :
    IO Boxed.Window := do
  let mut w := w
  for _ in [:4] do
    let presented := (sectionControls w w.presented).find? fun (name,_,point) =>
      name == title && visible w point && point.y.count ≥ Int.ofNat w.bar.count
    if let some (_,path,point) := presented then
      if Display.containerClosed w.m.paneFolds path then
        w ← settle ctx (← tick ctx w (clickEvent point))
      check (!Display.containerClosed w.m.paneFolds path) "Ordinary section did not disclose"
      return w
    -- Discover the actual laid-out disclosure geometry, but navigate to it
    -- using the ordinary wheel. A target must still be presented to click.
    let all := sectionControls w w.page
    let some (_,_,point) := all.find? (fun (name,_,_) => name == title)
      | throw (IO.userError s!"Actual section disclosure absent: {title}; scroll={w.scroll.count}; laid-out titles/y={(all.map fun (name,_,p) => (name,p.y.count))}")
    let dy := (w.height.count.toFloat / 2 - coord point.y.count) / (w.d.px 40).count.toFloat
    w ← tick ctx w [.scroll 1000 800 0 dy]
  let titles := (sectionControls w w.page).map fun (name,_,p) => (name,p.y.count)
  throw (IO.userError s!"Actual section disclosure not reachable: {title}; scroll={w.scroll.count}; laid-out titles/y={titles}")

unsafe def group (ctx : Context) (w : Boxed.Window) (title : String) :
    IO Boxed.Window := do
  let hits := (texts ⟨0,0⟩ w.scene).filter fun h => visible w h.point
  let labels := (hits.filter fun h => h.text.startsWith "›").map (·.text)
  let some h := hits.find? (·.text == title)
    | throw (IO.userError s!"No actual review group {title}; scroll={w.scroll.count}; visible group labels={labels}")
  let p := h.point + (⟨Offset.ofDevice 4,Offset.ofDevice (-5)⟩ : Point)
  check (visible w p) "Actual review group is not within the visible window"
  settle ctx (← tick ctx w (clickEvent p))

def producerLocal (page : Boxed.Page) (source : Location) (rev : Nat) : Option Point := Id.run do
  for (base,piece) in page.placed do
    for (mark,origin,_) in piece.fitted.placed.rooms do
      if let .drawing links := mark then
        for link in links do
          if link.target == .producer source rev then
            let point := base+origin+link.origin+(⟨link.room.width.half,link.room.height.half⟩ : Point)
            if (Boxed.linkUnder page point).any (fun (target,_,_) => target == link.target) then
              return some point
  return none

/-- Exact visible producer rectangle on the actual requested review row.
The row control and its producer glyph share their drawn vertical origin. -/
def producerPoint (w : Boxed.Window) (source : Location) (key : ViewKey)
    (path : List Nat) : Option Point := Id.run do
  let page := w.presented
  let rev := w.m.reviewRevision
  let mut foundPoints : List Deui.Point := []
  for (base,piece) in page.placed do
    for (mark,origin,_) in piece.fitted.placed.rooms do
      if let .drawing links := mark then
        for link in links do
          if link.target == .producer source rev && (links.any fun row =>
            match row.target with
            | .viewControl actualKey (.focusGroup actualPath _ _ revision) _ _ =>
              actualKey == key && actualPath == path && revision == rev &&
                row.origin.y == link.origin.y
            | _ => false) then
            let point := base+origin+link.origin+(⟨link.room.width.half,link.room.height.half⟩ : Point)
            let screen := w.origin+point
            if visible w screen && (Boxed.linkUnder page point).any (fun (target,_,_) => target == link.target) then
              foundPoints := foundPoints ++ [screen]
  match foundPoints.eraseDups with
  | [only] => return some only
  | _ => return none

/-- Independently exercise unresolved/ambiguous choices of the same
actual stored source and actual producer graphic. On a temporary pure
view, lay out the real document with its actual incoming references
closed or opened. This is a policy negative, not a synthetic authored edit
or a substitute for the physical positive/Back acceptance. -/
def sourceGuardGate (w : Boxed.Window) (source : Location) : IO Unit := do
  let .cell owner := source.start | throw (IO.userError "Expected cell-owned actual source")
  let uses := (Graph.reachable w.m).filterMap fun u =>
    if !u.key && u.cell == owner then some u.path else none
  check (uses.eraseDups.length ≥ 2) "Actual source owner lacks distinct incoming graph paths for ambiguity test"
  for opened in [false,true] do
    let openPaths := if opened then
      (uses.flatMap fun p => ((List.range (p.length+1)).map (p.take ·)).filter
        (fun path => (w.m.at? path).any fun v => match v with | .cell _ => true | _ => false)).eraseDups
      else uses.eraseDups
    let folds := openPaths.map (fun path => (path,!opened)) ++
      w.m.paneFolds.filter (fun (path,_) => !openPaths.contains path &&
        (!opened || !(uses.any (fun use => path.isPrefixOf use))))
    let m := w.m.folding folds
    let page := w.pageFor m
    let found := (page.pieces.flatMap fun piece => piece.fitted.occs.filter
      (Boxed.producerMatches m source m.reviewRevision)).eraseDups
    check (if opened then found.length ≥ 2 else found.isEmpty)
      "Actual alternate projected source visibility did not create expected ambiguous/unresolved state"
    check ((Boxed.findProducerOcc m page source m.reviewRevision).isNone)
      "Ambiguous/unresolved actual source fabricated a target"
    let some point := producerLocal page source m.reviewRevision
      | throw (IO.userError "Actual linked graphic absent in alternate pure view")
    let some refused := Boxed.producerPress m page point
      | throw (IO.userError "Ambiguous/unresolved graphic bypassed source handler")
    check (refused.selection == m.selection && sameTrail refused.trail m.trail &&
      sameDoc refused.doc m.doc) "Ambiguous/unresolved source changed selection, history or graph"
  IO.println "PASS actual projected alias ambiguity/unresolved producer policy refuses without a Visit"

unsafe def producerGate (ctx : Context) (w : Boxed.Window) (source : Location)
    (key : ViewKey) (total prefix_ : Nat) : IO Boxed.Window := do
  let some point := producerPoint w source key [2,1]
    | throw (IO.userError "Real observed batch source glyph unavailable on unique actual Diagonal B row")
  let some occurrence := Boxed.findProducerOcc w.m w.presented source w.m.reviewRevision
    | throw (IO.userError "Actual source glyph has no unique projected occurrence")
  check (w.m.doc.location? occurrence.path == some source) "Producer glyph resolved wrong stored location"
  sourceGuardGate w source
  let original := exported w
  let camera := w.m.viewCamera key
  let scope := w.m.viewGroupPath key
  let oldTrail := w.m.trail
  let prior := w.m.here
  let localPoint := point - w.origin
  let ordinary ← tick ctx w (clickEvent point)
  check (ordinary.m.selection.map (·.path) != some occurrence.path &&
    sameTrail ordinary.m.trail oldTrail && ordinary.m.viewCamera key == camera &&
    ordinary.m.viewCursor key total == prefix_) "Plain producer glyph navigated or changed the view"
  -- The ordinary revision guard consumes an obsolete event with no
  -- selection/trail change, even if a source graphic was previously drawn.
  let stale := w.m.reloadedLibraries [] []
  let some rejected := Boxed.producerPress stale w.presented localPoint
    | throw (IO.userError "Stale producer bypassed its guarded handler")
  check (rejected.selection == stale.selection && sameTrail rejected.trail stale.trail &&
    sameDoc rejected.doc stale.doc) "Stale producer altered trail/selection/document"
  -- Exact matching refuses an unobserved ancestor rather than using a
  -- cell-name or generated-row fallback.
  check ((Boxed.findProducerOcc w.m w.presented ⟨source.start,[]⟩ w.m.reviewRevision).isNone)
    "Unobserved source ancestor fabricated a target"
  let followed ← settle ctx (← tick ctx w (clickEvent point App.Mods.control))
  check (followed.m.selection.map (·.path) == some occurrence.path &&
    sameTrail followed.m.trail (prior::oldTrail) && followed.m.focus == w.m.focus &&
    followed.m.viewCamera key == camera && followed.m.viewGroupPath key == scope &&
    followed.m.viewCursor key total == prefix_ && exported followed == original &&
    followed.m.undo.length == w.m.undo.length && followed.m.redo.length == w.m.redo.length)
    "Producer source visit was not exact/read-only or lost prior ViewKey state"
  -- A second press resolving the same source occurrence cannot append
  -- another self-visit. Use the same guarded handler and actual original
  -- page/hit if the user's first visit moved the glyph off-screen.
  let some again := Boxed.producerPress followed.m w.presented localPoint
    | throw (IO.userError "Repeat source event lost actual guarded target")
  check (again.selection.map (·.path) == followed.m.selection.map (·.path) &&
    sameTrail again.trail followed.m.trail) "Second source press added a duplicate self-visit"
  let returned ← back ctx followed
  check (visitKey returned.m.here == visitKey prior && sameTrail returned.m.trail oldTrail &&
    returned.m.viewCamera key == camera && returned.m.viewGroupPath key == scope &&
    returned.m.viewCursor key total == prefix_ && exported returned == original &&
    returned.m.undo.length == w.m.undo.length && returned.m.redo.length == w.m.redo.length)
    "Ordinary Back did not restore prior focus/selection and exact geometric view"
  IO.println "PASS actual observed material source Ctrl-click/Back, exact authored Location, stale/unobserved and repeat no-op, absolute prefix/camera/history"
  return returned

/-- Read the current actual editor evaluation of the chosen stored call,
not a separately evaluated stand-in. Both report fields must be present. -/
def currentEvidence (w : Boxed.Window) (loc : Location) (panel : CellId) :
    IO (String × String) := do
  check (!w.m.stale) "Actual evidence evaluation is stale"
  let some expr := w.m.doc.valueAt loc
    | throw (IO.userError "Current stored evidence call is missing")
  check (expr.field? Kinds.function == some (.cell panel))
    "Current stored evidence call is not the actual chosen panel"
  let some (_,outcome) := w.m.results.find? (fun (e,_) => e == expr)
    | throw (IO.userError s!"No current evaluation for actual evidence call; revision={w.m.reviewRevision}; focus={w.m.focus.isSome}; scroll={w.scroll.count}")
  let node ← match outcome with
    | .layout node _ => pure node
    | .failed message _ => throw (IO.userError s!"Actual evidence evaluation failed: {message}")
    | .value shown typeText => throw (IO.userError s!"Actual evidence evaluation did not return layout: {shown}, {typeText}")
  check (node.field? Kinds.function == some (.cell Builtin.Layout.column))
    "Actual evidence evaluation is not the ordinary report column"
  let some (.list items) := node.field? Builtin.Layout.columnChildren
    | throw (IO.userError "Actual evidence evaluation lost report values")
  let [(_,a),(_,b)] := items.toList
    | throw (IO.userError "Actual evidence evaluation has unexpected report fields")
  let some summary := (a.field? Builtin.Layout.faintContent).bind Value.text?
    | throw (IO.userError "Actual evidence evaluation lost its summary")
  let some detail := (b.field? Builtin.Layout.faintContent).bind Value.text?
    | throw (IO.userError "Actual evidence evaluation lost its row evidence")
  return (summary,detail)

/-- Exact actual laid text placement guides ordinary wheel navigation only.
The final assertions still require the real visible Scene text. -/
unsafe def showEvidence (ctx : Context) (initial : Boxed.Window) (loc : Location)
    (panel : CellId) (needles : List String) : IO Boxed.Window := do
  check (!(← ctx.async.busy)) "Actual evidence evaluation still pending"
  let (summary,detail) ← currentEvidence initial loc panel
  check (needles.all fun needle => summary.contains needle || detail.contains needle)
    s!"Actual current evidence did not contain expected report text; summary={summary}; detail={detail}"
  let mut w := initial
  for needle in needles do
    for _ in [:4] do
      let visibleHit := (texts ⟨0,0⟩ w.scene).any fun h =>
        h.text.contains needle && visible w h.point && h.point.y.count ≥ Int.ofNat w.bar.count
      if visibleHit then break
      let laid := w.page.placed.flatMap fun (base,piece) =>
        texts (w.origin+base) piece.fitted.placed.scene
      let some hit := laid.find? (fun h => h.text.contains needle)
        | throw (IO.userError s!"Expected current report text is not laid out: {needle}; focus={w.m.focus.isSome}; scroll={w.scroll.count}; summary={summary}; detail={detail}")
      let dy := (w.height.count.toFloat / 2 - coord hit.point.y.count) / (w.d.px 40).count.toFloat
      w ← tick ctx w [.scroll 1000 800 0 dy]
    check ((texts ⟨0,0⟩ w.scene).any fun h =>
      h.text.contains needle && visible w h.point && h.point.y.count ≥ Int.ofNat w.bar.count)
      s!"Current actual report text not visible after ordinary wheel: {needle}; focus={w.m.focus.isSome}; scroll={w.scroll.count}"
  let after ← currentEvidence w loc panel
  check (after == (summary,detail)) "Ordinary evidence scrolling changed current report"
  return w

unsafe def fidget (rt : Run.Runtime) (path : String) (oldPixels : ByteArray × ByteArray) : IO Unit := do
  let ctx ← context rt
  let original ← CamExport.readDoc path
  let w ← openFile ctx (← initial ctx) path
  check (sameDoc w.m.doc original) "Actual augmented fidget GID did not open exactly"
  let (w,before,dense) ← defaultDensity ctx w
  check (before == oldPixels.1 && dense == oldPixels.2)
    "Augmented old/default and edited actual native raster bytes differ"
  let w ← settle ctx (← tick ctx w [.resize 1440 1900])
  let pid ← controlId original "top material plan"
  let preview ← controlId original "top material review preview"
  let defaultPreview ← controlId original "ideal knurled surface preview"
  let bothId ← controlId original "first finish both diagonals"
  let restId ← controlId original "witnessed top repeat stage"
  let evidenceOff ← controlId original "top material evidence off"
  let evidencePanel ← controlId original "top material evidence panel"
  let groupId ← controlId original "material evidence group"
  let rowId ← controlId original "material evidence row"
  -- The main drawing itself is not a function picker. Use the ordinary
  -- graph browser -> actual stored preview definition -> callee chooser.
  -- Leave all other original projection geometry/cells unchanged.
  let w ← browseDefinition ctx w "ideal knurled surface preview" defaultPreview
  let loc : Location := ⟨.cell defaultPreview,[.key Kinds.body,
    .key (cell! "1bbb65fdb0cd0cf0ca52394fb183c326"),.key Kinds.function]⟩
  let t ← IO.monoNanosNow
  let chosen ← chooseAt ctx w loc "top material review preview" "function" preview
  let w ← settle ctx (← keys ctx chosen "<c-[>") "choose optional material preview" (some t)
  let p ← plan rt w pid
  let r ← layer rt w defaultPreview
  let total := p.prepared.world.sweeps.length
  let _ ← checkPrefix w r p total
  let some trace := p.trace[2]? | throw (IO.userError "Missing witness stage")
  let some batch := trace.batch | throw (IO.userError "Missing actual captured batch")
  let some source := batch.source | throw (IO.userError "Missing actual captured source")
  check (source == ⟨.cell restId,[.key Kinds.body,.key (cell! "f57721a3bd5f7356ccaaed3fe93766b0")]⟩ &&
    trace.span.first == 4604 && batch.value.probes == 27216 &&
    p.prepared.producers.lookup [2,1] == some source)
    "Actual optional preview did not retain prior rough+A and explicit stored batch source"
  let some b := batch.value.groups[1]? | throw (IO.userError "Actual candidate B absent")
  check ((b.rows.filter (fun e => e.witnessed > 0)).length == 9) "Actual witness B row count changed"
  let some positive := b.rows.find? (fun e => e.witnessed > 0 && e.ordinal > 0)
    | throw (IO.userError "No positive B row with nonzero original index")
  -- Reveal the authored source using actual disclosure controls, not
  -- invented selection/fold state, before following the linked glyph.
  let w ← openSection ctx w "Model details"
  let w ← openSection ctx w "Optional top material-aware review"
  -- Return from the long optional-details section by the ordinary wheel.
  -- A fixed wheel distance need not reach the timeline at the page top.
  let dy := coord w.scroll.count / (w.d.px 40).count.toFloat + 1
  let w ← tick ctx w [.scroll 1000 800 0 dy]
  check (w.scroll.count == 0) "Normal wheel did not return to the page top"
  let w ← group ctx w "› Sample-witness repeat"
  let w ← group ctx w "› Diagonal B"
  let w ← settle ctx (← keys ctx w "<home>")
  let key ← checkPrefix w r p 4604
  check (w.m.viewGroupPath key == [2,1]) "Actual nested witness focus did not retain absolute prior prefix"
  let some h := (texts ⟨0,0⟩ w.scene).find? (fun x => x.text.startsWith "Completed segments")
    | throw (IO.userError "Actual timeline scrub label absent")
  let px := coord h.point.x.count + 175
  let py := coord h.point.y.count - 190
  let orbited ← settle ctx (← tick ctx w [.press px py 0 true,.move (px+24) (py+12),.press (px+24) (py+12) 0 false])
  check (!(orbited.m.viewCamera key).defaultView && orbited.m.viewCursor key total == 4604 &&
    orbited.m.viewGroupPath key == [2,1])
    "Actual material-review orbital view did not retain leaf scope and absolute prefix"
  -- A focused leaf has no self row. Use its actual parent button to expose
  -- the observed B row glyph without changing the preceding stock or camera.
  let parent ← group ctx orbited "↑ Sample-witness repeat"
  check (parent.m.viewGroupPath key == [2] && parent.m.viewCursor key total == 4604 &&
    parent.m.viewCamera key == orbited.m.viewCamera key &&
    exported parent == exported orbited &&
    SavedOpen.sameHistory parent.m.undo orbited.m.undo &&
    SavedOpen.sameHistory parent.m.redo orbited.m.redo &&
    (texts ⟨0,0⟩ parent.scene).any (fun h => h.text == "› Diagonal B" && visible parent h.point))
    "Actual parent action lost preceding stock, camera, document/history or visible B row"
  let w ← producerGate ctx parent source key total 4604
  let notebookVisit := w.m.here
  check notebookVisit.focus.isNone "Expected whole notebook after producer Back"
  -- Select the existing ordinary evidence evaluation by following the
  -- lightweight off-function's unique root evaluation use, then choose the panel.
  let w ← browseDefinition ctx w "top material evidence off" evidenceOff
  let uses ← keys ctx w "<c-s-g>"
  let some (.browse b) := uses.m.prompt | throw (IO.userError "Find Uses panel missing")
  let rows := (uses.m.browseRows b).zipIdx.filter fun (row,_) =>
    match row.target with
    | .showUse occurrence =>
      occurrence.path.getLast? == some (.key Kinds.function) &&
      (uses.m.doc.location? occurrence.path).any (·.start == .root)
    | _ => false
  let [(_,row)] := rows | throw (IO.userError "Expected one actual root report callee use")
  let some (at_,room) := uses.laid.roomOf (.prompt (Model.browserRow+row))
    | throw (IO.userError "Actual report use row is not drawn")
  let use ← tick ctx uses (clickEvent (at_ + ⟨room.width.half,0⟩))
  let some selected := use.m.selection | throw (IO.userError "Actual report use not selected")
  check (use.m.at? selected.path == some (.cell evidenceOff) &&
    selected.path.getLast? == some (.key Kinds.function) &&
    (use.m.doc.location? selected.path).any (·.start == .root))
    "Find Uses did not navigate to the actual root evidence evaluation callee"
  let some evidenceLoc := use.m.doc.location? selected.path.dropLast
    | throw (IO.userError "Actual chosen evidence expression has no storage location")
  let w ← settle ctx (← choose ctx use "top material evidence panel" "function" evidencePanel)
  let (summary,detail) ← currentEvidence w evidenceLoc evidencePanel
  check (summary.contains "No witness" && detail.contains "No material observed at these samples")
    s!"Actual chosen report returned unexpected current content; summary={summary}; detail={detail}"
  let w ← do
    let mut current := w
    if current.m.focus.isSome then
      for _ in [:4] do
        if visitKey current.m.here == visitKey notebookVisit then break
        current ← back ctx current
      check (visitKey current.m.here == visitKey notebookVisit) "Ordinary Back did not restore pre-report whole notebook visit"
    pure current
  let w ← showEvidence ctx w evidenceLoc evidencePanel ["No material observed at these samples","No witness"]
  check (inScene w "No material observed at these samples" && inScene w "No witness")
    "Actual selected evidence panel did not render no-witness uncertainty"
  let w ← browseDefinition ctx w "material evidence group" groupId
  let w ← back ctx (← editNumber ctx w ⟨.cell groupId,[.key Kinds.value]⟩ "1" (Value.u64 1))
  let w ← browseDefinition ctx w "material evidence row" rowId
  let w ← back ctx (← editNumber ctx w ⟨.cell rowId,[.key Kinds.value]⟩
    (toString positive.ordinal) (Value.u64 positive.ordinal.toUInt64))
  let w ← showEvidence ctx w evidenceLoc evidencePanel ["probes witnessed material","First witness:"]
  check (inScene w "probes witnessed material" && inScene w "First witness:")
    "Actual selected B-row evidence was not rendered"
  let withReport := exported w
  let times ← controlId original "material probe times"
  let some (.list items) := (w.m.doc.definition? times).bind (·.field? Kinds.value)
    | throw (IO.userError "Actual fidget probe list absent")
  let some (pos,_) := items.toList.head? | throw (IO.userError "Actual fidget probe list empty")
  let w ← browseDefinition ctx w "material probe times" times
  let invalid ← back ctx (← editNumber ctx w ⟨.cell times,[.key Kinds.value,.element pos]⟩ "2" (Value.f64 2))
  let invalid ← showEvidence ctx invalid evidenceLoc evidencePanel ["Material witness times must be 1..8 finite samples in [0,1]"]
  check ((timelineRaster invalid).isNone && inScene invalid "Material witness times must be 1..8 finite samples in [0,1]")
    "Actual selected fidget preview did not expose invalid sample policy"
  let w ← settle ctx (← keys ctx invalid "<c-z>")
  let w ← showEvidence ctx w evidenceLoc evidencePanel ["First witness:"]
  check (exported w == withReport && inScene w "First witness:" &&
    (currentReview w).any (fun (_,n,p,_) => n == total && !p))
    "Actual fidget sample repair failed to restore plan and selected evidence"
  let w ← browseDefinition ctx w "first finish both diagonals" bothId
  let t ← IO.monoNanosNow
  let changed ← boolean ctx w bothId true
  let w ← settle ctx (← keys ctx changed "<c-[>") "both first, witnessed repeat" (some t)
  let w ← showEvidence ctx w evidenceLoc evidencePanel ["No material observed at these samples"]
  let both ← plan rt w pid
  let some bothStage := both.trace[2]? | throw (IO.userError "Both-first stage absent")
  let some b := bothStage.batch | throw (IO.userError "Both-first batch absent")
  check (both.prepared.world.sweeps.length == 5252 &&
    (both.prepared.world.prefix 3956).pack.data == (p.prepared.world.prefix 3956).pack.data &&
    b.value.groups.all (fun g => g.rows.all (fun e => e.witnessed == 0)) &&
    inScene w "No material observed at these samples")
    "Actual both-first control lost earlier rough prefix or retained observed repeat material"
  let afterBoth := exported w
  let w ← settle ctx (← keys ctx w "<c-z>")
  let w ← showEvidence ctx w evidenceLoc evidencePanel ["First witness:"]
  check (exported w == withReport && inScene w "First witness:") "Actual fidget Undo lost witness evidence"
  let w ← settle ctx (← keys ctx w "<c-y>")
  let w ← showEvidence ctx w evidenceLoc evidencePanel ["No material observed at these samples"]
  check (exported w == afterBoth && inScene w "No material observed at these samples") "Actual fidget Redo lost no-witness evidence"
  let w ← saveOpen ctx w path
  let w ← settle ctx (← tick ctx w [.resize 1440 1900])
  check (exported w == afterBoth && (currentReview w).any (fun (_,n,p,_) => n == 5252 && !p))
    "Actual selected material strategy failed to restore after Save/Open"
  IO.println "PASS native default old/new first viewport, density edit/Undo/raster parity, actual ordinary definition/callee chooser, optional fidget review and B witness report, invalid probe/repair, both-first control and Undo/Redo/Save/Open"

end Progred.MaterialReviewEditorCheck

unsafe def main (args : List String) : IO Unit := do
  let [oldNoncube,noncube,oldCube,cube] := args
    | throw (IO.userError "Expected four runner-local graph files (test only)")
  let rt ← Progred.Run.Runtime.load
  Progred.MaterialReviewEditorCheck.schedulingGate
    (← Progred.CamExport.readDoc oldNoncube) (← Progred.CamExport.readDoc noncube)
  Progred.MaterialReviewEditorCheck.bundledNoncube rt noncube
  Progred.MaterialReviewEditorCheck.noncube rt noncube
  let oldPixels ← Progred.MaterialReviewEditorCheck.oldDefault rt oldCube
  Progred.MaterialReviewEditorCheck.fidget rt cube oldPixels
