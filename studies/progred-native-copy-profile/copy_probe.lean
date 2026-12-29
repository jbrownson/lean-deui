import Progred.Outside
import Progred.CamExport
import Deui.WebWire

/-! This exercises the real editable document, exact ideal prefix renderer, async window, and physical pointer input. No generated
fixture substitutes the authored fidget toolpaths. -/
namespace Progred.IdealRevisionProductPerf
open Progred Lean Deui

def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

structure Hit where
  text : String
  x : Float
  y : Float
  size : Float

def coord (n : Int) : Float :=
  if n < 0 then -n.natAbs.toFloat else n.natAbs.toFloat

partial def texts (origin : Deui.Point) : Scene → List Hit
  | .group p xs | .clip p xs _ _ => xs.flatMap (texts (origin+p))
  | .shape (.text p _ size _ text) =>
    let p := origin+p
    [⟨text,coord p.x.count,coord p.y.count,size.count.toFloat⟩]
  | _ => []

partial def rasters : Scene → List Raster
  | .group _ xs | .clip _ xs _ _ => xs.flatMap rasters
  | .shape (.raster _ _ _ image) => [image]
  | _ => []

def inScene (w : Boxed.Window) (needle : String) : Bool :=
  (texts ⟨0,0⟩ w.scene).any (fun h => h.text.contains needle)

def progressInfo (w : Boxed.Window) : Option (Nat × Nat × Nat) :=
  w.m.layouts.val.findSome? fun
    | .layer _ _ (.progress g n total _) => some (g,n,total)
    | _ => none

structure Context where
  async : Outside.AsyncEval
  effects : Outside.Effects
  cache : IO.Ref Outside.Projections

unsafe def tick (ctx : Context) (w : Boxed.Window) (events : List App.Event := []) :
    IO Boxed.Window := do
  let w ← Outside.batch ctx.effects w (App.batches events)
  let w := (← Outside.given ctx.effects w).1
  let frameParts := w.frame.length
  if !events.isEmpty then IO.println s!"frame events={events.length} edits={frameParts}"
  return w.sent

unsafe def settle (ctx : Context) (initial : Boxed.Window) (obsolete : Option Nat := none) :
    IO Boxed.Window := do
  let mut w := initial
  for _ in [:12000] do
    if let some (gen,_,_) := progressInfo w then
      if let some old := obsolete then check (gen > old) "stale partial in native frame"
    if !(← ctx.async.busy) then
      check ((progressInfo w).isNone) "settled with partial layer"
      return w
    IO.sleep 10
    w ← tick ctx w
  throw (IO.userError "Native evaluation timeout")

unsafe def editControl (ctx : Context) (w : Boxed.Window) (name old next : String) : IO Boxed.Window := do
  let hits := texts ⟨0,0⟩ w.scene
  let some label := hits.find? (fun h => h.text == name)
    | throw (IO.userError s!"{name} control is not drawn")
  let some number := hits.find? (fun h => (h.text == old || h.text == "\"" ++ old ++ "\"") && h.x ≥ label.x &&
      (h.y-label.y).abs < 2)
    | throw (IO.userError s!"{name} value {old} is not drawn")
  let x := number.x+3
  let y := number.y-number.size/2
  let w ← tick ctx w [.press x y 0 true,.press x y 0 false]
  tick ctx w [.key 97 true 2,.key 97 false 2,.text next,.key 13 true 0,.key 13 false 0]

unsafe def editSize (ctx : Context) (w : Boxed.Window) (old next : String) : IO Boxed.Window :=
  editControl ctx w "size · mm" old next

unsafe def undo (ctx : Context) (w : Boxed.Window) : IO Boxed.Window :=
  tick ctx w [.key 122 true 2,.key 122 false 2]

def exported (w : Boxed.Window) : String := GidText.write w.m.doc w.m.library



def control (w : Boxed.Window) : Option (ViewKey × Nat × Float × Float) := do
  let (key,total) ← w.m.layouts.val.findSome? fun
    | .layer _ _ (.ready gs) => gs.findSome? fun g =>
      match g.linkOf with
      | some (.viewControl key .seek total _) => some (key,total)
      | _ => none
    | _ => none
  let h ← (texts ⟨0,0⟩ w.scene).find? fun h => h.text.startsWith "Completed segments"
  return (key,total,h.x,h.y+16)

def hasExactCursor (w : Boxed.Window) (completed total : Nat) : Bool :=
  inScene w s!"Completed segments  {completed} / {total}"

def timelineRaster (w : Boxed.Window) : Option RasterSource := do
  let graphics ← w.m.layouts.val.findSome? fun
    | .layer _ _ (.ready gs) =>
      if gs.any (fun g => g.linkOf.any (· matches .viewControl ..)) then some gs else none
    | _ => none
  graphics.findSome? fun
    | .raster _ _ _ _ im _ => some im
    | _ => none

def report (name : String) (xs : Array Nat) : IO Unit := do
  let ys := xs.qsort (· ≤ ·)
  IO.println s!"BENCH {name} n={ys.size} p50_us={ys[ys.size/2]!/1000} p95_us={ys[ys.size*95/100]!/1000} max_us={ys.back!/1000}"


def checked {α : Type} : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError e)

unsafe def requestFor (rt : Run.Runtime) (doc : Document) : IO Prelude.IdealTimelineRequest := do
  match ← CamExport.eval rt doc "ideal knurled surface preview" [] Prelude.LayerOutput
      (mkConst ``Prelude.LayerOutput) with
  | .idealTimeline r => return r
  | _ => throw (IO.userError "Expected authored general ideal timeline")

def exactPixels (r : Prelude.IdealTimelineRequest) (world : CAD.IdealSweep.SweepRows)
    (k : Nat) : ByteArray :=
  StockRender.rgba (CAD.render ((world.prefix k).build.field r.field.run) r.size r.material r.resolution)


open CAD CAD.IdealSweep

@[noinline] def reference (r : Prelude.IdealTimelineRequest) (world : SweepRows)
    (k : Nat) (angles : OrbitAngles) : ByteArray := Id.run do
  let field := (world.prefix k).build.field r.field.run
  let c := OrbitCamera.of angles
  let n := r.resolution
  let side := r.size*1.52
  let pixel := side/n.toFloat
  let light := (CAD.Point.mk 0.25 0.55 0.85).normalized
  let color := CAD.materialColor r.material
  let half := (light.add c.direction).normalized
  let mut out : Array (Option Nat) := #[]
  for j in [:n] do
    for i in [:n] do
      let u := -side/2+(i.toFloat+0.5)*pixel
      let v := side/2-(j.toFloat+0.5)*pixel
      let o := (c.right.scale u).add (c.up.scale v)
      let hit := CAD.trace field o c.direction (r.size*0.95) 32
      out := out.push (hit.map fun p =>
        let normal := CAD.normal field p (r.size/2000)
        let diffuse := max 0 (normal.dot light)
        let spec := max 0 (normal.dot half)
        let glossy := spec*spec*spec*spec*spec*spec*spec*spec
        let intensity := 0.22+0.70*diffuse
        CAD.packColor ((color.scale intensity).add ((CAD.Point.mk 0.24 0.24 0.24).scale glossy)))
  return StockRender.rgba out


def samePoint (a b : CAD.Point) : Bool :=
  a.x.toBits == b.x.toBits && a.y.toBits == b.y.toBits && a.z.toBits == b.z.toBits

def sameSweep (a b : Option BallSweep) : Bool :=
  match a,b with
  | some x,some y =>
    samePoint x.centres.start y.centres.start &&
      samePoint x.centres.stop y.centres.stop && x.radius.toBits == y.radius.toBits
  | _,_ => false

def bendRows : List (List BallSweep) → Option (List (List BallSweep))
  | [] => none
  | (a::b::tail)::rs =>
    if samePoint a.centres.stop b.centres.start then
      let p := a.centres.stop
      let q := {p with z := p.z-0.4}
      let aa := {a with centres := {a.centres with stop := q}}
      let bb := {b with centres := {b.centres with start := q}}
      let changed := aa::bb::tail
      some (changed::rs)
    else (bendRows rs).map (fun next => (a::b::tail)::next)
  | r::rs => (bendRows rs).map (fun next => r::next)


def productTimed (r : Prelude.IdealTimelineRequest) (world : SweepRows)
    (k : Nat) (angles : OrbitAngles) (prior : IdealTimeline.Memo) :
    IO (IdealTimeline.Rendered × Nat × Nat) := do
  let t ← IO.monoNanosNow
  let first ← IO.mkRef (0 : Nat)
  let reportPartial : Nat → Nat → ByteArray → IO Unit := fun _ _ _ => do
    if (← first.get) == 0 then first.set (((← IO.monoNanosNow)-t)/1000)
  let some result ← IdealTimeline.render prior r world (some k) (partialFrame := reportPartial) (angles := angles) |
    throw (IO.userError "Unexpected baseline product cancellation")
  let answer ← checked result
  check (answer.complete && answer.completed == k) "Product baseline not exact final selected time"
  let sealed ← IO.mkRef answer
  let stop ← IO.monoNanosNow
  let retained ← sealed.get
  let firstUs ← first.get
  return (retained,(stop-t)/1000,firstUs)



def pixelDiff (a b : ByteArray) : Nat :=
  if a.size != b.size || a.size % 4 != 0 then 0
  else (List.range (a.size/4)).foldl (fun n i =>
    n+(if (List.range 4).any (fun j => a[4*i+j]! != b[4*i+j]!) then 1 else 0)) 0

def rowCase (label : String) (r : Prelude.IdealTimelineRequest) (world : SweepRows)
    (k : Nat) (angles : OrbitAngles) (before : IdealTimeline.Rendered) : IO IdealTimeline.Rendered := do
  let (ans,us,first) ← productTimed r world k angles before.memo
  let expected ← IO.mkRef (reference r world k angles)
  check (ans.bytes == (← expected.get)) "Product full reference differs"
  let n := r.resolution*r.resolution
  check (ans.memo.lastHits+ans.memo.lastMisses == n) "Incorrect selected-ray accounting"
  let changed := pixelDiff before.bytes ans.bytes
  IO.println s!"METRIC {label} res={r.resolution} us={us} hits={ans.memo.lastHits} misses={ans.memo.lastMisses} changed={changed} setup_us={ans.memo.setupNs/1000} raster_us={ans.memo.rasterNs/1000} first_partial_us={first}"
  return ans

unsafe def authoredDocs : IO (Document × Document) := do
  let src ← IO.FS.readFile "tests/fixtures/asymmetric-ideal.gid"
  let res := "ideal_timeline_resolution: {isa: u64, bytes: 0x1000000000000000}"
  check ((src.splitOn res).length == 2) "Expected authored fixture resolution"
  let src := src.replace res "ideal_timeline_resolution: {isa: u64, bytes: 0x6000000000000000}"
  let anchor := "point_3d_x: {isa: f64, bytes: 0x000000000000f0bf}, point_3d_y: {isa: f64, bytes: 0x000000000000f0bf}, point_3d_z: {isa: f64, bytes: 0x000000000000f83f}"
  let next := "point_3d_x: {isa: f64, bytes: 0x000000000000f0bf}, point_3d_y: {isa: f64, bytes: 0x000000000000f0bf}, point_3d_z: {isa: f64, bytes: 0x9a9999999999f13f}"
  check ((src.splitOn anchor).length == 2) "Authored local point anchor changed"
  return (← checked (← GidText.parse src),← checked (← GidText.parse (src.replace anchor next)))

unsafe def editorGate (rt : Run.Runtime) (old revised : Document) : IO Unit := do
  let async ← Outside.AsyncEval.new
  let cache ← IO.mkRef ({} : Outside.Projections)
  let effects := Outside.editsAsync rt (← IO.mkRef []) cache async (← Outside.Files.inMemory) .none
    (← Outside.Clipboard.inMemory)
  let ctx : Context := ⟨async,effects,cache⟩
  let initial : Boxed.Window := {
    m := ({doc := old,file := some "asymmetric-ideal.gid"} : Model).taken
    d := ⟨1,1⟩,width := .ofDevice 1440,height := .ofDevice 1900}
  let r ← requestFor rt old
  let world ← checked (IdealTimeline.prepare r)
  let total := world.sweeps.length
  let w ← settle ctx (← tick ctx initial)
  let original := exported w
  check (hasExactCursor w total total && (timelineRaster w).any (fun im => im.rgba == exactPixels r world total))
    "Actual asymmetric editor initial exact frame missing"
  let (cell,_) ← checked (CamExport.uniqueNamedCell old "ideal knurled surface preview")
  let (same,newValue) ← checked (CamExport.uniqueNamedCell revised "ideal knurled surface preview")
  check (cell == same) "Actual edited program cell identity changed"
  -- Ordinary undoable named graph-cell write in the editor, not a swap
  -- of external file or disconnected renderer request.
  let updated := w.m.enact [.write ⟨.cell cell,[]⟩ (some newValue)]
  let start ← IO.monoNanosNow
  let w ← settle ctx (← tick ctx (w.edited updated.emitted))
  let elapsed := ((← IO.monoNanosNow)-start)/1000
  let changed ← requestFor rt w.m.doc
  let cw ← checked (IdealTimeline.prepare changed)
  let rendered := (← cache.get).idealTimeline
  check (w.m.dirty && !w.m.undo.isEmpty && exported w != original &&
    cw.sweeps.length == total && (timelineRaster w).any (fun im => im.rgba == exactPixels changed cw total))
    "Native editor graph change or exact selected frame failed"
  IO.println s!"EDITOR asymmetric-edit res={r.resolution} us={elapsed} hits={rendered.lastHits} misses={rendered.lastMisses}"
  let start ← IO.monoNanosNow
  let w ← settle ctx (← undo ctx w)
  let elapsed := ((← IO.monoNanosNow)-start)/1000
  let restored := (← cache.get).idealTimeline
  check (exported w == original && !w.m.dirty && w.m.undo.isEmpty &&
    (timelineRaster w).any (fun im => im.rgba == exactPixels r world total))
    "Physical Undo did not restore exact graph and raster"
  IO.println s!"EDITOR asymmetric-undo res={r.resolution} us={elapsed} hits={restored.lastHits} misses={restored.lastMisses}"
  -- Queue an edit immediately followed by Undo/resize before publication.
  let w ← tick ctx (w.edited (w.m.enact [.write ⟨.cell cell,[]⟩ (some newValue)]).emitted)
  let w ← tick ctx w [.key 122 true 2,.key 122 false 2,.resize 1000 900]
  let w ← settle ctx w
  check (exported w == original && !w.m.dirty &&
    (timelineRaster w).any (fun im => im.rgba == exactPixels r world total))
    "Rapid edit/Undo/resize published obsolete graph raster"
  IO.println "EDITOR supersession-resize PASS"

unsafe def perf : IO Unit := do
  let rt ← Run.Runtime.load
  let cube ← requestFor rt (← CamExport.readDoc "examples/fidget-cube-ideal-timeline.gid")
  let world ← checked (IdealTimeline.prepare cube)
  let some changedRows := bendRows world.rows | throw (IO.userError "Actual cube has no local segment pair")
  let edited ← checked (prepareWorldRows changedRows)
  let total := world.sweeps.length
  let a : OrbitAngles := ⟨192,48⟩
  for res in [160,256] do
    let r := {cube with resolution := res}
    let (before,cold,first) ← productTimed r world total a {}
    check (before.bytes == reference r world total a) "Original full product parity failed"
    IO.println s!"METRIC cold res={res} us={cold} hits={before.memo.lastHits} misses={before.memo.lastMisses} changed=0 setup_us={before.memo.setupNs/1000} raster_us={before.memo.rasterNs/1000} first_partial_us={first}"
    let newer ← rowCase "cube-local-ab" r edited total a before
    let _ ← rowCase "cube-local-ba" r edited total a before
    let _ ← rowCase "cube-local-undo" r world total a newer
    let afterSeek ← rowCase "post-edit-seek" r edited (total-1) a newer
    let _ ← rowCase "post-edit-return" r edited total a afterSeek
    -- Multiple arbitrary/reverse time seeks from the changed product.
    -- Both previous and candidate perform exactly the same eight requests;
    -- no repeated-final benchmark or cache reset between them.
    let queries := [("near",total-1),("back-row",total-72),("back-two-rows",total-144),("forward",total-10),("middle",total/2),("middle-next",total/2+1),("start",0),("return",total)]
    for series in ["scrub","scrub-repeat-a","scrub-repeat-b"] do
      let mut scrubbing := newer
      for (label,k) in queries do
        scrubbing ← rowCase (series++"-"++label) r edited k a scrubbing
    let _ ← rowCase "same-key-material" {r with material := "Brass C360"} world total a before
    let half := total/2
    let atHalf ← rowCase "same-key-seek" r world half a before
    let _ ← rowCase "same-key-seek-back" r world total a atHalf
    let some row := world.rows.head? | throw (IO.userError "No actual cube row")
    let appended ← checked (prepareWorldRows (world.rows++[row]))
    let future ← rowCase "cube-future-insert" r appended half a atHalf
    let _ ← rowCase "cube-future-delete" r world half a future
    let reordered ← checked (prepareWorldRows world.rows.reverse)
    let _ ← rowCase "cube-global-reorder" r reordered total a before
    let _ ← rowCase "camera-change" r world total .home before
    let _ ← rowCase "resolution-change" {r with resolution := 96} world total a before
    let _ ← rowCase "size-change" {r with size := r.size+1} world total a before
    let live ← IO.mkRef true
    let canceled ← IdealTimeline.render before.memo r edited (some total) live.get
      (fun _ _ _ => live.set false) (angles := a)
    check canceled.isNone "Superseded actual production frame completed"
  let (old,newer) ← authoredDocs
  let r ← requestFor rt old
  let rr ← requestFor rt newer
  let ow ← checked (IdealTimeline.prepare r)
  let nw ← checked (IdealTimeline.prepare rr)
  let a : OrbitAngles := ⟨-240,-88⟩
  let k := ow.sweeps.length
  let (before,_,_) ← productTimed r ow k a {}
  let changed ← rowCase "asymmetric-local" rr nw k a before
  let _ ← rowCase "asymmetric-undo" r ow k a changed
  let some s := ow.sweeps.head? | throw (IO.userError "Missing asymmetric sweep")
  let insertion ← checked (prepareWorldRows ([{s with radius := s.radius+0.27}]::ow.rows))
  let inserted ← rowCase "asymmetric-insert" r insertion (k+1) a before
  let _ ← rowCase "asymmetric-delete" r ow k a inserted
  let reversed ← checked (prepareWorldRows ow.rows.reverse)
  let _ ← rowCase "asymmetric-reorder" r reversed k a before
  editorGate rt old newer
  IO.println "PASS actual product revision performance and native editor"

/-! Diagnostic-only. Actual renderer, exact original authored fixtures,
no production implementation changes. All profile offsets/call sites stay
local; only whitelisted aggregate metrics may leave the temporary host. -/
@[extern "progred_copy_probe_begin"]
opaque beginCopyProbe (enabled : UInt8) (caseId : UInt32) : IO Unit

@[extern "progred_copy_probe_end"]
opaque endCopyProbe : IO Unit

def sameRaw (a b : Option ProgressiveRaster.Lighting) : Bool :=
  match a,b with
  | none,none => true
  | some x,some y => IdealTimeline.sameLighting x y
  | _,_ => false

def verifyProbeRaw (r : Prelude.IdealTimelineRequest) (world : SweepRows)
    (k : Nat) (angles : OrbitAngles) (ans : IdealTimeline.Rendered) : IO Unit := do
  let some selected := ans.memo.selected | throw (IO.userError "Missing probe selected raster")
  check (ans.complete && selected.rays == r.resolution*r.resolution &&
    selected.lights.size == r.resolution*r.resolution)
    "Probe did not finish exact selected raster"
  let kernel := ProgressiveRaster.Kernel.of ((world.prefix k).build.field r.field.run)
    r.size r.material r.resolution (OrbitCamera.of angles)
  for j in [:r.resolution] do
    for i in [:r.resolution] do
      check (sameRaw selected.lights[j*r.resolution+i]! (kernel.sampleLight i j))
        "Probe raw binary64 lighting mismatch"
  check (ans.bytes == reference r world k angles) "Probe independent full RGBA mismatch"

def probeCase (label : String) (id : Nat) (modes : List UInt8) (variant : String)
    (r : Prelude.IdealTimelineRequest) (world : SweepRows) (k : Nat)
    (angles : OrbitAngles) (prior : IdealTimeline.Rendered) : IO Unit := do
  for (enabled,trial) in modes.zipIdx do
    let caseId := id*10+trial
    beginCopyProbe enabled caseId.toUInt32
    let (ans,us,first) ← try
      productTimed r world k angles prior.memo
    finally
      endCopyProbe
    verifyProbeRaw r world k angles ans
    if label.startsWith "future" && variant != "baseline" then
      check (ans.memo.lastHits == r.resolution*r.resolution && ans.memo.lastMisses == 0 &&
        ans.bytes == prior.bytes) "Not actual future-only all-reuse diagnostic"
    if label == "warm-near-160" then
      check (ans.memo.lastHits == 160*160 && ans.memo.lastMisses == 0)
        "Not actual fully warmed 160-square diagnostic"
    if label == "cold-start-160" then
      check (ans.memo.lastHits == 17259 && ans.memo.lastMisses == 8341)
        "Not the actual prior 160-square scrub-start workload"
    IO.println s!"COPYPROBE id={caseId} name={label} mode={enabled} res={r.resolution} us={us} setup_us={ans.memo.setupNs/1000} raster_us={ans.memo.rasterNs/1000} first_partial_us={first} hits={ans.memo.lastHits} misses={ans.memo.lastMisses} changed={pixelDiff prior.bytes ans.bytes}"

unsafe def profileMain (args : List String) : IO Unit := do
  let variant := args.head?.getD ""
  check (["baseline","packed","structural"].contains variant) "Expected pinned probe variant"
  let wrapped := args[1]? == some "--wrapped"
  let modes : List UInt8 := if wrapped then [0,1,1,0] else [0]
  let only := args[2]?.getD "all"
  let rt ← Run.Runtime.load
  let cube ← requestFor rt (← CamExport.readDoc "examples/fidget-cube-ideal-timeline.gid")
  let world ← checked (IdealTimeline.prepare cube)
  let some changedRows := bendRows world.rows | throw (IO.userError "Missing actual local segment pair")
  let edited ← checked (prepareWorldRows changedRows)
  let some row := world.rows.head? | throw (IO.userError "Missing actual authored sweep row")
  let appended ← checked (prepareWorldRows (world.rows++[row]))
  let total := world.sweeps.length
  let a : OrbitAngles := ⟨192,48⟩
  let r160 := {cube with resolution := 160}
  let (old160,_,_) ← productTimed r160 world total a {}
  if only == "all" || only == "local-edit-160" then
    probeCase "local-edit-160" 1 modes variant r160 edited total a old160
  let (new160,_,_) ← productTimed r160 edited total a old160.memo
  if only == "all" || only == "warm-near-160" then
    probeCase "warm-near-160" 2 modes variant r160 edited (total-1) a new160
  let mut scrub := new160
  for k in [total-1,total-72,total-144,total-10,total/2,total/2+1] do
    let (q,_,_) ← productTimed r160 edited k a scrub.memo
    scrub := q
  if only == "all" || only == "cold-start-160" then
    probeCase "cold-start-160" 3 modes variant r160 edited 0 a scrub
  let r256 := {cube with resolution := 256}
  let (old256,_,_) ← productTimed r256 world total a {}
  if only == "all" || only == "local-edit-256" then
    probeCase "local-edit-256" 4 modes variant r256 edited total a old256
  let (half,_,_) ← productTimed r256 world (total/2) a old256.memo
  if only == "all" || only == "future-insert-256" then
    probeCase "future-insert-256" 5 modes variant r256 appended (total/2) a half
  let (future,_,_) ← productTimed r256 appended (total/2) a half.memo
  if only == "all" || only == "future-delete-256" then
    probeCase "future-delete-256" 6 modes variant r256 world (total/2) a future
  IO.println "PASS actual renderer copy diagnostics and independent raw/RGBA"

end Progred.IdealRevisionProductPerf

unsafe def main (args : List String) : IO Unit := Progred.IdealRevisionProductPerf.profileMain args
