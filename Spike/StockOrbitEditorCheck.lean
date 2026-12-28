import Progred.Outside
import Progred.CamExport
import Deui.WebWire

/-! Actual native headless editor event/reply path. The authored analytic
request is evaluated from the GID, not a duplicate shape. Reference final
pixels are sampled independently from the original field closure. -/
namespace Progred.StockOrbitEditorCheck
open Progred Lean Deui

def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

def coord (n : Int) : Float := if n < 0 then -n.natAbs.toFloat else n.natAbs.toFloat

structure RasterHit where
  x : Float
  y : Float
  width : Nat
  height : Nat
  image : Raster

partial def rasters (origin : Deui.Point) : Scene → List RasterHit
  | .group p xs | .clip p xs _ _ => xs.flatMap (rasters (origin+p))
  | .shape (.raster p w h image) =>
    let p := origin+p
    [⟨coord p.x.count,coord p.y.count,w.count,h.count,image⟩]
  | _ => []

partial def texts : Scene → List String
  | .group _ xs | .clip _ xs _ _ => xs.flatMap texts
  | .shape (.text _ _ _ _ text) => [text]
  | _ => []

structure TextHit where
  text : String
  x : Float
  y : Float
  size : Float

partial def textHits (origin : Deui.Point) : Scene → List TextHit
  | .group p xs | .clip p xs _ _ => xs.flatMap (textHits (origin+p))
  | .shape (.text p _ size _ t) =>
    let p := origin+p
    [⟨t,coord p.x.count,coord p.y.count,size.count.toFloat⟩]
  | _ => []

def hasText (w : Boxed.Window) (needle : String) : Bool :=
  (texts w.scene).any (·.contains needle)

def orbitImage (w : Boxed.Window) : Option (ViewKey × OrbitAngles × RasterSource) :=
  w.m.layouts.val.findSome? fun
    | .layer _ _ (.ready gs) | .layer _ _ (.progress _ _ _ gs) =>
      if !gs.any (fun g => g.linkOf.any (· matches .viewControl ..)) then none else
      gs.findSome? fun
        | .raster _ _ _ _ im (some (.orbitControl key angles)) =>
          some (key,angles,im)
        | _ => none
    | _ => none

structure Context where
  async : Outside.AsyncEval
  effects : Outside.Effects
  cache : IO.Ref Outside.Projections

unsafe def tick (ctx : Context) (w : Boxed.Window) (events : List App.Event := []) :
    IO Boxed.Window := do
  let input ← Outside.batch ctx.effects w (App.batches events)
  return (← Outside.given ctx.effects input).1.sent

unsafe def settle (ctx : Context) (initial : Boxed.Window) : IO Boxed.Window := do
  let mut w := initial
  for _ in [:16000] do
    if !(← ctx.async.busy) then return w
    IO.sleep 5
    w ← tick ctx w
  throw (IO.userError "Native orbit settle timed out")

unsafe def editControl (ctx : Context) (w : Boxed.Window) (name old next : String) :
    IO Boxed.Window := do
  let hits := textHits ⟨0,0⟩ w.scene
  let some label := hits.find? (·.text == name) | throw (IO.userError s!"Missing {name}")
  let some number := hits.find? (fun h => (h.text == old || h.text == "\""++old++"\"") &&
      h.x ≥ label.x && (h.y-label.y).abs < 2) | throw (IO.userError s!"Missing {old}")
  let x := number.x+3
  let y := number.y-number.size/2
  let w ← tick ctx w [.press x y 0 true,.press x y 0 false]
  settle ctx (← tick ctx w [.key 97 true 2,.key 97 false 2,.text next,.key 13 true 0,.key 13 false 0])

unsafe def undo (ctx : Context) (w : Boxed.Window) : IO Boxed.Window :=
  do settle ctx (← tick ctx w [.key 122 true 2,.key 122 false 2])

def exact (field : CAD.Field) (size : Float) (material : String) (angles : OrbitAngles)
    (resolution : Nat) : ByteArray := Id.run do
  let cam := OrbitCamera.of angles
  let side := size*1.52
  let pixel := side/resolution.toFloat
  let light := (CAD.Point.mk 0.25 0.55 0.85).normalized
  let base := CAD.materialColor material
  let vector := (light.add cam.direction).normalized
  let mut bytes := ByteArray.empty
  for j in [:resolution] do
    for i in [:resolution] do
      let u := -side/2+(i.toFloat+0.5)*pixel
      let v := side/2-(j.toFloat+0.5)*pixel
      let origin := (cam.right.scale u).add (cam.up.scale v)
      let p := CAD.trace field origin cam.direction (size*0.95) 32
      let color := (p.map fun hit =>
        let normal := CAD.normal field hit (size/2000)
        let diffuse := max 0 (normal.dot light)
        let spec := max 0 (normal.dot vector)
        let glossy := spec*spec*spec*spec*spec*spec*spec*spec
        let intensity := 0.22 + 0.70*diffuse
        CAD.packColor ((base.scale intensity).add ((CAD.Point.mk 0.24 0.24 0.24).scale glossy))).getD 0x151d2c
      bytes := bytes.push ((color/65536)%256).toUInt8
        |>.push ((color/256)%256).toUInt8 |>.push (color%256).toUInt8 |>.push 255
  return bytes

def maskOverlap (a b : ByteArray) : Nat × Nat := Id.run do
  let foreground := fun (bs : ByteArray) (i : Nat) =>
    !(bs[4*i]! == 0x15 && bs[4*i+1]! == 0x1d && bs[4*i+2]! == 0x2c)
  let mut inter := 0
  let mut union := 0
  for i in [:min a.size b.size/4] do
    let x := foreground a i
    let y := foreground b i
    if x && y then inter := inter+1
    if x || y then union := union+1
  return (inter,union)

unsafe def snapshot (folder : System.FilePath) (name : String) (w : Boxed.Window) : IO Unit := do
  IO.FS.writeFile (folder/(name++".scene.json")) (WebWire.scene w.scene).compress
  if let some (_,angles,im) := orbitImage w then
    IO.FS.writeBinFile (folder/(name++".rgba")) im.rgba
    IO.println s!"SNAPSHOT {name} pixels={im.columns}x{im.rows}, angle={repr angles}"

def report (label : String) (xs : Array Nat) : IO Unit := do
  let ys := xs.qsort (· ≤ ·)
  IO.println s!"BENCH {label} n={ys.size} p50_us={ys[ys.size/2]!/1000} p95_us={ys[ys.size*95/100]!/1000} max_us={ys.back!/1000}"

def idealStages (cache : IO.Ref Outside.Projections) (label : String) : IO Unit := do
  let p ← cache.get
  IO.println s!"IDEAL_STAGES {label} prepared_world_hits={p.idealWorldHits} prepare_us={p.idealPrepareNs/1000} scene_us={p.idealSceneNs/1000} proxy_us={p.idealProxyNs/1000} draw_us={p.idealDrawNs/1000}"

def track (w : Boxed.Window) : Option (ViewKey × Nat × Float × Float) := do
  let (key,total) ← w.m.layouts.val.findSome? fun
    | .layer _ _ (.ready gs) => gs.findSome? fun g =>
      match g.linkOf with
      | some (.viewControl key .seek total _) => some (key,total)
      | _ => none
    | _ => none
  let h ← (textHits ⟨0,0⟩ w.scene).find? (·.text.startsWith "Completed segments")
  return (key,total,h.x,h.y+16)

def checked {α : Type} : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError e)

unsafe def exercise (rt : Run.Runtime) (path name : String) (folder : System.FilePath) : IO Unit := do
  let doc ← CamExport.readDoc path
  let req ← CamExport.eval rt doc name [] Prelude.LayerOutput (mkConst ``Prelude.LayerOutput)
  let result : Float × String × Nat × (Nat → IO CAD.Field) × Nat × Bool ← match req with
    | .stock r => do
      let rows ← checked r.paths
      let base := StockRender.baseFrozen r.field r.size r.view.gridSize
      let expected := fun (k : Nat) => do
        let packed ← IO.mkRef (StockRender.PackedStock.of (CAD.symmetricStockFromGrid r.size r.view.gridSize
          (StockTimeline.direct base r.size r.radius rows r.view.gridSize k)))
        let frozen ← packed.get
        pure frozen.field
      let .timeline n := r.view | throw (IO.userError "Expected sampled timeline")
      pure (r.size,r.material,n,expected,(CAD.pathSegments rows).length,true)
    | .idealTimeline r => do
      let world ← checked (IdealTimeline.prepare r)
      let expected := fun (k : Nat) => do
        let volume ← IO.mkRef (world.prefix k).build
        let frozen ← volume.get
        pure (frozen.field r.field.run)
      pure (r.size,r.material,r.resolution,expected,world.sweeps.length,false)
    | _ => throw (IO.userError "Expected typed timeline")
  let (size,material,resolution,expected,bound,stock) := result
  IO.FS.createDirAll folder
  let async ← Outside.AsyncEval.new
  let cache ← IO.mkRef ({} : Outside.Projections)
  let effects := Outside.editsAsync rt (← IO.mkRef []) cache async (← Outside.Files.inMemory)
    .none (← Outside.Clipboard.inMemory)
  let ctx : Context := ⟨async,effects,cache⟩
  let initial : Boxed.Window := {
    m := ({doc,file := some path} : Model).taken
    d := ⟨1,1⟩,width := .ofDevice 1440,height := .ofDevice 1900}
  let mut w ← settle ctx (← tick ctx initial)
  let some (key,total,sx,sy) := track w | throw (IO.userError "Missing authored timeline track")
  check (bound == total) "Wrong total"
  let original := GidText.write w.m.doc w.m.library
  let memo := fun p : Outside.Projections => if stock then p.stock.orbit else p.idealOrbit.surfaces
  check ((memo (← cache.get)).misses == 0) "Eager timeline mesh"
  w ← settle ctx (← tick ctx w [.press (sx+172) sy 0 true,.press (sx+172) sy 0 false])
  let k := w.m.viewCursor key total
  check (k > 0 && k < total && (memo (← cache.get)).misses == 0) "Seek selected time with no mesh"
  let some (ok,home,image) := orbitImage w | throw (IO.userError "Missing selected stock raster")
  check (ok == key && home.defaultView) "Camera identity"
  let some hit := (rasters ⟨0,0⟩ w.scene).find? (fun h => h.image.rgba.data == image.rgba.data)
    | throw (IO.userError "Timeline raster not drawn")
  let x := hit.x+hit.width.toFloat/2
  let y := hit.y+hit.height.toFloat/2
  snapshot folder "selected-home" w
  w ← tick ctx w [.press x y 0 true]
  check (w.m.viewDrag.any (·.isOrbit)) "Physical model orbit was not captured"
  let mut timings := #[]
  for i in [1:7] do
    let t ← IO.monoNanosNow
    w ← settle ctx (← tick ctx w [.move (x+i.toFloat*12) (y+i.toFloat*4)])
    timings := timings.push ((← IO.monoNanosNow)-t)
    let some (key',angles,draft) := orbitImage w | throw (IO.userError "Missing selected draft")
    check (key' == key && angles == w.m.viewCamera key && w.m.viewCursor key total == k &&
        hasText w s!"Completed segments  {k} / {total}" && draft.columns == min 288 resolution &&
        hasText w "Mesh preview") "Orbit changed time or displayed wrong angle"
    check ((memo (← cache.get)).misses == 1) "Geometry rebuilt on camera motion"
    if !stock && (i == 1 || i == 6) then idealStages cache (if i == 1 then "cold" else "warm")
  IO.println s!"COLD_PROXY {path} us={timings[0]!/1000}"
  report "warm_motion" (timings.extract 1 timings.size)
  snapshot folder "mesh" w
  let some (_,_,motionImage) := orbitImage w | throw (IO.userError "Missing actual proxy")
  let angle := w.m.viewCamera key
  let t ← IO.monoNanosNow
  w ← settle ctx (← tick ctx w [.press (x+72) (y+24) 0 false])
  let settledNs := (← IO.monoNanosNow)-t
  let some (_,a,final) := orbitImage w | throw (IO.userError "Missing final selected raster")
  check (a == angle && final.columns == resolution && hasText w "Final" &&
    w.m.viewCursor key total == k) "Release did not settle same selected cut and angle"
  check (final.rgba == exact (← expected k) size material angle resolution) "Released selected ray reference mismatch"
  let reference ← if final.columns == motionImage.columns then pure final.rgba else do
    pure (exact (← expected k) size material angle motionImage.columns)
  let (intersection,union) := maskOverlap motionImage.rgba reference
  IO.println s!"PROXY foreground_iou={intersection.toFloat/(max 1 union).toFloat}"
  IO.println s!"RELEASE selected={k} total={total} angle={repr angle} res={resolution} elapsed_us={settledNs/1000}"
  snapshot folder "exact" w
  -- Another actual time change must preserve the independent camera.
  w ← settle ctx (← tick ctx w [.press (sx+174) sy 0 true,.press (sx+174) sy 0 false])
  let next := w.m.viewCursor key total
  check (next != k && w.m.viewCamera key == angle && (memo (← cache.get)).misses == 1)
    "Time control changed camera or eagerly generated mesh"
  let some (_,angle',nextImage) := orbitImage w | throw (IO.userError "Missing next exact raster")
  check (angle' == angle && nextImage.rgba == exact (← expected next) size material angle resolution)
    "Seek after orbit mismatch"
  snapshot folder "seek-at-angle" w
  w ← tick ctx w [.press x y 0 true]
  let t ← IO.monoNanosNow
  w ← settle ctx (← tick ctx w [.move (x+12) (y+4)])
  let motionNs := (← IO.monoNanosNow)-t
  let keep := memo (← cache.get)
  let some surface := keep.entries.head?.bind (·.surface) | throw (IO.userError "Missing selected retained surface")
  check (keep.misses == 2 && keep.entries.length ≤ 2 && surface.lattice.reused > 0)
    "No bounded selected-time proxy reuse"
  if !stock then
    let p ← cache.get
    check (p.idealOrbit.localityHits == 1 && p.idealWorldHits > 0) "General ideal selected-corner locality/world preparation not used"
    idealStages cache "next-cut"
  do
    let field ← expected next
    let some fresh ← OrbitSurface.samplePrepared surface.lattice.owner field size surface.lattice.width (pure true)
      | throw (IO.userError "Independent selected mesh lattice")
    check ((List.range fresh.values.size).all (fun i =>
      fresh.values[i]!.toBits == surface.lattice.values[i]!.toBits))
      "Retained corner differs from independent direct selected field"
    let some mesh ← OrbitSurface.mesh fresh (pure true) | throw (IO.userError "Independent selected mesh")
    check (mesh.mesh == surface.mesh) "Retained corners produce different indexed proxy"
  IO.println s!"SELECTED_PROXY next={next} elapsed_us={motionNs/1000} grid={surface.lattice.width} retained={surface.lattice.reused} mesh_bytes={surface.mesh.size}"
  w ← settle ctx (← tick ctx w [.press (x+12) (y+4) 0 false])
  let a := w.m.viewCamera key
  w ← tick ctx w [.press (sx+15) (sy+19) 0 true,.press (sx+15) (sy+19) 0 false]
  check (w.m.viewPlaying == some key) "Play control lost after orbit"
  for _ in [:250] do
    IO.sleep 20
    w ← tick ctx w
    if w.m.viewCursor key total > next then break
  check (w.m.viewCursor key total > next && w.m.viewCamera key == a) "Playback failed or altered camera"
  w ← settle ctx (← tick ctx w [.press (sx+15) (sy+19) 0 true,.press (sx+15) (sy+19) 0 false])
  check (w.m.viewPlaying.isNone && w.m.viewCamera key == a && GidText.write w.m.doc w.m.library == original &&
    w.m.undo.isEmpty && !w.m.dirty) "View state leaked into authored GID/history"
  let some (_,a',last) := orbitImage w | throw (IO.userError "Missing pause raster")
  check (a' == a && last.rgba == exact (← expected (w.m.viewCursor key total)) size material a resolution)
    "Pause exact reference differs"
  snapshot folder "paused" w
  IO.println s!"PASS {path} actual orbit/seek/play/pause with independent exact same-camera pixels"

end Progred.StockOrbitEditorCheck

unsafe def main (args : List String) : IO Unit := do
  let rt ← Progred.Run.Runtime.load
  let folder : System.FilePath := args.head?.getD "stock-orbit-evidence"
  if args[1]? != some "ideal" then
    Progred.StockOrbitEditorCheck.exercise rt "examples/fidget-cube.gid" "machined cube preview" (folder/"sampled")
  if args[1]? != some "sampled" then
    Progred.StockOrbitEditorCheck.exercise rt "examples/fidget-cube-ideal-timeline.gid"
      "ideal knurled surface preview" (folder/"ideal")
