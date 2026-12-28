import Progred.Outside
import Progred.CamExport
import Deui.WebWire

/-! Actual native headless editor event/reply path. The authored analytic
request is evaluated from the GID, not a duplicate shape. Reference final
pixels are sampled independently from the original field closure. -/
namespace Progred.OrbitInteractionCheck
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

def exact (r : Prelude.AnalyticFieldRequest) (angles : OrbitAngles)
    (resolution : Nat) : ByteArray := Id.run do
  let cam := OrbitCamera.of angles
  let side := r.size*1.52
  let pixel := side/resolution.toFloat
  let light := (CAD.Point.mk 0.25 0.55 0.85).normalized
  let base := CAD.materialColor r.material
  let vector := (light.add cam.direction).normalized
  let mut bytes := ByteArray.empty
  for j in [:resolution] do
    for i in [:resolution] do
      let u := -side/2+(i.toFloat+0.5)*pixel
      let v := side/2-(j.toFloat+0.5)*pixel
      let origin := (cam.right.scale u).add (cam.up.scale v)
      let p := CAD.trace r.field.run origin cam.direction (r.size*0.95) 32
      let color := (p.map fun hit =>
        let normal := CAD.normal r.field.run hit (r.size/2000)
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

unsafe def exercise (rt : Run.Runtime) (path name : String) (folder : System.FilePath) :
    IO Unit := do
  let doc ← CamExport.readDoc path
  let r ← CamExport.eval rt doc name [] Prelude.AnalyticFieldRequest
    (mkConst ``Prelude.AnalyticFieldRequest)
  let n := NativeField.fallbackResolution r
  IO.FS.createDirAll folder
  let async ← Outside.AsyncEval.new
  let cache ← IO.mkRef ({} : Outside.Projections)
  let effects := Outside.editsAsync rt (← IO.mkRef []) cache async (← Outside.Files.inMemory)
    .none (← Outside.Clipboard.inMemory)
  let ctx : Context := ⟨async,effects,cache⟩
  let initial : Boxed.Window := {
    m := ({doc,file := some path} : Model).taken
    d := ⟨1,1⟩, width := .ofDevice 1440, height := .ofDevice 1900}
  let started ← IO.monoMsNow
  let mut w ← settle ctx (← tick ctx initial)
  let cold := (← IO.monoMsNow)-started
  let some (key,home,initialImage) := orbitImage w | throw (IO.userError "No real view-controlled analytic raster")
  check (home.defaultView && initialImage.columns == n && hasText w "Final") "Initial camera/raster"
  let keep := (← cache.get).orbitSurface
  check (keep.misses == 1 && keep.entries.length == 1) "One prewarmed model-space lattice required"
  let some surface := keep.entries.head?.bind (·.surface) | throw (IO.userError "Authored mesh unavailable")
  check (surface.lattice.values.size == surface.lattice.width^3 &&
    surface.vertexCount > 0 && surface.triangleCount > 0 &&
    surface.mesh.size == 20+surface.vertexCount*24+surface.triangleCount*12)
    "Indexed mesh boundary/size"
  if surface.lattice.width == OrbitSurface.refinedWidth then
    check (surface.lattice.reused == OrbitSurface.latticeWidth^3) "Refined lattice discarded coarse field samples"
  let some hit := (rasters ⟨0,0⟩ w.scene).find? (fun h => h.image.rgba.data == initialImage.rgba.data)
    | throw (IO.userError "Analytic image is not drawn")
  let x := hit.x+hit.width.toFloat/2
  let y := hit.y+hit.height.toFloat/2
  check (x > 0 && x < 1440 && y > 0 && y < 1900) "Raster outside viewport"
  IO.println s!"COLD {path} {cold}ms lattice_width={surface.lattice.width} lattice_samples={surface.lattice.values.size} lattice_reused={surface.lattice.reused} lattice_bytes={surface.lattice.values.size*8} mesh_bytes={surface.mesh.size} vertices={surface.vertexCount} triangles={surface.triangleCount} mixed={surface.mixedCells} inside={surface.insideSamples} rect={hit.x},{hit.y} {hit.width}x{hit.height}"
  let original := GidText.write w.m.doc w.m.library
  let otherGraphics : Boxed.Window → List ProjectionAnswer := fun p => p.m.layouts.val.filterMap fun
    | .layer k req (.ready gs) =>
      if gs.any (fun g => g.linkOf.any (· matches .orbitControl ..)) then none
      else some (.layer k req (.ready gs))
    | _ => none
  let priorGraphics := otherGraphics w
  snapshot folder "initial" w
  let mut kernelTimes := #[]
  for i in [:12] do
    let angle : OrbitAngles := ⟨(i*22 : Nat),15⟩
    let t ← IO.monoNanosNow
    let some bytes ← surface.draw (OrbitCamera.of angle) r.material | throw (IO.userError "Native proxy draw")
    kernelTimes := kernelTimes.push ((← IO.monoNanosNow)-t)
    check (bytes.size == 288*288*4) "Native raster size"
  report "proxy_kernel" kernelTimes
  let t ← IO.monoNanosNow
  w ← tick ctx w [.press x y 0 true]
  check (w.m.viewDrag.any (·.isOrbit)) "Actual pointer failed to capture view"
  IO.println s!"PRESS ack_us={((← IO.monoNanosNow)-t)/1000}"
  let oldAnalyticMisses := (← cache.get).analytic.misses
  let mut times := #[]
  let mut acks := #[]
  for i in [1:9] do
    let start ← IO.monoNanosNow
    let xx := x+i.toFloat*12
    let yy := y+i.toFloat*3
    let input ← Outside.batch ctx.effects w (App.batches [.move xx yy])
    acks := acks.push ((← IO.monoNanosNow)-start)
    check (hasText input "Requested view" && input.m.viewCamera key != home) "Requested camera feedback missing"
    check (run sceneEdits input.frame w.scene == input.scene) "Pending camera scene edits"
    w ← settle ctx (← tick ctx input)
    times := times.push ((← IO.monoNanosNow)-start)
    let some (k,angle,image) := orbitImage w | throw (IO.userError "No current mesh frame")
    check (k == key && angle == w.m.viewCamera key && image.columns == 288 &&
      hasText w "Mesh preview" && !(hasText w "Requested view")) "Stale or full-detail draft in orbit"
    check ((← cache.get).orbitSurface.misses == keep.misses &&
      (← cache.get).analytic.misses == oldAnalyticMisses) "Field or mesh rebuilt while orbiting"
    check (GidText.write w.m.doc w.m.library == original && w.m.undo.isEmpty && !w.m.dirty)
      "View gesture changed GID or edit history"
    check (decide (otherGraphics w = priorGraphics)) "Unrelated CAM/picture changed while orbiting"
    if i == 8 then snapshot folder "draft" w
  report "pointer_ack" acks
  report "editor_orbit" times
  let some (_,angle,draft) := orbitImage w | throw (IO.userError "Missing draft")
  let (inter,union) := maskOverlap draft.rgba (exact r angle 288)
  check (union > 0 && inter > 0) "No meaningful proxy geometry"
  IO.println s!"Proxy foreground overlap {inter}/{union}; sampled proxy, not exact"
  let t ← IO.monoMsNow
  let mut final ← tick ctx w [.press (x+96) (y+24) 0 false]
  check final.m.viewDrag.isNone "Release retained gesture"
  let mut first : Option Nat := none
  while ← ctx.async.busy do
    if first.isNone && hasText final "Refining" then first := some ((← IO.monoMsNow)-t)
    IO.sleep 5
    final ← tick ctx final
  final ← settle ctx final
  let releaseMs := (← IO.monoMsNow)-t
  let some (_,settledAngle,result) := orbitImage final | throw (IO.userError "No released raster")
  let reference := exact r angle n
  check (angle == settledAngle && result.columns == n && result.rgba.data == reference.data &&
    result.rgba.data != initialImage.rgba.data && hasText final "Final" && !(hasText final "Mesh preview"))
    "Released exact pixels do not match independent rotated field reference"
  check ((← cache.get).orbitSurface.misses == keep.misses &&
    (← cache.get).analytic.misses == oldAnalyticMisses+1) "Release cache ownership"
  check (GidText.write final.m.doc final.m.library == original && final.m.undo.isEmpty && !final.m.dirty)
    "Release changed authored data"
  snapshot folder "released" final
  IO.println s!"RELEASE first_partial_ms={first}, final_ms={releaseMs}, exact_pixels={result.columns*result.rows}"
  if path.endsWith "fidget-cube.gid" then
    let t ← IO.monoMsNow
    let changed ← editControl ctx final "material" "Aluminum 6061" "Brass C360"
    let some (_,a,image) := orbitImage changed | throw (IO.userError "Missing rotated material edit")
    check (a == angle && image.rgba.data != reference.data &&
      (← cache.get).orbitSurface.misses == keep.misses) "Material invalidated geometric mesh/camera"
    let restored ← undo ctx changed
    let some (_,a,image) := orbitImage restored | throw (IO.userError "Missing rotated material undo")
    check (a == angle && image.rgba.data == reference.data && GidText.write restored.m.doc restored.m.library == original)
      "Material undo failed to recover exact rotated raster"
    let materialMs := (← IO.monoMsNow)-t
    let t ← IO.monoMsNow
    let changed ← editControl ctx restored "size · mm" "30" "36"
    let some (_,a,image) := orbitImage changed | throw (IO.userError "Missing rotated dimension edit")
    check (a == angle && image.rgba.data != reference.data &&
      (← cache.get).orbitSurface.misses == keep.misses+1) "Geometry edit retained stale mesh/camera"
    final ← undo ctx changed
    let some (_,a,image) := orbitImage final | throw (IO.userError "Missing rotated geometry undo")
    check (a == angle && image.rgba.data == reference.data &&
      (← cache.get).orbitSurface.misses == keep.misses+1 &&
      GidText.write final.m.doc final.m.library == original)
      "Geometry undo failed to retain/recover exact rotated raster"
    IO.println s!"EDITS material+undo_ms={materialMs} size+undo_ms={(← IO.monoMsNow)-t}; geometry cache correct"
  -- Start and supersede an obsolete camera while busy, then lose focus.
  let mut rapid ← tick ctx final [.press x y 0 true,.move (x-20) (y+20)]
  rapid ← tick ctx rapid [.move (x+16) (y-36),.move (x-48) (y-16),.focus false]
  rapid ← settle ctx rapid
  let some (_,rapidAngle,rapidImage) := orbitImage rapid | throw (IO.userError "No final rapid orbit")
  check (rapid.m.viewDrag.isNone && rapidAngle == rapid.m.viewCamera key &&
    rapidImage.columns == n && rapidImage.rgba.data == (exact r rapidAngle n).data &&
    GidText.write rapid.m.doc rapid.m.library == original) "Canceled generation or focus loss failed"
  -- Exact keys refuse a changed field/dimension, material is not a key.
  let key0 := OrbitSurface.Key.of r.field r.size
  check (decide (OrbitSurface.Key.of r.field (r.size+1) ≠ key0) &&
    decide (OrbitSurface.Key.of (Symbolic.reify fun x _ _ => x) r.size ≠ key0)) "Orbit key aliases"
  let canceled ← (← cache.get).orbitSurface.ask r.field r.size (pure false)
  check canceled.isNone "Obsolete proxy became an answer"
  let mut reset ← settle ctx (← tick ctx rapid [.press x y 0 true 2,.press x y 0 false])
  let some (_,resetAngle,restored) := orbitImage reset | throw (IO.userError "Reset camera missing")
  check (resetAngle.defaultView && reset.m.viewDrag.isNone && restored.rgba.data == initialImage.rgba.data)
    "Double-click failed to restore the original camera"
  if path.endsWith "fidget-cube.gid" then
    let hits := textHits ⟨0,0⟩ reset.scene
    let some title := hits.find? (·.text == "Field and CAM functions")
      | throw (IO.userError "Missing actual source section")
    let some disclosure := hits.find? (fun h => h.text.trimAscii.toString == "▾" &&
      (h.y-title.y).abs < 1 && h.x < title.x)
      | throw (IO.userError "Missing source section disclosure")
    reset ← settle ctx (← tick ctx reset [.press (disclosure.x+3) (disclosure.y-disclosure.size/2) 0 true,
      .press (disclosure.x+3) (disclosure.y-disclosure.size/2) 0 false])
    let hits := textHits ⟨0,0⟩ reset.scene
    check (hits.any fun h => h.text.trimAscii.toString == "▸" && (h.y-title.y).abs < 1)
      "Actual source section did not fold"
    reset ← tick ctx reset [.press x y 0 true]
    let mut foldedTimes := #[]
    for i in [1:7] do
      let t ← IO.monoNanosNow
      reset ← settle ctx (← tick ctx reset [.move (x+i.toFloat*12) (y+i.toFloat*3)])
      foldedTimes := foldedTimes.push ((← IO.monoNanosNow)-t)
      check (hasText reset "Mesh preview") "Folded document lost live orbit"
    report "editor_orbit_folded" foldedTimes
    reset ← settle ctx (← tick ctx reset [.focus false])
    check (reset.m.viewDrag.isNone && hasText reset "Final" &&
      GidText.write reset.m.doc reset.m.library == original) "Folded focus/release changed document"
    let pending ← tick ctx reset [.press x y 0 true,.move (x-24) (y+12)]
    let requested := pending.m.viewCamera key
    let resized ← settle ctx (← tick ctx pending [.resize 1200 1800])
    let some (_,resizedAngle,resizedImage) := orbitImage resized
      | throw (IO.userError "No raster after resizing active orbit")
    check (resized.m.viewDrag.isNone && resized.width.count == 1200 && resized.height.count == 1800 &&
      resizedAngle == requested && resizedImage.columns == n && hasText resized "Final" &&
      GidText.write resized.m.doc resized.m.library == original)
      "Resize retained an obsolete orbit gesture, raster or graph edit"
    IO.println "RESIZE: active orbit completed at the current angle and viewport."
  IO.println s!"PASS {path}: exact rotated raster, independent generalized field, gesture history, supersession and retained lattice"

def boundary : IO Unit := do
  let f := Symbolic.reify (fun x y z => x*x+y-z)
  let some coarse ← OrbitSurface.samples f 30 3 (pure true) | throw (IO.userError "Sample coarse")
  let some fine ← OrbitSurface.samples f 30 5 (pure true) (some coarse)
    | throw (IO.userError "Sample nested fine")
  let some fresh ← OrbitSurface.samples f 30 5 (pure true) | throw (IO.userError "Sample fresh fine")
  check (fine.reused == 27 && (List.range 125).all (fun i =>
    fine.values[i]!.toBits == fresh.values[i]!.toBits)) "Nested samples are not exact"
  let other := Symbolic.reify (fun x y z => x*x+y+z)
  let some mixed ← OrbitSurface.samples other 30 5 (pure true) (some coarse)
    | throw (IO.userError "Sample different geometry")
  let some freshOther ← OrbitSurface.samples other 30 5 (pure true)
    | throw (IO.userError "Fresh different geometry")
  check (mixed.reused == 0 && (List.range 125).all (fun i =>
    mixed.values[i]!.toBits == freshOther.values[i]!.toBits))
    "Nested samples retained another source field"
  let r := Prelude.analyticFieldPreview (Symbolic.reify fun _ _ _ => (1 : Symbolic.Expr)) 30 "Brass" 32
  let some (noMesh,memo) ← ({} : OrbitSurface.Memo).ask r.field r.size (pure true)
    | throw (IO.userError "Empty surface request canceled")
  check (noMesh.isNone && memo.misses == 1) "Empty field fabricated a mesh"
  let some (cached,again) ← memo.ask r.field r.size (pure true)
    | throw (IO.userError "Empty surface repeat canceled")
  check (cached.isNone && again.hits == 1 && again.misses == 1) "Empty field rebuilt"
  let some gs ← NativeField.orbitDraft r .home noMesh (pure true)
    | throw (IO.userError "Missing ray draft fallback")
  check (gs.any fun g => match g with | .label _ _ t _ _ => t.contains "Ray draft" | _ => false)
    "No valid mesh did not fall back to a labeled ray draft"
  let calls ← IO.mkRef 0
  let cancelled ← OrbitSurface.samples f 30 33 (do calls.modify (·+1); pure ((← calls.get)<3))
  check cancelled.isNone "Partial lattice escaped cancellation"
  IO.println "BOUNDARY: bit-exact nested lattice, no-surface ray draft, cached failed mesh, and partial cancellation checked."

end Progred.OrbitInteractionCheck

unsafe def main (args : List String) : IO Unit := do
  let folder : System.FilePath := args.head?.getD "orbit-evidence"
  Progred.OrbitInteractionCheck.boundary
  let rt ← Progred.Run.Runtime.load
  Progred.OrbitInteractionCheck.exercise rt "examples/fidget-cube.gid" "analytic field view" (folder/"cube")
  Progred.OrbitInteractionCheck.exercise rt "examples/woven-orb.gid" "analytic preview" (folder/"woven")
