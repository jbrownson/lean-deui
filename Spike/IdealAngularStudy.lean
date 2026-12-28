import Progred.IdealTimelineRender
import Progred.StockRender
import Progred.CamExport

/-! Isolated selected-time angular study. World rows/BVH independent of
the exact ray camera key; no eager all-time film or mesh authority. -/
namespace Progred.IdealAngularStudy
open Progred Lean CAD CAD.IdealSweep

def check (a : Bool) (message : String) : IO Unit := unless a do throw (IO.userError message)
def checked {α : Type} : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError e)

@[noinline] def reference (field : CAD.Field) (size : Float) (material : String)
    (angles : OrbitAngles) (n : Nat) : ByteArray := Id.run do
  let c := OrbitCamera.of angles
  let side := size*1.52
  let pixel := side/n.toFloat
  let light := (CAD.Point.mk 0.25 0.55 0.85).normalized
  let base := CAD.materialColor material
  let half := (light.add c.direction).normalized
  let mut out := #[]
  for j in [:n] do
    for i in [:n] do
      let u := -side/2+(i.toFloat+0.5)*pixel
      let v := side/2-(j.toFloat+0.5)*pixel
      let origin := (c.right.scale u).add (c.up.scale v)
      let hit := CAD.trace field origin c.direction (size*0.95) 32
      out := out.push (hit.map fun p =>
        let normal := CAD.normal field p (size/2000)
        let diffuse := max 0 (normal.dot light)
        let spec := max 0 (normal.dot half)
        let glossy := spec*spec*spec*spec*spec*spec*spec*spec
        let intensity := 0.22+0.70*diffuse
        CAD.packColor ((base.scale intensity).add ((CAD.Point.mk 0.24 0.24 0.24).scale glossy)))
  return StockRender.rgba out

def runCases (r : Prelude.IdealTimelineRequest) (world : SweepRows)
    (cases : List (Nat × Nat × OrbitAngles)) (label : String)
    (folder : System.FilePath) : IO Unit := do
  let mut memo : IdealTimeline.Memo := {}
  for ((requested,res,a),ordinal) in cases.zipIdx do
    let rr := {r with resolution := res}
    let oldKey := memo.entry.map (·.key)
    let key := IdealTimeline.Key.of rr world a
    let oldMisses := memo.misses
    let t ← IO.monoNanosNow
    let first ← IO.mkRef (none : Option Nat)
    let some answer ← IdealTimeline.render memo rr world (some requested) (pure true)
        (fun _ _ _ => do if (← first.get).isNone then first.set (some (((← IO.monoNanosNow)-t)/1000)))
        (angles := a)
      | throw (IO.userError "Unexpected camera query cancellation")
    let result ← checked answer
    let nativeUs := ((← IO.monoNanosNow)-t)/1000
    memo := result.memo
    let selectedField := ((world.prefix requested).build).field r.field.run
    let t ← IO.monoNanosNow
    let exactRef ← IO.mkRef (reference selectedField r.size r.material a res)
    let exactUs := ((← IO.monoNanosNow)-t)/1000
    let exact ← exactRef.get
    check (result.bytes.data == exact.data && result.completed == requested &&
      result.complete && result.samples == res*res)
      s!"Exact angular ideal raster differs at {label} K{requested} angle{repr a}"
    let some e := memo.entry | throw (IO.userError "No keyed world/ray memo")
    check (decide (e.key = key) && e.scene.count == world.sweeps.length) "Wrong camera or world key"
    if let some old := oldKey then
      if old != key then
        check (memo.misses == oldMisses+1 && memo.lastHits == 0 &&
          memo.reusedRows == world.rows.length) "Different camera/resolution reused old ray/light samples or discarded scene"
    if a.defaultView then
      check (result.bytes.data == (StockRender.rgba (CAD.render selectedField r.size r.material res)).data)
        "Original default camera changed"
    if label == "authored" || ordinal%8 == 0 then
      IO.FS.writeBinFile (folder/s!"{label}-{ordinal}-{requested}-{res}.rgba") result.bytes
    IO.println s!"IDEAL {label} K={requested} res={res} angle={repr a} native_us={nativeUs} exact_us={exactUs} first_us={← first.get} hits={memo.lastHits} misses={memo.lastMisses} reused_rows={memo.reusedRows} intervals={e.intervals} events={e.events}"
  -- Same selected view recolors using retained exact geometry samples.
  let some previous := cases.getLast? | throw (IO.userError "No case")
  let (k,res,a) := previous
  let rr := {r with resolution := res,material := "Copper"}
  let some result ← IdealTimeline.render memo rr world (some k) (angles := a)
    | throw (IO.userError "Recolor canceled")
  let result ← checked result
  check (result.memo.lastMisses == 0 &&
    result.bytes.data == (reference ((world.prefix k).build.field r.field.run) r.size rr.material a res).data)
    "Same-camera material misused exact temporal lights"
  let live ← IO.mkRef true
  let cancelled ← IdealTimeline.render memo {r with resolution := 64} world (some k) live.get
    (fun _ _ _ => live.set false) (angles := ⟨275,10⟩)
  check cancelled.isNone "Obsolete angular ideal query completed"
  IO.println s!"PASS {label} all selected queries, angle key and world-scene reuse, recolor and cancellation."

def asymmetric : IO Prelude.IdealTimelineRequest := do
  let a ← checked (ToolAxis.ofDirection ⟨1,0,1⟩)
  let b ← checked (ToolAxis.ofDirection ⟨0,1,0.7⟩)
  let long : Row := (List.range 18).map fun i => ⟨-3+0.35*i.toFloat,-1,1+0.1*i.toFloat⟩
  let rowA : Rows := [long,[],[⟨3,0,1⟩,⟨2,1,2.2⟩],[⟨-2,1,2⟩]]
  let rowB : Rows := [[⟨1,-3,-1⟩,⟨1,-1,-1⟩,⟨2,-0.5,0.5⟩],[⟨-1,1,0⟩,⟨-1,2.2,0⟩]]
  -- Asymmetric algebraic field: offset cuboid union a quadratic sphere.
  -- Its sign is a sphere but the scalar is deliberately not an SDF.
  let base := Symbolic.reify fun x y z =>
    let lit := Symbolic.Expr.lit
    let a := max (Symbolic.Expr.unary .abs (x+lit 0.4)-4)
      (max (Symbolic.Expr.unary .abs (y-lit 0.2)-lit 2.5) (Symbolic.Expr.unary .abs (z-lit 0.8)-lit 3.5))
    let b := (x-lit 2.5)*(x-lit 2.5)+(y+lit 1.7)*(y+lit 1.7)+(z+lit 0.6)*(z+lit 0.6)-9
    min a b
  return ⟨base,12,"Brass C360",.flat [.ok (⟨a,rowA⟩,1.1),.ok (⟨b,rowB⟩,0.65)],24⟩

unsafe def study (folder : System.FilePath) : IO Unit := do
  IO.FS.createDirAll folder
  let rt ← Run.Runtime.load
  let doc ← CamExport.readDoc "examples/fidget-cube-ideal-timeline.gid"
  let .idealTimeline r ← CamExport.eval rt doc "ideal knurled surface preview" []
      Prelude.LayerOutput (mkConst ``Prelude.LayerOutput)
    | throw (IO.userError "Expected actual authored ideal timeline")
  let world ← checked (IdealTimeline.prepare r)
  let total := world.sweeps.length
  let a : OrbitAngles := ⟨192,48⟩
  let b : OrbitAngles := ⟨-240,-88⟩
  IO.println s!"AUTHORED ideal rows={world.rows.length} sweeps={total}"
  runCases r world [(0,96,.home),(total/2,96,a),(total/2+1,96,a),(total/2,96,a),
    (total,96,b),(total,96,b),(total/2,256,a),(total/2,256,a)] "authored" folder
  let r ← asymmetric
  let world ← checked (IdealTimeline.prepare r)
  let n := world.sweeps.length
  IO.println s!"ASYMMETRIC mixed radii/axes disconnected rows={world.rows.length} sweeps={n}"
  let cases := (List.range (n+1)).map (fun k => (k,24,a)) ++
    ((List.range (n+1)).reverse.map (fun k => (k,24,b)))
  runCases r world cases "asymmetric" folder

end Progred.IdealAngularStudy

unsafe def main (args : List String) : IO Unit :=
  Progred.IdealAngularStudy.study (args.head?.getD "ideal-angular-evidence")
