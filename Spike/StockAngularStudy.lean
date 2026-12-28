import Progred.StockTimeline
import Progred.OrbitSurface
import Progred.CamExport
import Progred.IdealTimelineRender

/-! Isolated numerical study: real authored sampled stock, explicit camera
query, spatial value reuse across selected prefixes. No editor routing or
production merge. Mesh/corner samples are not a continuous visibility proof. -/
namespace Progred.StockAngularStudy
open Progred Lean CAD StockRender

def check (ok : Bool) (error : String) : IO Unit := unless ok do throw (IO.userError error)

def pack (size : Float) (grid : Array (Option Float)) : PackedStock :=
  PackedStock.of (CAD.symmetricStockFromGrid size 64 grid)

def idx (n x y z : Nat) : Nat := x+n*(y+n*z)

/-- Exact addressing operation of the existing PackedStock.axis, only the
dependency indices (not interpolation weights). An invalid pair has a
constant displayed height and reads no grid. -/
def address (stock : PackedStock) (x : Float) : Option (Nat × Nat) :=
  if Float.abs x ≥ stock.size/2 then none else
    let u := max 0 (min (stock.n-1).toFloat ((x/stock.size+0.5)*stock.n.toFloat-0.5))
    let i := u.toUInt64.toNat
    some (i,min (stock.n-1) (i+1))

def coordinates (size : Float) (w : Nat) : FloatArray :=
  (List.range w).foldl (fun a k => a.push (OrbitSurface.coord size w k)) FloatArray.empty

@[noinline] def changedMask (old new : PackedStock) (w : Nat) (coords : FloatArray) : ByteArray := Id.run do
  let axes := (List.range w).toArray.map (fun i => address old coords[i]!)
  let mut mask := ByteArray.empty
  for y in [:w] do
    for x in [:w] do
      let dirty := match axes[x]!,axes[y]! with
        | some (a,b),some (c,d) =>
          [c*old.n+a,c*old.n+b,d*old.n+a,d*old.n+b].any fun i =>
            old.heights[i]!.toBits != new.heights[i]!.toBits
        | _,_ => false
      mask := mask.push (if dirty then 1 else 0)
  return mask

@[noinline] def fresh (stock : PackedStock) (w : Nat) (coords : FloatArray) : FloatArray := Id.run do
  let mut values := FloatArray.emptyWithCapacity (w^3)
  for z in [:w] do
    for y in [:w] do
      for x in [:w] do
        values := values.push (stock.field coords[x]! coords[y]! coords[z]!)
  return values

@[noinline] def refresh (new : PackedStock) (w : Nat) (coords old : FloatArray)
    (dirty : ByteArray) : FloatArray × Nat := Id.run do
  let mut values := FloatArray.emptyWithCapacity (w^3)
  let mut count := 0
  for z in [:w] do
    for y in [:w] do
      for x in [:w] do
        if dirty[z*w+y]! != 0 || dirty[x*w+z]! != 0 || dirty[y*w+x]! != 0 then
          values := values.push (new.field coords[x]! coords[y]! coords[z]!)
          count := count+1
        else values := values.push old[idx w x y z]!
  return (values,count)

/-- Visit only the three lines through each dirty coordinate pair. Their
union is exactly the previous dense mask condition. Clone/update the
immutable FloatArray at dirty corners; untouched values stay in place. -/
@[noinline] def sparseRefresh (new : PackedStock) (w : Nat) (coords old : FloatArray)
    (dirty : ByteArray) : FloatArray × Nat := Id.run do
  let mut pairs := #[]
  for y in [:w] do
    for x in [:w] do
      if dirty[y*w+x]! != 0 then pairs := pairs.push (x,y)
  if pairs.isEmpty then return (old,0)
  let mut seen := ByteArray.mk (Array.replicate (w^3) 0)
  let mut values := old
  let mut count := 0
  for (a,b) in pairs do
    for c in [:w] do
      for (x,y,z) in [(a,b,c),(c,a,b),(b,c,a)] do
        let i := idx w x y z
        if seen[i]! == 0 then
          seen := seen.set! i 1
          values := values.set! i (new.field coords[x]! coords[y]! coords[z]!)
          count := count+1
  return (values,count)

@[noinline] def different (a b : FloatArray) : Nat := Id.run do
  let mut count := 0
  for i in [:a.size] do if a[i]!.toBits != b[i]!.toBits then count := count+1
  return count

def sameGrid (a b : Array (Option Float)) : Bool :=
  a.map (·.map Float.toBits) == b.map (·.map Float.toBits)

def locality (size : Float) (index : StockTimeline.Index) (w : Nat) : IO Unit := do
  let coords := coordinates size w
  let cases := [(0,1),(1,2),(0,36),(647,648),(648,649),(648,720),(1295,1296),
    (1296,648),(0,1296),(720,720)]
  for (a,b) in cases do
    -- These are already available at the start of a warm prefix update.
    -- Materialize both selected grids and the old lattice outside timing.
    let oldStock ← (← IO.mkRef (pack size (index.prefix a))).get
    let newStock ← (← IO.mkRef (pack size (index.prefix b))).get
    let old ← (← IO.mkRef (fresh oldStock w coords)).get
    let oldChanged ← (← IO.mkRef (different oldStock.heights newStock.heights)).get
    -- Force each pure array computation into an IO-owned reference before
    -- taking the second timestamp; otherwise Lean can defer a large pure
    -- value until its first use after the nominal timer.
    let clock ← IO.monoNanosNow
    let maskRef ← IO.mkRef (changedMask oldStock newStock w coords)
    let maskUs := ((← IO.monoNanosNow)-clock)/1000
    let mask ← maskRef.get
    let clock ← IO.monoNanosNow
    let denseRef ← IO.mkRef (refresh newStock w coords old mask)
    let denseUs := ((← IO.monoNanosNow)-clock)/1000
    let (kept,dirty) ← denseRef.get
    let clock ← IO.monoNanosNow
    let sparseRef ← IO.mkRef (sparseRefresh newStock w coords old mask)
    let sparseUs := ((← IO.monoNanosNow)-clock)/1000
    let (sparse,sparseDirty) ← sparseRef.get
    let clock ← IO.monoNanosNow
    let freshRef ← IO.mkRef (fresh newStock w coords)
    let freshUs := ((← IO.monoNanosNow)-clock)/1000
    let reference ← freshRef.get
    let changed := different old reference
    check (kept.size == w^3 && reference.size == w^3 && different kept reference == 0 &&
      sparse.size == w^3 && different sparse reference == 0 && sparseDirty == dirty &&
      dirty ≥ changed && freshUs > 0) s!"Incorrect dependency reuse {a}->{b}"
    IO.println s!"LOCAL w={w} prefix={a}->{b} grid_changed={oldChanged}/4096 dirty={dirty}/{w^3} actual_changed={changed} reused={w^3-dirty} mask_us={maskUs} dense_us={denseUs} sparse_us={sparseUs} fresh_us={freshUs}"

/-- An independent exact byte reference at the chosen view: directly use
the sampled display field's ordinary trace and world finite differences. -/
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

structure Key where
  size : UInt64
  heights : Array UInt64
  n : Nat
  res : Nat
  angles : OrbitAngles
  material : String
  deriving DecidableEq

def Key.of (stock : PackedStock) (res : Nat) (angles : OrbitAngles) (material : String) : Key :=
  ⟨stock.size.toBits,(List.range stock.heights.size).toArray.map
    (fun i => stock.heights[i]!.toBits),stock.n,res,angles,material⟩

def ask (old : List (Key × ByteArray)) (stock : PackedStock) (res : Nat)
    (angles : OrbitAngles) (material : String) : IO (ByteArray × List (Key × ByteArray) × Bool) := do
  let key := Key.of stock res angles material
  if let some (_,bytes) := old.find? (fun e => decide (e.1 = key)) then
    return (bytes,old,true)
  let some bytes ← StockTimeline.progressive stock material res (camera := OrbitCamera.of angles)
    | throw (IO.userError "Unexpected rotated stock cancellation")
  return (bytes,((key,bytes)::old).take 2,false)

def rasters (r : Prelude.StockPreviewRequest) (index : StockTimeline.Index) (folder : System.FilePath) : IO Unit := do
  let cases : List (Nat × Nat × OrbitAngles) :=
    [(0,128,.home),(648,128,⟨192,48⟩),(649,128,⟨192,48⟩),
     (1296,128,⟨-180,-88⟩),(1296,128,.home),(648,384,⟨192,48⟩),
     (648,384,⟨192,48⟩),(1296,17,⟨-240,30⟩)]
  let mut memo := []
  for ((completed,res,angle),ordinal) in cases.zipIdx do
    let stock := pack r.size (index.prefix completed)
    let t ← IO.monoNanosNow
    let (bytes,m,hit) ← ask memo stock res angle r.material
    let renderUs := ((← IO.monoNanosNow)-t)/1000
    memo := m
    let t ← IO.monoNanosNow
    let ref ← IO.mkRef (reference stock.field stock.size r.material angle res)
    let exactUs := ((← IO.monoNanosNow)-t)/1000
    let exact ← ref.get
    check (bytes.data == exact.data && bytes.size == res*res*4) "Rotated stock raster bytes differ"
    if angle.defaultView then
      check (bytes.data == (StockRender.rgba (CAD.render stock.field stock.size r.material res)).data)
        "Default camera differs from old reference"
    check (hit == (ordinal == 6)) "Camera/prefix query key returned unexpected reuse"
    IO.FS.writeBinFile (folder/s!"stock-{ordinal}-{completed}-{res}.rgba") bytes
    IO.println s!"RASTER prefix={completed} res={res} angle={repr angle} render_us={renderUs} reference_us={exactUs} key_hit={hit}"
  let stock := pack r.size (index.prefix 648)
  let live ← IO.mkRef true
  let received ← IO.mkRef 0
  let gone ← StockTimeline.progressive stock r.material 384 live.get
    (fun _ _ _ => do received.modify (·+1); live.set false) (OrbitCamera.of ⟨192,48⟩)
  check (gone.isNone && (← received.get) == 1) "Cancelled rotated preview installed a final raster"
  let old := Key.of stock 384 ⟨192,48⟩ r.material
  check (decide (old ≠ Key.of stock 384 ⟨193,48⟩ r.material) &&
    decide (old ≠ Key.of stock 128 ⟨192,48⟩ r.material) &&
    decide (old ≠ Key.of stock 384 ⟨192,48⟩ "Brass"))
    "Camera/raster/material key alias"
  IO.println "ROTATED stock: exact reference, default camera parity, separate angle/size/material keys and cancellation checked."

@[extern "progred_orbit_mesh"]
private opaque meshNative (lattice : @& FloatArray) (n : UInt32) : IO ByteArray

@[extern "progred_orbit_raster"]
private opaque meshRaster (mesh : @& ByteArray) (n color : UInt32)
  (dx dy dz rx ry rz ux uy uz : Float) : IO ByteArray

private def read32 (b : ByteArray) (i : Nat) : Nat :=
  b[i]!.toNat + 256*b[i+1]!.toNat + 65536*b[i+2]!.toNat + 16777216*b[i+3]!.toNat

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

def meshExperiment (r : Prelude.StockPreviewRequest) (index : StockTimeline.Index)
    (folder : System.FilePath) : IO Unit := do
  let angle : OrbitAngles := ⟨120,-20⟩
  let camera := OrbitCamera.of angle
  let color := (CAD.packColor (CAD.materialColor r.material)).toUInt32
  for w in [33,65] do
    let coords := coordinates r.size w
    let initial ← (← IO.mkRef (pack r.size (index.prefix 648))).get
    let next ← (← IO.mkRef (pack r.size (index.prefix 649))).get
    let old ← (← IO.mkRef (fresh initial w coords)).get
    let t ← IO.monoNanosNow
    let mask ← (← IO.mkRef (changedMask initial next w coords)).get
    let (updated,count) ← (← IO.mkRef (sparseRefresh next w coords old mask)).get
    let sampleReuseUs := ((← IO.monoNanosNow)-t)/1000
    let t ← IO.monoNanosNow
    let full ← (← IO.mkRef (fresh next w coords)).get
    let sampleFullUs := ((← IO.monoNanosNow)-t)/1000
    check (different updated full == 0) "Incremental stock lattice changed exact scalar"
    let t ← IO.monoNanosNow
    let built ← try some <$> meshNative updated w.toUInt32 catch e => do
      IO.println s!"MESH width={w} capped/unavailable: {e}; smaller valid proxy or exact ray draft remains possible"
      pure none
    let meshUs := ((← IO.monoNanosNow)-t)/1000
    let some mesh := built | continue
    let other ← meshNative full w.toUInt32
    check (mesh.data == other.data) "Refreshed stock lattice produced different indexed mesh bytes"
    let proxy ← meshRaster mesh 288 color
      camera.direction.x camera.direction.y camera.direction.z
      camera.right.x camera.right.y camera.right.z camera.up.x camera.up.y camera.up.z
    let exact := reference next.field r.size r.material angle 288
    check (proxy.size == 288*288*4 && exact.size == proxy.size) "Stock proxy raster boundary"
    let (inter,union) := maskOverlap proxy exact
    IO.FS.writeBinFile (folder/s!"stock-mesh-{w}.rgba") proxy
    IO.FS.writeBinFile (folder/s!"stock-mesh-reference-{w}.rgba") exact
    IO.println s!"MESH selected=649 width={w} dirty={count}/{w^3} sample_incremental_us={sampleReuseUs} sample_full_us={sampleFullUs} mesh_rebuild_us={meshUs} vertices={read32 mesh 4} triangles={read32 mesh 8} mesh_bytes={mesh.size} proxy_foreground={inter}/{union}; all mesh bytes match fresh"

unsafe def mainStudy (folder : System.FilePath) : IO Unit := do
  IO.FS.createDirAll folder
  let rt ← Run.Runtime.load
  let doc ← CamExport.readDoc "examples/fidget-cube.gid"
  let .stock r ← CamExport.eval rt doc "machined cube preview" [] Prelude.LayerOutput (mkConst ``Prelude.LayerOutput)
    | throw (IO.userError "Expected actual authored sampled stock")
  let .ok rows := r.paths | throw (IO.userError "Invalid authored rows")
  let base := StockRender.baseFrozen r.field r.size 64
  let some index := StockTimeline.compile base r.size r.radius rows 64
    | throw (IO.userError "Failed actual stock timeline")
  let total := (CAD.pathSegments rows).length
  check (total == 1296) s!"Unexpected actual segment count {total}"
  for k in [0,1,648,649,total] do
    check (sameGrid (index.prefix k) (StockTimeline.direct base r.size r.radius rows 64 k))
      "Exact selected prefix differs from original stamp"
  IO.println s!"AUTHORED rows={rows.length} segments={total} stock_size={r.size} grid=64"
  locality r.size index 33
  locality r.size index 65
  rasters r index folder
  meshExperiment r index folder
  IO.println "PASS actual sampled stock angular and spatial-prefix study."

end Progred.StockAngularStudy

unsafe def main (args : List String) : IO Unit :=
  Progred.StockAngularStudy.mainStudy (args.head?.getD "stock-study-evidence")
