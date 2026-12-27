import Progred.CamExport
import Lean.Data.Json

/-! Isolated pure numerical experiment. The production CAD and typed program
are unchanged. Every measured variant is compared against the exact current
reference at its original grid and pixel resolutions. -/
namespace Progred.StockBench
open CAD Lean

@[noinline] def baseGrid (f : CAD.Field) (size : Float) (n : Nat) :
    Array (Option Float) := Id.run do
  if n == 0 || n > 100 || !(size > 0) || !CAD.finite size then return #[]
  let step := size/n.toFloat
  let coord := fun i : Nat => -size/2+(i.toFloat+0.5)*step
  let mut out := #[]
  for j in [:n] do
    for i in [:n] do
      out := out.push (CAD.surfaceHeight f (size*0.51) (coord i) (coord j) 24)
  return out

/-- Exactly the original stamp loop; valid radius is checked even on a
base-grid hit. No row sharing between densities and no path simplification. -/
@[noinline] def stampGrid (initial : Array (Option Float)) (size radius : Float)
    (paths : List CAD.Row) (n : Nat) : Array (Option Float) := Id.run do
  if n == 0 || n > 100 || !(size > 0) || !(radius > 0) || !finite size || !finite radius then return #[]
  let step := size/n.toFloat
  let coord := fun i : Nat => -size/2+(i.toFloat+0.5)*step
  let index := fun x : Float => (max 0 (min (n-1).toFloat ((x+size/2)/step))).toUInt64.toNat
  let mut out := initial
  -- Every continuous segment affects only its expanded XY rectangle.
  -- As with ball stamps, using that conservative bound avoids checking
  -- every segment for every pixel; the exact lower envelope inside the
  -- footprint is evaluated by BallSweep.lower.
  for segment in pathSegments paths do
    let sweep := BallSweep.fromTips segment radius
    let a := segment.start
    let b := segment.stop
    let imin := index (min a.x b.x-radius-step)
    let imax := index (max a.x b.x+radius+step)
    let jmin := index (min a.y b.y-radius-step)
    let jmax := index (max a.y b.y+radius+step)
    for j in [jmin:jmax+1] do
      for i in [imin:imax+1] do
        if let some bottom := sweep.lower (coord i) (coord j) then
          let k := j*n+i
          if let some (some h) := out[k]? then
            out := out.set! k (some (min h bottom))
  return out

structure BaseKey where
  graph : String
  sizeBits : UInt64
  n : Nat
  deriving DecidableEq

def BaseKey.of (f : Symbolic.Field) (size : Float) (n : Nat) : BaseKey :=
  ⟨Symbolic.exportExpr f.expression, size.toBits, n⟩

structure BaseMemo where
  entries : List (BaseKey × Array (Option Float)) := []

@[noinline] def BaseMemo.ask (memo : BaseMemo) (f : Symbolic.Field) (size : Float)
    (n : Nat) : (Array (Option Float) × BaseMemo × Bool) := Id.run do
  let k := BaseKey.of f size n
  if !finite size || !(size > 0) || n == 0 || n > 100 || k.graph.length > 262144 then
    return (baseGrid f.run size n, memo, false)
  if let some (_, value) := memo.entries.find? (fun e => decide (e.1 = k)) then
    return (value, {entries := ((k,value) :: memo.entries.filter (fun e => decide (e.1 ≠ k))).take 4}, true)
  let value := baseGrid f.run size n
  return (value, {entries := ((k,value) :: memo.entries).take 4}, false)

/-- One input coordinate's interpolation address. Preserve operation order;
do not replace division by an approximate reciprocal. -/
structure Axis where
  i : Nat
  next : Nat
  weight : Float

structure DenseStock where
  size : Float
  n : Nat
  heights : Array Float

@[noinline] def DenseStock.of (stock : CAD.SymmetricStock) : DenseStock :=
  ⟨stock.size, stock.n, stock.heights.map (fun h => h.getD (-stock.size))⟩

private def axis (stock : DenseStock) (x : Float) : Option Axis :=
  let size := stock.size
  let n := stock.n
  if n == 0 || !(size > 0) || Float.abs x ≥ size/2 then none
  else
    let u := max 0 (min (n-1).toFloat ((x/size+0.5)*n.toFloat-0.5))
    let i := u.toUInt64.toNat
    some ⟨i,min (n-1) (i+1),u-i.toFloat⟩

private def pairHeight (stock : DenseStock) (x y : Option Axis) : Float :=
  match x,y with
  | some a,some b =>
    let at_ := fun i j => stock.heights[j*stock.n+i]?.getD (-stock.size)
    let low := at_ a.i b.i*(1-a.weight)+at_ a.next b.i*a.weight
    let high := at_ a.i b.next*(1-a.weight)+at_ a.next b.next*a.weight
    low*(1-b.weight)+high*b.weight
  | _,_ => -stock.size

/-- Same trilinear expression, sharing each coordinate address between its
two uses and replacing absent sampled heights with the same old default.
This is a display-only alternative, never used for checked tool heights. -/
@[noinline] def DenseStock.field (stock : DenseStock) (x y z : Float) : Float :=
  let ax := axis stock x
  let ay := axis stock y
  let az := axis stock z
  max (Float.abs x-pairHeight stock ay az)
    (max (Float.abs y-pairHeight stock az ax) (Float.abs z-pairHeight stock ax ay))

structure Lighting where
  intensity : Float
  glossy : Float

/-- Same ray trace, normals, coefficients and pixel order as CAD.render;
only color multiplication/packing is separated. Pure Lean fallback only,
not a claim of equivalence to the distinct optional Fidget shading path. -/
@[noinline] def lightGrid (f : CAD.Field) (size : Float) (resolution : Nat) :
    Array (Option Lighting) := Id.run do
  if !finite size || !(size > 0) || resolution == 0 || resolution > 160 then
    return #[]
  let direction : CAD.Point := ⟨0.577350269,0.577350269,0.577350269⟩
  let right : CAD.Point := ⟨0.707106781,-0.707106781,0⟩
  let up : CAD.Point := ⟨-0.40824829,-0.40824829,0.81649658⟩
  let light : CAD.Point := (CAD.Point.mk 0.25 0.55 0.85).normalized
  let side := size*1.52
  let pixel := side/resolution.toFloat
  let mut output := #[]
  for j in [:resolution] do
    for i in [:resolution] do
      let u := -side/2+(i.toFloat+0.5)*pixel
      let v := side/2-(j.toFloat+0.5)*pixel
      let origin := (right.scale u).add (up.scale v)
      let hit := CAD.trace f origin direction (size*0.95) 32
      let sample := hit.map fun p =>
        let n := CAD.normal f p (size/2000)
        let diffuse := max 0 (n.dot light)
        let halfVector := (light.add direction).normalized
        let spec := max 0 (n.dot halfVector)
        let glossy := spec*spec*spec*spec*spec*spec*spec*spec
        let intensity := 0.22 + 0.70*diffuse
        (⟨intensity,glossy⟩ : Lighting)
      output := output.push sample
  return output

@[noinline] def recolor (samples : Array (Option Lighting)) (material : String) :
    Array (Option Nat) :=
  let base := CAD.materialColor material
  samples.map (fun s => s.map fun p =>
    CAD.packColor ((base.scale p.intensity).add (CAD.Point.mk 0.24 0.24 0.24 |>.scale p.glossy)))

def sameFloat (a b : Float) : Bool :=
  a.toBits == b.toBits || (a.isNaN && b.isNaN)

def sameHeight (a b : Option Float) : Bool :=
  match a,b with
  | none,none => true
  | some x,some y => sameFloat x y
  | _,_ => false

def sameGrid (a b : Array (Option Float)) : Bool :=
  a.size == b.size && (a.toList.zip b.toList).all (fun (x,y) => sameHeight x y)

def require (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

/-- Both ends of the interval depend on runtime IO. In particular a
pure thunk application must not float before the first clock read or its
result after the second clock read. Nanoseconds retain small cache hits. -/
@[noinline] def timed (f : Unit → α) : IO (α × Nat) := do
  let job ← IO.mkRef f
  let result ← IO.mkRef (none : Option α)
  let start ← IO.monoNanosNow
  let action ← job.get
  result.set (some (action ()))
  let stop ← IO.monoNanosNow
  let some value ← result.get | throw (IO.userError "Missing timed result")
  return (value, stop-start)


private def namedValue (doc : Document) (name : String) : IO Value := do
  let some (_,v) := CamExport.namedCell doc name | throw (IO.userError s!"Missing {name}")
  let some x := v.field? Kinds.value | throw (IO.userError s!"Missing value of {name}")
  return x

private def replacingValue (doc : Document) (name : String) (newValue : Value) : IO Document := do
  let some (id,v) := CamExport.namedCell doc name | throw (IO.userError s!"Missing {name}")
  let .record fields := v | throw (IO.userError "Not a wrapper")
  let changed := Value.ofKind Kinds.valueWrapper ((fields.toList.filter fun (k,_) =>
      k != Kinds.isa && k != Kinds.value) ++ [(Kinds.value,newValue)])
  return {doc with cells := doc.cells.insert id changed}

structure Input where
  field : Symbolic.Field
  size : Float
  radius : Float
  rows : List CAD.Row

unsafe def getInput (rt : Run.Runtime) (doc : Document) (size radius : Float) : IO Input := do
  let args ← ["size · mm", "chamfer · mm", "control point depth · mm"].mapM (namedValue doc)
  let field ← CamExport.eval rt doc "fidget cube" args Symbolic.Field (mkConst ``Symbolic.Field)
  require (decide ((← namedValue doc "size · mm") = Value.f64 size)) "size control"
  require (decide ((← namedValue doc "ball tool radius · mm") = Value.f64 radius)) "radius control"
  let answer ← CamExport.eval rt doc "knurling paths" [] CAD.PathAnswer (mkConst ``CAD.PathAnswer)
  let rows ← match answer with
    | .error e => throw (IO.userError e)
    | .ok rows => pure rows
  return ⟨field,size,radius,rows⟩

/-- Individual finite and boundary values supplement full packed pixel
comparisons; NaNs may only match NaN, never a finite approximation. -/
def checkDense (stock : CAD.SymmetricStock) (dense : DenseStock) : IO Unit := do
  let coords := [0,Float.ofBits 0x8000000000000000,stock.size/2,-stock.size/2,
    stock.size/2-0.001,-stock.size/2+0.001,stock.size,0/0,1/0,-1/0]
  for x in coords do
    for y in coords do
      for z in coords do
        require (sameFloat (stock.field x y z) (dense.field x y z)) "stock field parity"

def gridTrial (memo : BaseMemo) (a : Input) (n : Nat) :
    IO (Array (Option Float) × BaseMemo × Bool × Json) := do
  let (reference,oldMs) ← timed (fun _ => CAD.stockPreview a.field.run a.size a.radius a.rows n)
  let ((base,memo,hit),baseMs) ← timed (fun _ => memo.ask a.field a.size n)
  let (cut,stampMs) ← timed (fun _ => stampGrid base a.size a.radius a.rows n)
  require (oldMs > 100000 && stampMs > 100000 && (hit || baseMs > 100000)) "invalid stock grid timer"
  require (sameGrid reference cut) "exact stock grid parity"
  require (cut.size == n*n && cut.any Option.isSome) "stock grid empty"
  require ((stampGrid base a.size 0 a.rows n).isEmpty) "invalid radius bypassed"
  return (cut,memo,hit,Json.mkObj [("n",toJson n),("originalNs",toJson oldMs),
    ("baseNs",toJson baseMs),("baseHit",toJson hit),("stampNs",toJson stampMs)])

def stockRasterTrial (a : Input) (cut : Array (Option Float)) : IO (Array (Option Nat) × Json) := do
  let stock : CAD.SymmetricStock := ⟨a.size,64,cut⟩
  let (dense,prepMs) ← timed (fun _ => DenseStock.of stock)
  checkDense stock dense
  let (old,oldMs) ← timed (fun _ => CAD.render stock.field a.size "Aluminum 6061" 96)
  let (fast,newMs) ← timed (fun _ => CAD.render dense.field a.size "Aluminum 6061" 96)
  require (old == fast && old.size == 96*96 && old.any Option.isSome) "exact stock raster parity"
  let (light,lightMs) ← timed (fun _ => lightGrid dense.field a.size 96)
  let (al,shadeMs) ← timed (fun _ => recolor light "Aluminum 6061")
  require (al == old) "stock lighting factor parity"
  let (brass,recolorMs) ← timed (fun _ => recolor light "Brass C360")
  let (brassRef,brassMs) ← timed (fun _ => CAD.render stock.field a.size "Brass C360" 96)
  require (oldMs > 100000 && newMs > 100000 && lightMs > 100000 && brassMs > 100000) "invalid stock render timer"
  require (brass == brassRef && brass != old) "stock recolor parity"
  return (old,Json.mkObj [("oldRenderNs",toJson oldMs),("densePrepNs",toJson prepMs),
    ("denseRenderNs",toJson newMs),("lightingNs",toJson lightMs),("shadeNs",toJson shadeMs),
    ("brassRenderNs",toJson brassMs),("recolorNs",toJson recolorMs)])

def analyticTrial (a : Input) : IO Json := do
  let (old,oldMs) ← timed (fun _ => CAD.render a.field.run a.size "Aluminum 6061" 96)
  let (light,lightMs) ← timed (fun _ => lightGrid a.field.run a.size 96)
  let (al,shadeMs) ← timed (fun _ => recolor light "Aluminum 6061")
  require (old == al && old.size == 96*96 && old.any Option.isSome) "analytic lighting parity"
  let (brass,recolorMs) ← timed (fun _ => recolor light "Brass C360")
  let (brassRef,brassMs) ← timed (fun _ => CAD.render a.field.run a.size "Brass C360" 96)
  require (oldMs > 100000 && lightMs > 100000 && brassMs > 100000) "invalid analytic render timer"
  require (brass == brassRef && brass != old) "analytic recolor parity"
  return Json.mkObj [("originalNs",toJson oldMs),("lightingNs",toJson lightMs),
    ("shadeNs",toJson shadeMs),("brassOriginalNs",toJson brassMs),("recolorNs",toJson recolorMs)]

unsafe def run (rt : Run.Runtime) (doc : Document) : IO Json := do
  let density ← replacingValue doc "knurl density" (.u64 8)
  let groove ← replacingValue doc "groove depth · mm" (.f64 0.4)
  let bigger ← replacingValue doc "size · mm" (.f64 36)
  let a ← getInput rt doc 30 1.5
  let b ← getInput rt density 30 1.5
  let c ← getInput rt groove 30 1.5
  let d ← getInput rt bigger 36 1.5
  require (a.rows.length == 18 && b.rows.length == 30 && d.size == 36) "unexpected authored fixture"
  let mut memo : BaseMemo := {}
  let mut evidence : Array Json := #[]
  let mut defaultImage : Array (Option Nat) := #[]
  for (label,input,expectedHit) in [("default",a,false),("density8",b,true),
      ("groove",c,true),("size36",d,false),("undo",a,true)] do
    let (cut,m,hit64,grid64) ← gridTrial memo input 64
    let (_,m,hit36,grid36) ← gridTrial m input 36
    memo := m
    require (hit64 == expectedHit && hit36 == expectedHit) "incorrect base-grid reuse"
    let (image,render) ← stockRasterTrial input cut
    if label == "default" then defaultImage := image
    else if label == "undo" then require (image == defaultImage) "undo raster changed"
    else if label != "groove" then require (image != defaultImage) "actual changed stock did not change pixels"
    evidence := evidence.push (Json.mkObj [("case",toJson label),("grid64",grid64),
      ("grid36",grid36),("raster",render)])
  let analytic30 ← analyticTrial a
  let analytic36 ← analyticTrial d
  let plus := Float.ofBits 0
  let minus := Float.ofBits 0x8000000000000000
  require (decide (BaseKey.of a.field plus 64 ≠ BaseKey.of a.field minus 64)) "signed zero key"
  require (decide (BaseKey.of a.field a.size 64 ≠ BaseKey.of a.field a.size 36)) "resolution key"
  require (decide (BaseKey.of a.field a.size 64 ≠ BaseKey.of d.field a.size 64)) "graph key"
  return Json.mkObj [("verified",toJson true),("cases",toJson evidence),
    ("analytic30",analytic30),("analytic36",analytic36)]

end Progred.StockBench
