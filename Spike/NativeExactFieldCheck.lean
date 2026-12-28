import Progred.NativeExactField
import Progred.CamExport
import Progred.Outside

/-! Native exact scalar parity; all samples compare actual Float bits.
The reference is the authored interpreted closure, not a separate shape.
Sampled CAM grids and plans use the existing Lean assembly and checks. -/
namespace Progred.NativeExactFieldCheck
open Progred Lean

def check (ok : Bool) (why : String) : IO Unit :=
  unless ok do throw (IO.userError why)

def prepared (f : Symbolic.Field) : IO CAD.Field := do
  let some run ← NativeExactField.prepare f | throw (IO.userError "Actual finite FIELD1 field was unsupported")
  return run

def points (f : Symbolic.Field) (run : CAD.Field) : IO Unit := do
  let plus := Float.ofBits 0
  let minus := Float.ofBits 0x8000000000000000
  let values := [plus,minus,1,-1,1.25,-0.13,33.7,-48.2]
  for x in values do
    for y in values do
      for z in values do
        check ((run x y z).toBits == (f.run x y z).toBits) "Raw finite point/zero bits differ"

def edges : IO Unit := do
  let plus := Float.ofBits 0
  let minus := Float.ofBits 0x8000000000000000
  for f in [
      Symbolic.reify (fun x y z => min (x*y) (z+0)),
      Symbolic.reify (fun x y z => max (x*y) (z+0)),
      Symbolic.reify (fun _ _ _ => min (.lit plus : Symbolic.Expr) (.lit minus)),
      Symbolic.reify (fun _ _ _ => max (.lit plus : Symbolic.Expr) (.lit minus)),
      Symbolic.reify (fun x y z => Symbolic.Expr.unary .abs (x-y) + Symbolic.Expr.unary .square (-z)),
      Symbolic.reify (fun x y z => min (x/y) z),
      Symbolic.reify (fun x y z => max (x*y) z),
      Symbolic.reify (fun x y z => Symbolic.Expr.unary .cos (x*y-z))] do
    let run ← prepared f
    points f run
    for x in [0,1,-1,1.0e308, (-1.0)/0.0,0.0/0.0] do
      for y in [0,1,1.0e308] do
        check ((run x y minus).toBits == (f.run x y minus).toBits) "Nonfinite input/intermediate did not execute original semantics"
  let cos := Symbolic.reify (fun x _ _ => Symbolic.Expr.unary .cos x)
  let run ← prepared cos
  let mut bits : UInt64 := 0x43e8fa90abcd3211
  for i in [:16384] do
    -- Sample raw binary64 inputs across exponents, including subnormal
    -- and very large values. Both call the same platform cosine function.
    bits := bits*6364136223846793005+1442695040888963407
    let x := Float.ofBits bits
    check ((run x 0 0).toBits == (cos.run x 0 0).toBits)
      s!"Native cosine raw bits differ at sample {i}"
  for x in [plus,minus,1.0e308,-1.0e308,3.141592653589793,Float.ofBits 1,(-1.0)/0.0,0.0/0.0] do
    check ((run x 0 0).toBits == (cos.run x 0 0).toBits) "Cosine edge semantics differ"
  let inf := Symbolic.reify (fun _ _ _ => .lit (1/0))
  check ((← NativeExactField.prepare inf).isNone) "Nonfinite graph must fall back"
  IO.println "Exact F64 operator/signed-zero/nonfinite fallback bits and 16384 raw cosine inputs verified"

private opaque ProbeTapePointed : NonemptyType
private def ProbeTape := ProbeTapePointed.type
@[extern "progred_exact_field_compile"]
private opaque compileRaw (s : @& String) : IO ProbeTape

def malformed : IO Unit := do
  for graph in ["", "FIELD1\ncoord 3\nroot 0\n", "FIELD1\nadd 0 0\nroot 0\n",
      "FIELD1\nconst 18446744073709551616\nroot 0\n",
      "FIELD1\ncoord 0\n", "FIELD1\ncoord 0\nroot 1\n",
      "FIELD1\ncoord 0\nroot 0\nroot 0\n",
      "FIELD1\ncoord 0\nroot 0\nextra", "FIELD1\ncoord  0\nroot 0\n",
      "FIELD1\ncoord 0\n\x00root 0\n",
      "FIELD1\nconst 9218868437227405312\nroot 0\n",
      "FIELD1\ncoord 0\ncos 1\nroot 1\n",
      "FIELD1\n" ++ String.intercalate "" (List.replicate 1025 "coord 0\n") ++ "root 0\n",
      String.ofList (List.replicate 65537 'x')] do
    let accepted ← try let _ ← compileRaw graph; pure true catch _ => pure false
    check (!accepted) "Malformed or unsupported FIELD1 reached sampler"
  let _ ← compileRaw "FIELD1\ncoord 0\nroot 0\n"
  IO.println "Exact native FIELD1 malformed, bounds, unsupported guards checked"

def sameGrid (a b : CAD.HeightGrid) : Bool :=
  a.extent.toBits == b.extent.toBits && a.spacing.toBits == b.spacing.toBits &&
    a.intervals == b.intervals &&
    a.heights.map (Option.map Float.toBits) == b.heights.map (Option.map Float.toBits)

def pointBits (p : CAD.Point) := (p.x.toBits,p.y.toBits,p.z.toBits)

def samePlan (a b : CAD.Plan) : Bool :=
  a.safeZ.toBits == b.safeZ.toBits && a.stockTop.toBits == b.stockTop.toBits &&
    a.spacing.toBits == b.spacing.toBits && a.levels == b.levels &&
    a.rows.map (List.map pointBits) == b.rows.map (List.map pointBits)

def ok {α : Type} : Except String α → IO α
  | .ok a => pure a
  | .error why => throw (IO.userError why)

def replaceSize (doc : Document) : IO Document := do
  let some (id,v) := CamExport.namedCell doc "size · mm" | throw (IO.userError "Missing size")
  let .record fields := v | throw (IO.userError "Missing record")
  let next := Value.ofKind Kinds.valueWrapper
    ((fields.toList.filter fun (k,_) => k != Kinds.isa && k != Kinds.value) ++ [(Kinds.value,.f64 36)])
  return {doc with cells := doc.cells.insert id next}

unsafe def authored (rt : Run.Runtime) (doc : Document) (allFaces : Bool) : IO Unit := do
  let r ← CamExport.eval rt doc "analytic field view" [] Prelude.AnalyticFieldRequest
    (mkConst ``Prelude.AnalyticFieldRequest)
  let t ← IO.monoNanosNow
  let native ← prepared r.field
  let setupUs := ((← IO.monoNanosNow)-t)/1000
  points r.field native
  let mut a : UInt64 := 0
  let mut b : UInt64 := 0
  let t ← IO.monoNanosNow
  for j in [:96] do
    for i in [:96] do a := a ^^^ (r.field.run (i.toFloat-48) (j.toFloat-48) 2).toBits
  let refUs := ((← IO.monoNanosNow)-t)/1000
  let t ← IO.monoNanosNow
  for j in [:96] do
    for i in [:96] do b := b ^^^ (native (i.toFloat-48) (j.toFloat-48) 2).toBits
  let evalUs := ((← IO.monoNanosNow)-t)/1000
  check (a == b) "Point evaluation checksum mismatch"
  for j in [:96] do
    for i in [:96] do
      check ((r.field.run (i.toFloat-48) (j.toFloat-48) 2).toBits ==
        (native (i.toFloat-48) (j.toFloat-48) 2).toBits) "Actual grid raw point mismatch"
  let ref := Prelude.implicitRGBA r.field.run r.size r.material (min r.resolution 96)
  let fast := Prelude.implicitRGBA native r.size r.material (min r.resolution 96)
  check (decide (ref = fast) && ref.isSome) "Actual rendered RGBA differed"
  IO.println s!"Exact analytic RGBA size={r.size}; compile={setupUs}us point reference={refUs}us native={evalUs}us"
  let .machining cam ← CamExport.eval rt doc "CAM preview" [] Prelude.LayerOutput
    (mkConst ``Prelude.LayerOutput) | throw (IO.userError "Missing CAM request")
  let native ← prepared cam.field
  points cam.field native
  for faceNo in [:if allFaces then 6 else 1] do
    let some face := CAD.Face.ofNat? faceNo | throw (IO.userError "Invalid test face")
    let t ← IO.monoMsNow
    let ref ← ok (Symbolic.sampleGridFrozen cam.field cam.setup face)
    let refMs := (← IO.monoMsNow)-t
    let t ← IO.monoMsNow
    let got ← ok (CAD.sampleGrid (face.field native) cam.setup)
    let gotMs := (← IO.monoMsNow)-t
    check (sameGrid ref got) "Actual typed CAM raw grid bits differed"
    let p ← ok (CAD.planFromGrid (.ok ref) cam.setup)
    let q ← ok (CAD.planFromGrid (.ok got) cam.setup)
    check (samePlan p q) "Actual typed path bits differed"
    let review ← CamExport.eval rt doc "machining program" [.u64 faceNo.toUInt64]
      CAD.ProgramResult (mkConst ``CAD.ProgramResult)
    let review ← ok review
    check (← ok (CAD.sampledPlanGcodeParity review q)) "Reviewed G-code changed"
    IO.println s!"Exact native CAM size={r.size} face={faceNo} grid reference={refMs}ms native={gotMs}ms"
unsafe def staleBoundary (rt : Run.Runtime) (doc : Document) : IO Unit := do
  let .machining r ← CamExport.eval rt doc "CAM preview" [] Prelude.LayerOutput
    (mkConst ``Prelude.LayerOutput) | throw (IO.userError "Missing CAM")
  let empty : Outside.MachiningMemo := {}
  let canceled ← empty.askNative r (pure false)
  check canceled.isNone "Obsolete CAM miss began work"
  let polls ← IO.mkRef 0
  let delayed := do
    let n ← polls.get
    polls.set (n+1)
    return n < 2
  let canceled ← empty.askNative r delayed
  check (canceled.isNone && (← polls.get) == 3) "CAM computation completed but obsolete result escaped"
  let some (_,memo) ← empty.askNative r (pure true) | throw (IO.userError "Current CAM canceled")
  let cache ← IO.mkRef ({machining := memo} : Outside.Projections)
  let expr ← ok (CamExport.namedCall doc "CAM preview" [])
  let q ← match Skinny.layer doc Builtin.library expr with
    | .ok (cs,t) => pure (⟨cs,t⟩ : Evaluation.Request)
    | .error e => throw (IO.userError e.message)
  let active ← Std.Mutex.new 2
  let late : NativeField.Progress := ⟨1,pure true,fun _ _ _ => pure ()⟩
  let stale ← Outside.runLayerMaybeProgress rt cache q (some late) (some active)
  let got := (← cache.get).machining
  check (stale.isNone && got.hits == memo.hits && got.misses == memo.misses &&
    decide (got.entries = memo.entries)) "Generation lock failed to exclude stale CAM cache hit"
  IO.println "Native exact CAM cancel-before, cancel-after and actual owner lock guards verified"

end Progred.NativeExactFieldCheck

unsafe def main : IO Unit := do
  Progred.NativeExactFieldCheck.edges
  Progred.NativeExactFieldCheck.malformed
  let rt ← Progred.Run.Runtime.load
  let doc ← Progred.CamExport.readDoc "examples/fidget-cube.gid"
  Progred.NativeExactFieldCheck.authored rt doc true
  Progred.NativeExactFieldCheck.staleBoundary rt doc
  Progred.NativeExactFieldCheck.authored rt (← Progred.NativeExactFieldCheck.replaceSize doc) false
  IO.println "NATIVE EXACT FIELD raw bits, full pixels, checked grids/plans/review verified"

