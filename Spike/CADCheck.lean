import Progred.CamExport
import Progred.Outside

/-! Run real Skinny expressions from the editable fixture. Geometry is not
recreated from a second hardcoded model: these checks evaluate the document
functions, then exercise the shared CAM and preview consumers. -/

open Progred Lean

def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

def near (a b : Float) (tol : Float := 0.0001) : Bool :=
  (a-b).abs < tol

def namedValue (doc : Document) (name : String) : IO Value := do
  let some (_, v) := CamExport.namedCell doc name | throw (IO.userError s!"Missing {name}")
  let some x := v.field? Kinds.value | throw (IO.userError s!"Missing value of {name}")
  return x

def replacingValue (doc : Document) (name : String) (newValue : Value) : IO Document := do
  let some (id,v) := CamExport.namedCell doc name | throw (IO.userError s!"Missing {name}")
  let .record fields := v | throw (IO.userError "Not a wrapper")
  let changed := Value.ofKind Kinds.valueWrapper ((fields.toList.filter fun (k,_) => k != Kinds.isa && k != Kinds.value) ++ [(Kinds.value,newValue)])
  return {doc with cells := doc.cells.insert id changed}

unsafe def evalField (rt : Run.Runtime) (doc : Document) : IO CAD.Field := do
  let args ← ["size · mm", "chamfer · mm", "control point depth · mm"].mapM (namedValue doc)
  if (CamExport.namedCell doc "analytic field view").isSome then
    let f ← CamExport.eval rt doc "fidget cube" args Symbolic.Field (mkConst ``Symbolic.Field)
    return f.run
  else CamExport.eval rt doc "fidget cube" args CAD.Field (mkConst ``CAD.Field)

abbrev PathAnswer := Except String (List CAD.Row)

/-- The request identity is the exact syntax closure used by the
incremental evaluator. Analytic geometry must not depend on cutter-only
parameters, otherwise a density scrub needlessly renders the base. -/
def analyticRequest (doc : Document) : IO Evaluation.Request := do
  let call ← match CamExport.namedCall doc "analytic field view" [] with
    | .ok x => pure x | .error e => throw (IO.userError e)
  match Skinny.layer doc Builtin.library call with
  | .ok (commands,term) => return ⟨commands,term⟩
  | .error e => throw (IO.userError e.message)

unsafe def evalPaths (rt : Run.Runtime) (doc : Document) : IO (List CAD.Row) := do
  let type := mkConst ``CAD.PathAnswer
  let answer ← CamExport.eval rt doc "knurling paths" [] PathAnswer type
  match answer with
  | .ok rows => return rows
  | .error msg => throw (IO.userError msg)

unsafe def main (args : List String) : IO UInt32 := do
  let path := args.head?.getD "examples/fidget-cube.gid"
  let doc ← CamExport.readDoc path
  let rt ← Run.Runtime.load
  let field ← evalField rt doc
  check (near (field 0 0 12) 0) "Quadratic face centre must be control depth/4 inward"
  check (near (field 13.5 13.5 0) 0) "Chamfer boundary"
  check (near (field 13.5 13.5 13.5) 0) "Three chamfers meet at expected corner"
  check (field 0 0 0 < 0 && field 0 0 16 > 0) "Inside and outside"
  for p in ([⟨1,2,11⟩, ⟨5,9,10⟩, ⟨13,8,12⟩] : List CAD.Point) do
    check (near (field p.x p.y p.z) (field (-p.z) p.x (-p.y))) "Signed permutation symmetry"
  let larger ← replacingValue doc "size · mm" (Value.f64 36)
  let f2 ← evalField rt larger
  check (near (f2 0 0 15) 0) "Changing the document dimension changes the actual field"
  let rows ← evalPaths rt doc
  check (rows.length == 18 && rows.all (·.length == 73)) "Two families with 2n−1 interior passes"
  let surfaceArgs ← ["size · mm", "chamfer · mm", "control point depth · mm"].mapM (namedValue doc)
  let surface ← CamExport.eval rt doc "top face" surfaceArgs CAD.Surface (mkConst ``CAD.Surface)
  let normal ← CamExport.eval rt doc "surface normal" surfaceArgs CAD.Surface (mkConst ``CAD.Surface)
  let referencePaths ← match CAD.crosshatch surface normal 5 72 1.5 0.35 with
    | .ok rs => pure rs
    | .error e => throw (IO.userError e)
  let samePoint (a b : CAD.Point) := near a.x b.x 1e-10 && near a.y b.y 1e-10 && near a.z b.z 1e-10
  check (referencePaths.length == rows.length && (rows.zip referencePaths).all (fun (xs,ys) =>
    xs.length == ys.length && (xs.zip ys).all (fun (a,b) => samePoint a b)))
    "Authored path strategy diverges from the equivalent independent reference"
  let sparse ← replacingValue doc "samples per pass" (Value.u64 9)
  let sparseRows ← evalPaths rt sparse
  check (sparseRows.length == 18 && sparseRows.all (·.length == 10))
    "Editing sampling changes points in every path without changing density"
  let turnedOff ← replacingValue doc "knurl density" (Value.u64 0)
  check (← evalPaths rt turnedOff).isEmpty "Zero density should emit no paths"
  let badlySampled ← replacingValue doc "samples per pass" (Value.u64 0)
  let badPaths ← CamExport.eval rt badlySampled "knurling paths" [] CAD.PathAnswer (mkConst ``CAD.PathAnswer)
  check (match badPaths with | .error _ => true | .ok _ => false) "Zero sampling must be rejected"
  let denser ← replacingValue doc "knurl density" (Value.u64 8)
  let denseRows ← evalPaths rt denser
  check (denseRows.length == 30 && denseRows.all (·.length == 73)) "Changing density changes machining passes"
  let material ← replacingValue doc "material" (Value.text "Brass C360")
  if (CamExport.namedCell doc "analytic field view").isSome then
    let original ← analyticRequest doc
    check (decide (original = (← analyticRequest denser)))
      "Changing knurl density must not invalidate the analytic field request"
    check (decide (original ≠ (← analyticRequest larger)))
      "Changing size must invalidate the analytic field request"
    check (decide (original ≠ (← analyticRequest material)))
      "Changing material must invalidate the analytic display request"
    IO.println "Analytic field request independent of machining density; size and material changes invalidate it."
  let materialRows ← evalPaths rt material
  check (rows == materialRows) "A display material cannot silently change cut coordinates"
  -- Check footprint-accelerated continuous swept heights against an all-segments reference.
  let n := 20
  let mut compared := 0
  for family in [rows,denseRows] do
    let stock := CAD.stockPreview field 30 1.5 family n
    let segments := (CAD.pathSegments family).toArray
    for j in [:n] do
      for i in [:n] do
        let x := -15+(i.toFloat+0.5)*30/n.toFloat
        let y := -15+(j.toFloat+0.5)*30/n.toFloat
        let reference := (CAD.surfaceHeight field (30*0.51) x y 24).map fun h =>
          CAD.stockHeight h 1.5 x y segments
        let actual := (stock[j*n+i]?).join
        check (match actual,reference with
          | some a,some b => near a b 0.000001
          | none,none => true | _,_ => false) "Sampled continuous sweep differs from all-segments minimum"
        compared := compared+1
  IO.println s!"Field, six-face symmetry, dimensions, material independence, authored/reference path parity, sample edits, 18→30 paths and {compared} stock samples checked."
  let result ← CamExport.eval rt doc "machining program" [Value.u64 0]
    CAD.ProgramResult (mkConst ``CAD.ProgramResult)
  let program ← match result with
    | .ok p => pure p
    | .error e => throw (IO.userError e)
  check (program.face == .top) "Typed program returns the requested face"
  let code := program.gcode
  check (code.startsWith "(PROGRED - SAMPLED CAM" && (code.splitOn "DIAGONAL KNURL").length == 2)
    "G-code preview lacks expected operation"
  let lines := code.splitOn "\n"
  check (lines.all fun s => !(s.contains "NaN") && !(s.contains "Inf")) "Nonfinite export"
  let round ← GidText.parse (GidText.write doc Builtin.library)
  check (match round with | .ok d => doc.root == d.root && doc.cells.toList == d.cells.toList | _ => false)
    "GID graph roundtrip failed"
  IO.println s!"{lines.length} G-code lines; graph roundtrip passed."
  if args.contains "bench" then
    let start ← IO.monoMsNow
    let heights := CAD.stockPreview field 30 1.5 rows 40
    IO.println s!"DIRECT stock: {heights.size} pixels in {(← IO.monoMsNow)-start}ms"
    let start ← IO.monoMsNow
    let stock := CAD.symmetricStock field 30 1.5 rows 40
    let pixels := CAD.render stock.field 30 "Aluminum 6061" 48
    IO.println s!"DIRECT render: {pixels.size} pixels in {(← IO.monoMsNow)-start}ms"
    let start ← IO.monoMsNow
    let shapes := Prelude.knurledStockPreview field 30 1.5 "Aluminum 6061" (.ok rows) 48
    IO.println s!"DIRECT preview 48: {shapes.length} graphic in {(← IO.monoMsNow)-start}ms"
    let start ← IO.monoMsNow
    let high := Prelude.knurledStockPreview field 30 1.5 "Aluminum 6061" (.ok rows) 96
    IO.println s!"DIRECT preview 96: {high.length} graphic in {(← IO.monoMsNow)-start}ms"
  if args.contains "preview" then
    let m : Model := {doc}
    let jobs := Outside.jobs m
    for job in jobs do
      match job with
      | .layer _ request =>
        let start ← IO.monoMsNow
        match Skinny.layer doc Builtin.library request.expression with
        | .error e => throw (IO.userError e.message)
        | .ok (commands,term) =>
          match ← Outside.runLayer rt ⟨commands,term⟩ with
          | .error ps => throw (IO.userError (String.intercalate "\n" (ps.map (·.message))))
          | .ok graphics =>
            let images := graphics.filterMap fun
              | .raster _ _ _ _ image _ => some s!"{image.columns}×{image.rows}"
              | _ => none
            IO.println s!"Layer: {graphics.length} graphics in {(← IO.monoMsNow)-start} ms; raster sizes: {images}"
      | .function .. => pure ()
  return 0
