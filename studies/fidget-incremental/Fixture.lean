import Progred.CamExport
open Progred Lean

/-! Genuine editable fixture export. No duplicate model, no machine I/O.
FIELD1 bits and Float64 reference are emitted by the actual typed GID
functions. The native/wasm Rust study only reads these values. -/

private def require (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def replaceValue (doc : Document) (name : String) (newValue : Value) : IO Document := do
  let some (id,v) := CamExport.namedCell doc name
    | throw (IO.userError s!"Missing {name}")
  let .record fields := v | throw (IO.userError "Not a control wrapper")
  return {doc with cells := doc.cells.insert id (Value.ofKind Kinds.valueWrapper
    ((fields.toList.filter fun (k,_) => k != Kinds.isa && k != Kinds.value) ++ [(Kinds.value,newValue)]))}

private unsafe def emitCase (rt : Run.Runtime) (family name : String)
    (doc : Document) : IO String := do
  let t ← IO.monoMsNow
  let previewName := if family == "cube" then "analytic field view" else "analytic preview"
  let req ← CamExport.eval rt doc previewName [] Prelude.AnalyticFieldRequest
    (mkConst ``Prelude.AnalyticFieldRequest)
  require (req.resolution == 512 && req.size > 0) s!"Invalid preview {family}/{name}"
  let graph := Symbolic.exportExpr req.field.expression
  let elapsed := (← IO.monoMsNow) - t
  let rows ← if family == "cube" then do
    let answer ← CamExport.eval rt doc "knurling paths" [] CAD.PathAnswer (mkConst ``CAD.PathAnswer)
    match answer with
    | .ok rs => pure rs.length
    | .error e => throw (IO.userError e)
  else pure 0
  let mut lines : Array String := #[]
  for i in [:17] do
    for j in [:17] do
      for k in [:17] do
        -- All coordinates exactly representable in Float32 as well as Float64.
        let x := (i.toFloat - 8) * 2.5
        let y := (j.toFloat - 8) * 2.5
        let z := (k.toFloat - 8) * 2.5
        let v := req.field.run x y z
        require (CAD.finite v) s!"Nonfinite reference {family}/{name}"
        lines := lines.push s!"{x} {y} {z} {v.toBits.toNat}"
  let scale := (req.size * 0.8).toBits.toNat
  let rgb := CAD.packColor (CAD.materialColor req.material)
  IO.eprintln s!"GID {family}/{name} typed+reify {elapsed}ms, paths={rows}"
  -- exportExpr already ends in newline.
  return s!"CASE {family} {name} {scale} {rgb} {rows} {elapsed}\n" ++ graph ++
    "SAMPLES\n" ++ String.intercalate "\n" lines.toList ++ "\nEND\n"

unsafe def main (args : List String) : IO Unit := do
  let out : System.FilePath := args.head?.getD "fidget-fixture.txt"
  let rt ← Run.Runtime.load
  let cube ← CamExport.readDoc "examples/fidget-cube.gid"
  let bigger ← replaceValue cube "size · mm" (.f64 36)
  let chamfer ← replaceValue cube "chamfer · mm" (.f64 4)
  let density ← replaceValue cube "knurl density" (.u64 8)
  let brass ← replaceValue density "material" (.text "Brass C360")
  let depth ← replaceValue cube "control point depth · mm" (.f64 10)
  let orb ← CamExport.readDoc "examples/woven-orb.gid"
  let frequency ← replaceValue orb "frequency · rad/mm" (.f64 0.72)
  let threshold ← replaceValue orb "sheet threshold" (.f64 0.22)
  let orbBrass ← replaceValue orb "material" (.text "Brass C360")
  let orbSize ← replaceValue orb "diameter · mm" (.f64 32)
  let mut output := "STUDY1\n"
  for (name,d) in [("base",cube),("size36",bigger),("revert",cube),
      ("chamfer4",chamfer),("revert2",cube),("density8",density),
      ("brass",brass),("depth10",depth),("revert3",cube)] do
    output := output ++ (← emitCase rt "cube" name d)
  for (name,d) in [("base",orb),("frequency072",frequency),("revert",orb),
      ("threshold022",threshold),("revert2",orb),("brass",orbBrass),
      ("size32",orbSize),("revert3",orb)] do
    output := output ++ (← emitCase rt "orb" name d)
  IO.FS.writeFile out output
