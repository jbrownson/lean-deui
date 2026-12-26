import Progred.CamExport
open Progred Lean

def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

def replace (doc : Document) (name : String) (newValue : Value) : IO Document := do
  let some (id,v) := CamExport.namedCell doc name | throw (IO.userError s!"Missing {name}")
  let .record fields := v | throw (IO.userError "Not a control")
  return {doc with cells := doc.cells.insert id (Value.ofKind Kinds.valueWrapper
    ((fields.toList.filter fun (k,_) => k != Kinds.isa && k != Kinds.value) ++ [(Kinds.value,newValue)]))}

unsafe def field (rt : Run.Runtime) (doc : Document) : IO Symbolic.Field := do
  let args ← ["diameter · mm","frequency · rad/mm","sheet threshold"].mapM fun name => do
    let some (_,v) := CamExport.namedCell doc name | throw (IO.userError s!"Missing {name}")
    let some a := v.field? Kinds.value | throw (IO.userError "Not a control")
    pure a
  CamExport.eval rt doc "woven orb" args Symbolic.Field (mkConst ``Symbolic.Field)

unsafe def preview (rt : Run.Runtime) (doc : Document) : IO Prelude.AnalyticFieldRequest :=
  CamExport.eval rt doc "analytic preview" [] Prelude.AnalyticFieldRequest (mkConst ``Prelude.AnalyticFieldRequest)

unsafe def main (args : List String) : IO Unit := do
  let input := args.head?.getD "examples/woven-orb.gid"
  let rt ← Run.Runtime.load
  let doc ← CamExport.readDoc input
  let f ← field rt doc
  let req ← preview rt doc
  check (req.size == 28 && req.material == "Aluminum 6061" && req.resolution == 512) "Default request"
  check (f.run 0 0 0 < 0 && f.run 15 0 0 > 0) "Origin and spherical bound"
  let denser ← replace doc "frequency · rad/mm" (.f64 0.72)
  let f2 ← field rt denser
  let r2 ← preview rt denser
  check (f.run 1 2 3 != f2.run 1 2 3) "Frequency must change actual field"
  let larger ← replace doc "diameter · mm" (.f64 32)
  let f3 ← field rt larger
  check (f.run 15 0 0 != f3.run 15 0 0) "Diameter must change actual field"
  let brass ← replace doc "material" (.text "Brass C360")
  let r4 ← preview rt brass
  check (r4.material == "Brass C360" && r4.field.run 1 2 3 == f.run 1 2 3) "Material independent of field"
  let invalid ← replace doc "frequency · rad/mm" (.f64 0)
  let r5 ← preview rt invalid
  check (r5.resolution == 0) "Invalid controls rejected at preview"
  check (Symbolic.exportExpr req.field.expression != Symbolic.exportExpr r2.field.expression)
    "Frequency must change the exported symbolic graph"
  check (Symbolic.exportExpr req.field.expression == Symbolic.exportExpr r4.field.expression)
    "Material must leave the symbolic graph intact"
  let round ← GidText.parse (GidText.write doc Builtin.library)
  check (match round with | .ok d => doc.root == d.root && doc.cells.toList == d.cells.toList | _ => false) "Graph roundtrip"
  IO.println "Actual GID: default typed analytic request; size/frequency change actual field, material does not; invalid resolution gated; graph roundtrip passed."
