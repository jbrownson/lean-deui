import Progred.Symbolic

/-! Exact native binary64 field evaluator for preview effects. It does not
make a proof claim about C. The original reified Field and its correctness
law remain intact; the same Lean ray/normal/grid/planner consume the chosen
callback. Unsupported expressions or nonfinite intermediate values use the
original callback, never a substituted surface. -/
namespace Progred.NativeExactField
open Progred

private opaque TapePointed : NonemptyType
private def Tape := TapePointed.type

@[extern "progred_exact_field_compile"]
private opaque compileTape (graph : @& String) : IO Tape

@[extern "progred_exact_field_sample"]
private opaque sampleTape (tape : @& Tape) (x y z : Float) : Float

/-- The private native handle is immutable and sampled with local scratch.
The exact type of the authored expression and its proof are not changed.
The switch is also useful for independent reference measurements. -/
def prepare (f : Symbolic.Field) : IO (Option CAD.Field) := do
  if (← IO.getEnv "PROGRED_DISABLE_EXACT_FIELD") == some "1" then return none
  try
    let tape ← compileTape (Symbolic.exportExpr f.expression)
    return some fun x y z =>
      let v := sampleTape tape x y z
      if CAD.finite v then v else f.run x y z
  catch _ => return none

end Progred.NativeExactField

