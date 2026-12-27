import Progred.Symbolic

/-! Independent experiment: specialize the exact reified Float expression
per checked vertical column. Not a signed-distance assumption, not f32, no
new samples or cutter safety claim. -/
namespace Progred.Symbolic

/-- Fold literal operations only, retaining the authored operation tree
and exact Float evaluation order otherwise. -/
def foldUnary (op : UOp) (e : Expr) : Expr :=
  match e with
  | .lit a => .lit (op.apply a)
  | _ => .unary op e

def foldBinary (op : BOp) (a b : Expr) : Expr :=
  match a,b with
  | .lit x,.lit y => .lit (op.apply x y)
  | _,_ => .binary op a b

theorem eval_foldUnary (op : UOp) (e : Expr) (x y z : Float) :
    (foldUnary op e).eval x y z = op.apply (e.eval x y z) := by
  cases e <;> rfl

theorem eval_foldBinary (op : BOp) (a b : Expr) (x y z : Float) :
    (foldBinary op a b).eval x y z = op.apply (a.eval x y z) (b.eval x y z) := by
  cases a <;> cases b <;> rfl

/-- Substitute any fixed coordinate by its exact Float value, then fold
constant subtrees. No reassociation, identities, approximate sign tests,
normalization, or alternative arithmetic. -/
def Expr.freezeCoords (fx fy fz : Option Float) : Expr → Expr
  | .x => match fx with | some v => .lit v | none => .x
  | .y => match fy with | some v => .lit v | none => .y
  | .z => match fz with | some v => .lit v | none => .z
  | .lit v => .lit v
  | .unary op e => foldUnary op (e.freezeCoords fx fy fz)
  | .binary op a b => foldBinary op (a.freezeCoords fx fy fz) (b.freezeCoords fx fy fz)

/-- Exact pure Lean semantic theorem. The substituted coordinates are the
given Float values; proof does not assert real arithmetic or native FFI. -/
theorem Expr.freezeCoords_correct (e : Expr) (fx fy fz : Option Float)
    (x y z : Float) :
    (e.freezeCoords fx fy fz).eval x y z =
      e.eval (fx.getD x) (fy.getD y) (fz.getD z) := by
  induction e with
  | x => cases fx <;> rfl
  | y => cases fy <;> rfl
  | z => cases fz <;> rfl
  | lit v => rfl
  | unary op e ih =>
    simp only [Expr.freezeCoords, eval_foldUnary, Expr.eval, ih]
  | binary op a b iha ihb =>
    simp only [Expr.freezeCoords, eval_foldBinary, Expr.eval, iha, ihb]

/-- Fixed coordinates in world coordinates. The exact indexed mapping
is still CAD.Face.point, not a new rotation formula. -/
structure FixedCoords where
  x : Option Float
  y : Option Float
  z : Option Float

def FixedCoords.atFace (face : CAD.Face) (p : CAD.Point) : FixedCoords :=
  match face with
  | .top | .bottom => ⟨some p.x, some p.y, none⟩
  | .right | .left => ⟨none, some p.y, some p.z⟩
  | .front | .back => ⟨some p.x, none, some p.z⟩

/-- Check actual sample Float bits, not approximate equality or numeric
Float == (which collapses signed zero and rejects equal NaNs).
The pure theorem above handles substitution itself; this runtime guard
ensures the substituted world values equal this actual sample's bit patterns.
If they do not match we execute the original exact reference closure. -/
def FixedCoords.matches (p : FixedCoords) (v : CAD.Point) : Bool :=
  let same := fun (fixed : Option Float) (actual : Float) =>
    match fixed with
    | none => true
    | some value => value.toBits == actual.toBits
  same p.x v.x && same p.y v.y && same p.z v.z

/-- Concrete per-column result, not a function-returning definition (which
can be eta-expanded into rebuilding the entire specialization every sample). -/
structure ColumnKernel where
  face : CAD.Face
  fixed : FixedCoords
  original : CAD.Field
  specialized : CAD.Field

/-- Use the very same first vertical-ray sample point and indexed
Face.point transform as CAD.traceChecked. Never replace zero multiplication
or addition by a constant in the checked sampler. -/
@[noinline] def makeColumn (f : Field) (face : CAD.Face) (x y extent : Float) : ColumnKernel :=
  let samplePoint := (CAD.Point.mk x y 0).add ((CAD.Point.mk 0 0 1).scale extent)
  let fixed := FixedCoords.atFace face (face.point samplePoint)
  let e := f.expression.freezeCoords fixed.x fixed.y fixed.z
  let interpreted := e.interpret
  ⟨face,fixed,f.run,interpreted.run⟩

@[noinline] def ColumnKernel.field (k : ColumnKernel) (x y z : Float) : Float :=
  let p := k.face.point ⟨x,y,z⟩
  if k.fixed.matches p then k.specialized.at p
  else k.original.at p

/-- Same original checked trace, sample arithmetic, finite checks, 96 coarse
samples and ten-step bracket refinement. A different representation of
the pure field is the only variable. -/
def traceColumnChecked (f : Field) (face : CAD.Face) (extent x y : Float)
    (steps : Nat := 96) : Except String (Option CAD.RayEntry) :=
  if steps == 0 || !(extent > 0) || !CAD.finite extent then
    CAD.traceChecked (face.field f.run) ⟨x,y,0⟩ ⟨0,0,1⟩ extent steps
  else
    let k := makeColumn f face x y extent
    CAD.traceChecked k.field ⟨x,y,0⟩ ⟨0,0,1⟩ extent steps

/-- Only the per-column evaluator differs; the stock lattice, target window,
outside bracket and error behavior share the original checked implementation. -/
def sampleGridFrozen (f : Field) (s : CAD.Setup) (face : CAD.Face) :
    Except String CAD.HeightGrid :=
  CAD.sampleGridWith (fun extent x y => traceColumnChecked f face extent x y 96) s

theorem Expr.freezeInterpret_correct (e : Expr) (fx fy fz : Option Float)
    (x y z : Float) :
    ((e.freezeCoords fx fy fz).interpret).run x y z =
      e.eval (fx.getD x) (fy.getD y) (fz.getD z) :=
  Eq.trans (((e.freezeCoords fx fy fz).interpret).correct x y z)
    (e.freezeCoords_correct fx fy fz x y z)

#print axioms Expr.freezeCoords_correct
#print axioms Expr.freezeInterpret_correct

end Progred.Symbolic
