import Progred.CAD
import Std.Data.HashMap

/-! A pure symbolic scalar algebra for implicit fields. The field is authored
with ordinary functions; symbolic X/Y/Z inputs reify it once. The interpreted
closure is derived from the same expression with a kernel-checked law; native
Fidget compilation and rasterization live outside this module. -/
namespace Progred.Symbolic

inductive UOp where
  | abs | cos | neg | square
  deriving Repr, BEq, Hashable
inductive BOp where
  | add | sub | mul | div | min | max
  deriving Repr, BEq, Hashable

def UOp.name : UOp → String
  | .abs => "abs" | .cos => "cos" | .neg => "neg" | .square => "square"
def BOp.name : BOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div"
  | .min => "min" | .max => "max"

def UOp.apply : UOp → Float → Float
  | .abs, x => Float.abs x
  | .cos, x => Float.cos x
  | .neg, x => -x
  | .square, x => x * x

def BOp.apply : BOp → Float → Float → Float
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => x / y
  | .min, x, y => Min.min x y
  | .max, x, y => Max.max x y

inductive Expr where
  | x | y | z
  | lit (value : Float)
  | unary (op : UOp) (arg : Expr)
  | binary (op : BOp) (left right : Expr)

def Expr.eval (x y z : Float) : Expr → Float
  | .x => x | .y => y | .z => z
  | .lit n => n
  | .unary op arg => op.apply (arg.eval x y z)
  | .binary op l r => op.apply (l.eval x y z) (r.eval x y z)


instance : Inhabited Expr := ⟨.lit 0⟩
instance : Coe Float Expr := ⟨Expr.lit⟩
instance : OfNat Expr n := ⟨.lit n.toFloat⟩
instance : Add Expr := ⟨Expr.binary .add⟩
instance : Sub Expr := ⟨Expr.binary .sub⟩
instance : Mul Expr := ⟨Expr.binary .mul⟩
instance : Div Expr := ⟨Expr.binary .div⟩
instance : Neg Expr := ⟨Expr.unary .neg⟩
instance : Max Expr := ⟨Expr.binary .max⟩
instance : Min Expr := ⟨Expr.binary .min⟩
instance : HAdd Expr Float Expr := ⟨fun a b => .binary .add a (.lit b)⟩
instance : HAdd Float Expr Expr := ⟨fun a b => .binary .add (.lit a) b⟩
instance : HSub Expr Float Expr := ⟨fun a b => .binary .sub a (.lit b)⟩
instance : HSub Float Expr Expr := ⟨fun a b => .binary .sub (.lit a) b⟩
instance : HMul Expr Float Expr := ⟨fun a b => .binary .mul a (.lit b)⟩
instance : HMul Float Expr Expr := ⟨fun a b => .binary .mul (.lit a) b⟩
instance : HDiv Expr Float Expr := ⟨fun a b => .binary .div a (.lit b)⟩
instance : HDiv Float Expr Expr := ⟨fun a b => .binary .div (.lit a) b⟩

/-- Same familiar scalar operations work both on numbers and on expressions. -/
class FieldMath (α : Type) where
  absolute : α → α
  cosine : α → α
  maximumOf : List α → α

instance : FieldMath Float where
  absolute := Float.abs
  cosine := Float.cos
  maximumOf := List.foldl max (-1.0/0.0)

instance : FieldMath Expr where
  absolute := .unary .abs
  cosine := .unary .cos
  maximumOf := fun xs =>
    match xs with
    | [] => .lit (-1.0/0.0)
    | first :: rest => rest.foldl max first

/-- A heterogeneous maximum keeps both old Float and symbolic arithmetic
available without making a coordinate-dependent coercion to Float. -/
class HMaximum (α β : Type) (γ : outParam Type) where maximum : α → β → γ
instance [Max α] : HMaximum α α α := ⟨max⟩
instance : HMaximum Float Expr Expr := ⟨fun a b => .binary .max (.lit a) b⟩
instance : HMaximum Expr Float Expr := ⟨fun a b => .binary .max a (.lit b)⟩

/-- A concrete record avoids eta expansion that accidentally rebuilds
the interpreted closure on every sample. Proof is erased by the compiler. -/
structure Interpreted (e : Expr) where
  run : CAD.Field
  correct : ∀ x y z, run x y z = e.eval x y z

@[noinline] def Expr.interpret : (e : Expr) → Interpreted e
  | .x => ⟨fun x _ _ => x, by intros; rfl⟩
  | .y => ⟨fun _ y _ => y, by intros; rfl⟩
  | .z => ⟨fun _ _ z => z, by intros; rfl⟩
  | .lit v => ⟨fun _ _ _ => v, by intros; rfl⟩
  | .unary op e =>
    let f := e.interpret
    ⟨fun x y z => op.apply (f.run x y z), by
      intros; simp only [Expr.eval]; rw [f.correct]⟩
  | .binary op l r =>
    let a := l.interpret
    let b := r.interpret
    ⟨fun x y z => op.apply (a.run x y z) (b.run x y z), by
      intros; simp only [Expr.eval]; rw [a.correct, b.correct]⟩

structure Field where
  expression : Expr
  run : CAD.Field
  correct : ∀ x y z, run x y z = expression.eval x y z

/-- The field's expression is precisely what the authored function builds.
No duplicated hardcoded CAD formula. -/
def reify (f : Expr → Expr → Expr → Expr) : Field :=
  let e := f .x .y .z
  let c := e.interpret
  ⟨e,c.run,c.correct⟩

instance : Coe Field CAD.Field := ⟨Field.run⟩

/-- For any authored symbolic function, interpreting the field returned by
reify agrees with evaluating its expression at the concrete point. -/
theorem reify_correct (f : Expr → Expr → Expr → Expr) (x y z : Float) :
    (reify f).run x y z = (reify f).expression.eval x y z :=
  (reify f).correct x y z

/-- Nodes use exact Float bit patterns as identity keys. Avoid floating
comparison for CSE: signed zero and NaNs can differ semantically. -/
inductive Instr where
  | coord (axis : Nat)
  | constant (bits : UInt64)
  | unary (op : UOp) (arg : Nat)
  | binary (op : BOp) (l r : Nat)
  deriving Repr, BEq, Hashable

structure Builder where
  tape : Array Instr := #[]
  ids : Std.HashMap Instr Nat := {}

def intern (op : Instr) : StateM Builder Nat := do
  let b ← get
  match b.ids[op]? with
  | some i => return i
  | none =>
    let i := b.tape.size
    set ({ tape := b.tape.push op, ids := b.ids.insert op i } : Builder)
    return i

def Expr.compile : Expr → StateM Builder Nat
  | .x => intern (.coord 0)
  | .y => intern (.coord 1)
  | .z => intern (.coord 2)
  | .lit f => intern (.constant f.toBits)
  | .unary op e => do
    let i ← e.compile
    intern (.unary op i)
  | .binary op l r => do
    let i ← l.compile
    let j ← r.compile
    intern (.binary op i j)

def Instr.line : Instr → String
  | .coord a => s!"coord {a}"
  | .constant b => s!"const {b.toNat}"
  | .unary op i => s!"{op.name} {i}"
  | .binary op i j => s!"{op.name} {i} {j}"

/-- A local interchange format, one topologically ordered instruction per
line. Deliberately simple for the spike; production should use versioned bytes. -/
def exportExpr (e : Expr) : String :=
  let (root, b) := e.compile.run {}
  "FIELD1\n" ++ String.intercalate "\n" (b.tape.toList.map Instr.line) ++ s!"\nroot {root}\n"


end Progred.Symbolic
