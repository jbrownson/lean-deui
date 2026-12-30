import Progred.Skinny

/-! Candidate shared typed representation for portable graph projections.
This is phase 1: an explicit decoder, a bounded pure evaluation backend,
and test-only native lowering of the same decoded expression. Ordinary
Skinny, editor routing and library attachment are intentionally unchanged.
No graph source syntax or serialization format is added here. -/

namespace Progred.PortableProjection

open Lean

inductive Ty where
  | value | nat | text | bool | label
  | list (item : Ty)
  | arrow (input output : Ty)
  deriving DecidableEq, Repr, Inhabited

/-- The supported type-specialized primitive contracts. A typeclass-
polymorphic Lean primitive is not automatically portable. Its stable
Builtin identity and this explicit signature specify the accepted case. -/
inductive Prim where
  | addNat | lessNat | equalsNat | showNat | notBool
  | field | part | count | content | hasField | elements | lengthValues
  | row | column | words | faint | indent | center | border
  deriving DecidableEq, Inhabited

structure Contract where
  id : CellId
  args : List Ty
  result : Ty

def Prim.contract : Prim → Contract
  | .addNat => ⟨cell! "6f49af7620696d771b7a9d00550795aa", [.nat,.nat], .nat⟩
  | .lessNat => ⟨cell! "52f0e07d1cfc16566cca1312eea62a61", [.nat,.nat], .bool⟩
  | .equalsNat => ⟨cell! "5a3d7f2620768e2f4091ea5a3c5945b9", [.nat,.nat], .bool⟩
  | .showNat => ⟨cell! "c8347cfca879562783d426f91328b1b8", [.nat], .text⟩
  | .notBool => ⟨cell! "7cdb7721dd7cdab5a936c6c7f3f48f3e", [.bool], .bool⟩
  | .field => ⟨Builtin.Layout.field, [.value,.label], .value⟩
  | .part => ⟨Builtin.Layout.part, [.label], .value⟩
  | .count => ⟨cell! "a8e0ae90f569e8485cf51e759233a475", [.value], .nat⟩
  | .content => ⟨cell! "1f69ef36f064749137baf0e16c170696", [.value], .text⟩
  | .hasField => ⟨cell! "924634389f1d340bd74978caba8585e2", [.value,.label], .bool⟩
  | .elements => ⟨cell! "c61b2a9658bc2efe71baaf6fa617adec", [.value], .list .value⟩
  | .lengthValues => ⟨cell! "9ce08ff224e0b963a8b060cd1258c5d5", [.list .value], .nat⟩
  | .row => ⟨Builtin.Layout.row, [.list .value], .value⟩
  | .column => ⟨Builtin.Layout.column, [.list .value], .value⟩
  | .words => ⟨Builtin.Layout.words, [.text], .value⟩
  | .faint => ⟨Builtin.Layout.faint, [.text], .value⟩
  | .indent => ⟨Builtin.Layout.indent, [.value], .value⟩
  | .center => ⟨Builtin.Layout.center, [.value], .value⟩
  | .border => ⟨Builtin.Layout.border, [.value], .value⟩

def primitives : List Prim :=
  [.addNat,.lessNat,.equalsNat,.showNat,.notBool,.field,.part,.count,.content,
   .hasField,.elements,.lengthValues,.row,.column,.words,.faint,.indent,.center,.border]

def primitive? (id : CellId) : Option Prim :=
  primitives.find? (fun p => p.contract.id == id)

/-- Drift in the existing builtin table must fail the independent
candidate check, not silently change arity or field-label meaning. -/
def contractsConsistent : Bool :=
  let ids := primitives.map (·.contract.id)
  ids.eraseDups == ids && (primitives.all fun p =>
    match Builtin.function? p.contract.id with
    | none => false
    | some f =>
      f.params.length == p.contract.args.length &&
        ((f.params.zip p.contract.args).all fun ((id,_),ty) =>
          Builtin.labelParams.contains id == (ty == .label)))

private def valueId := cell! "b10000144026143f1a60fb665f5d0014"
private def natId := cell! "8be94c0287981cd16f6d25f77b85e93c"
private def textId := cell! "f953a0df54162c0d6fdb690320968553"
private def boolId := cell! "7ee4139cae4cf234fba954832c22a407"
private def listId := cell! "c49f205d823111a4b541e0f0063b64d6"
private def functionId := cell! "81b580321520669dd1221762362c250e"
private def ifId := cell! "640c5b08f987c238366e77fee5743ebb"
private def applyId := cell! "0a9476d5a650dcefa2fff41d0cd05fa6"

/-- V1 rejects resource requests, IO, partial/recursive definitions,
unsupported types and ambiguous overloads. The same IR is lowered or
evaluated; neither backend decodes the source again. Label is an
internal contract distinct from textual spelling, although Skinny
lowers its checked CellId to a hexadecimal String argument. -/
inductive Expr where
  | nat (n : Nat) | text (s : String) | bool (b : Bool) | label (id : CellId)
  | var (id : CellId)
  | lambda (id : CellId) (type : Ty) (body : Expr)
  | let_ (id : CellId) (type : Ty) (val body : Expr)
  | app (f a : Expr)
  | list (item : Ty) (xs : List Expr)
  | prim (p : Prim) (args : List Expr)
  | ite (test yes no : Expr)

structure Typed where
  ty : Ty
  expr : Expr

structure Limits where
  /-- Maximum path depth for both stored data and evaluator calls. -/
  depth : Nat := 96
  /-- Counts graph walk steps, including blob/position bytes. -/
  decodeWork : Nat := 150000
  /-- Work for a complete ordered batch, not per record. -/
  evalWork : Nat := 150000
  /-- Aggregate cap across the decode and one evaluation batch. -/
  batchWork : Nat := 300000
  maxRecords : Nat := 64
  maxListEntries : Nat := 1024
  maxTextBytes : Nat := 16384
  maxNat : Nat := 2^128

/-- Host callers can request stricter bounds, not turn the portable
profile into an unbounded evaluator. These are work/shape bounds,
not a wall-clock or whole-process RSS guarantee. -/
def Limits.withinCaps (l : Limits) : Bool :=
  decide (l.depth ≤ 128 ∧ l.decodeWork ≤ 150000 ∧ l.evalWork ≤ 150000 ∧
    l.batchWork ≤ 300000 ∧ l.maxRecords ≤ 64 ∧ l.maxListEntries ≤ 1024 ∧
    l.maxTextBytes ≤ 16384 ∧ l.maxNat ≤ 2^128)

theorem Limits.defaultWithinCaps : ({} : Limits).withinCaps = true := by decide

private abbrev Work := StateT Nat (Except String)

private def spend (left n : Nat) : Except String Nat :=
  if n ≤ left then .ok (left-n) else .error "Portable projection work budget exhausted"

private theorem spend_nonincreasing (left n remain : Nat)
    (h : spend left n = .ok remain) : remain ≤ left := by
  unfold spend at h
  split at h
  · cases h
    exact Nat.sub_le _ _
  · contradiction

private def charge (n : Nat := 1) : Work Unit := do
  let left ← get
  match spend left n with
  | .error e => throw e
  | .ok remain => set remain

/-- Refuse before constructing another list or forcing the length of an
arbitrarily long input. Only the allowed prefix is traversed. -/
private def boundedCount {α : Type} : Nat → List α → Option Nat
  | _, [] => some 0
  | 0, _ :: _ => none
  | n+1, _ :: xs => (boundedCount n xs).map Nat.succ

private theorem boundedCount_sound {α : Type} (cap : Nat) (xs : List α) (n : Nat)
    (h : boundedCount cap xs = some n) : n = xs.length ∧ n ≤ cap := by
  induction cap generalizing xs n with
  | zero =>
    cases xs with
    | nil => simp [boundedCount] at h; subst n; simp
    | cons _ _ => simp [boundedCount] at h
  | succ cap ih =>
    cases xs with
    | nil => simp [boundedCount] at h; subst n; simp
    | cons _ xs =>
      cases e : boundedCount cap xs with
      | none => simp [boundedCount,e] at h
      | some count =>
        obtain ⟨lengthEq,smaller⟩ := ih xs count e
        simp [boundedCount,e] at h
        simp only [List.length_cons]
        constructor <;> omega

private def chargeText (limits : Limits) (size : Nat) : Work Unit := do
  unless size ≤ limits.maxTextBytes do throw "Portable text size bound exceeded"
  charge (size+1)

private def rawTextBudget (limits : Limits) (v : Value) : Work Unit := do
  if let some bytes := v.literal? Kinds.text then
    let some n := boundedCount limits.maxTextBytes bytes |
      throw "Portable text size bound exceeded"
    chargeText limits n

private def chargeList (limits : Limits) (n : Nat) : Work Unit := do
  unless n ≤ limits.maxListEntries do throw "Portable list entry bound exceeded"
  charge (n+1)

/-- Check stored tree shape before operations such as toList, text? and
layout decoding. Each step consumes fuel; a list position and blob are
walked byte by byte without first measuring an unbounded list. -/
private inductive Scan where
  | value (depth : Nat) (v : Value)
  | fields {allows : CellId → Prop} (depth : Nat) (v : Fields allows)
  | items {allows : Position → Prop} (depth : Nat) (v : Items allows)
  | bytes (v : List UInt8)

private def scan : Nat → List Scan → Except String Nat
  | fuel, [] => .ok fuel
  | 0, _ :: _ => .error "Portable projection value budget exhausted"
  | fuel+1, job :: rest =>
    match job with
    | .value 0 _ => .error "Portable projection value depth exhausted"
    | .value (depth+1) v =>
      match v with
      | .cell _ => scan fuel rest
      | .blob bs => scan fuel (.bytes bs :: rest)
      | .list xs => scan fuel (.items depth xs :: rest)
      | .record fs => scan fuel (.fields depth fs :: rest)
    | .fields depth fs =>
      match fs with
      | .nil => scan fuel rest
      | .cons _ _ v tail => scan fuel (.value depth v :: .fields depth tail :: rest)
    | .items depth xs =>
      match xs with
      | .nil => scan fuel rest
      | .cons p _ v tail => scan fuel (.bytes p.val :: .value depth v :: .items depth tail :: rest)
    | .bytes bs =>
      match bs with
      | [] => scan fuel rest
      | _ :: tail => scan fuel (.bytes tail :: rest)

private def scanned (depth : Nat) (v : Value) : Work Unit := do
  let left ← get
  match scan left [.value depth v] with
  | .error reason => throw reason
  | .ok remain => set remain

private def validateType (expected : Option Ty) (actual : Typed) : Except String Typed :=
  match expected with
  | none => .ok actual
  | some ty =>
    if actual.ty = ty then .ok actual
    else .error s!"Portable projection expected {reprStr ty}, got {reprStr actual.ty}"

private theorem validateType_sound (expected : Ty) (actual checked : Typed)
    (h : validateType (some expected) actual = .ok checked) :
    checked.ty = expected := by
  simp only [validateType] at h
  split at h
  · next equal =>
    cases h
    exact equal
  · contradiction

private def checkType (expected : Option Ty) (actual : Typed) : Work Typed :=
  match validateType expected actual with
  | .ok checked => pure checked
  | .error e => throw e

/-- Keep the expected-type boundary outside the action that decodes the
candidate. An early return in a nested do branch completes that action,
not this mandatory check. Every recursive use goes through decode. -/
private def checkedDecode (expected : Option Ty) (action : Work Typed) : Work Typed := do
  let actual ← action
  checkType expected actual

private def needed (v : Value) (key : CellId) : Work Value := do
  let some found := v.field? key | throw s!"Missing portable argument {key.short}"
  return found

private def asCell (v : Value) : Work CellId :=
  match v with
  | .cell id => pure id
  | _ => throw "Portable projection expected a cell reference"

private def keysOnly (v : Value) (allowed : List CellId) : Work Unit := do
  let .record fs := v | throw "Portable projection expected a record"
  unless fs.toList.all (fun p => allowed.contains p.1) do
    throw "Unrecognized portable record field"

private def exactKeys (v : Value) (allowed : List CellId) : Work Unit := do
  keysOnly v allowed
  for k in allowed do
    let _ ← needed v k
    pure ()

private def exactCells (v : Value) : Work (List CellId) := do
  let .list items := v | throw "Portable parameters/fields must be a list"
  unless items.size ≤ 128 do throw "Portable identity list exceeds 128 entries"
  let raw := items.toList
  let xs ← raw.mapM (fun p => asCell p.2)
  unless xs.eraseDups == xs do throw "Repeated portable cell identity"
  -- On accepted shapes this is the existing compiler's actual order;
  -- it deliberately does not silently filter malformed list members.
  unless Skinny.cellsOf (some v) == xs do throw "Portable parameter order mismatch"
  return xs

private def builtin (doc : Document) (id : CellId) : Work Builtin.Function := do
  unless (doc.definition? id).isNone do
    throw s!"Portable builtin identity {id.short} is shadowed"
  let some f := Builtin.function? id |
    throw s!"Unsupported portable builtin {id.short}"
  return f

private def localDefinition (limits : Limits) (doc : Document) (id : CellId) : Work Value := do
  if Builtin.library.any (fun p => p.1 == id) then
    throw s!"Portable local identity {id.short} overlaps a builtin"
  let some v := doc.definition? id | throw s!"Unresolved portable cell {id.short}"
  scanned limits.depth v
  return v

private def callArgs (doc : Document) (v : Value) (id : CellId) :
    Work (List (CellId × Value)) := do
  let f ← builtin doc id
  let params := f.params.map Prod.fst
  exactKeys v (Kinds.isa :: Kinds.function :: params)
  params.mapM (fun p => do return (p, ← needed v p))

/-- Types are the same stored Skinny expressions. Only explicit supported
types are decoded; the candidate does not duplicate Lean typeclass
inference or silently reinterpret ambiguous terms. -/
private def readType (limits : Limits) (doc : Document) :
    Nat → Value → Work Ty
  | 0, _ => throw "Portable type depth exhausted"
  | depth+1, v => do
    scanned limits.depth v
    if let .cell id := v then
      let _ ← builtin doc id
      if id == valueId then return .value
      else if id == natId then return .nat
      else if id == textId then return .text
      else if id == boolId then return .bool
      else throw "Unsupported explicit portable type"
    else if v.kind? == some Kinds.call then
      let id ← asCell (← needed v Kinds.function)
      let args ← callArgs doc v id
      if id == valueId && args.isEmpty then return .value
      else if id == natId && args.isEmpty then return .nat
      else if id == textId && args.isEmpty then return .text
      else if id == boolId && args.isEmpty then return .bool
      else if id == listId then
        let [(_, item)] := args | throw "Malformed portable List type"
        return .list (← readType limits doc depth item)
      else if id == functionId then
        let [(_, input),(_, output)] := args | throw "Malformed portable Function type"
        return .arrow (← readType limits doc depth input) (← readType limits doc depth output)
      else throw "Unsupported portable type constructor"
    else throw "Portable types must be explicit"

private def parameterType (limits : Limits) (doc : Document) (id : CellId) (depth : Nat) :
    Work (Option Ty) := do
  let v ← localDefinition limits doc id
  keysOnly v [Kinds.name,Kinds.type_]
  match v.field? Kinds.type_ with
  | none => return none
  | some t => some <$> readType limits doc depth t

private abbrev Bound := List (CellId × Ty)

private def arrowOf (params : Bound) (result : Ty) : Ty :=
  params.foldr (fun (_,t) r => .arrow t r) result

private def lambdaOf (params : Bound) (body : Expr) : Expr :=
  params.foldr (fun (id,t) e => .lambda id t e) body

private def applyOne (f a : Typed) : Work Typed := do
  let .arrow input output := f.ty | throw "Portable expression is not a function"
  let _ ← checkType (some input) a
  return ⟨output,.app f.expr a.expr⟩

/-- Lexical identities and named definitions are decoded in their own
lexical scope. Named definitions may share helper functions but must be
acyclic. Explicit builtin identity/argument order is reused from Skinny;
there is no symbol or display-name resolution. -/
private def decode (limits : Limits) (doc : Document) (labels : List CellId) :
    Nat → Bound → List CellId → Option Ty → Value → Work Typed
  | 0, _, _, _, _ => throw "Portable expression depth exhausted"
  | depth+1, bound, visiting, expected, v =>
    checkedDecode expected (do
      charge (1 + bound.length + visiting.length + labels.length)
      scanned limits.depth v
      match v with
      | .cell id => do
        if let some (_, t) := bound.find? (fun p => p.1 == id) then
          return ⟨t,.var id⟩
        if id == Kinds.true_ || id == Kinds.false_ then
          unless (doc.definition? id).isNone do throw "Portable boolean identity is shadowed"
          return ⟨.bool,.bool (id == Kinds.true_)⟩
        if let some p := primitive? id then
          let f ← builtin doc id
          let spec := p.contract
          unless f.params.length == spec.args.length && !spec.args.contains .label do
            throw "Portable first-class primitive has an unsupported label/argument contract"
          let params := (f.params.map Prod.fst).zip spec.args
          return ⟨arrowOf params spec.result,lambdaOf params (.prim p (params.map (fun x => .var x.1)))⟩
        if visiting.contains id then throw s!"Recursive portable definition {id.short}"
        if (Builtin.function? id).isSome then throw s!"Unsupported portable primitive {id.short}"
        let source ← localDefinition limits doc id
        decode limits doc labels depth [] (id :: visiting) expected source
      | .blob _ => throw "A blob is not a portable expression"
      | .list items => do
        chargeList limits items.size
        let values := items.toList.map Prod.snd
        let item ←
          match expected with
          | some (.list t) => pure t
          | _ => do
            let some first := values.head? | throw "Empty portable list needs an explicit type"
            let x ← decode limits doc labels depth bound visiting none first
            pure x.ty
        let xs ← values.mapM (fun x => decode limits doc labels depth bound visiting (some item) x)
        return ⟨.list item,.list item (xs.map (·.expr))⟩
      | .record _ => do
        if (v.literal? Kinds.text).isSome then
          rawTextBudget limits v
          let some text := v.text? | throw "Malformed portable text literal"
          return ⟨.text,.text text⟩
        if let some n := v.u64? then
          unless n ≤ limits.maxNat do throw "Portable Nat bound exceeded"
          return ⟨.nat,.nat n⟩
        if v.literal? Kinds.bool == some [1] then return ⟨.bool,.bool true⟩
        if v.literal? Kinds.bool == some [0] then return ⟨.bool,.bool false⟩
        if v.kind? == some Kinds.lambda then
          keysOnly v [Kinds.isa,Kinds.name,Kinds.params,Kinds.returns,Kinds.body]
          let params ← exactCells (← needed v Kinds.params)
          unless !params.isEmpty && params.all (fun id => !(bound.any (fun p => p.1 == id))) do
            throw "Portable lambda requires distinct new binder identities"
          let typed ← params.mapM fun id => do
            let some t ← parameterType limits doc id depth |
              throw s!"Portable parameter {id.short} needs an explicit type"
            pure (id,t)
          let result ← readType limits doc depth (← needed v Kinds.returns)
          let body ← decode limits doc labels depth (typed ++ bound) visiting (some result) (← needed v Kinds.body)
          return ⟨arrowOf typed result,lambdaOf typed body.expr⟩
        else if v.kind? == some Kinds.let_ then
          exactKeys v [Kinds.isa,Kinds.binding,Kinds.value,Kinds.body]
          let binder ← asCell (← needed v Kinds.binding)
          if bound.any (fun p => p.1 == binder) then throw "Repeated portable binder identity"
          let ty ← parameterType limits doc binder depth
          let rhs ← decode limits doc labels depth bound visiting ty (← needed v Kinds.value)
          let body ← decode limits doc labels depth ((binder,rhs.ty) :: bound) visiting expected (← needed v Kinds.body)
          return ⟨body.ty,.let_ binder rhs.ty rhs.expr body.expr⟩
        else if v.kind? == some Kinds.call then
          let id ← asCell (← needed v Kinds.function)
          if bound.any (fun p => p.1 == id) then
            throw "Use explicit apply for a portable function parameter"
          if id == ifId then
            let [(_,test),(_,yes),(_,no)] ← callArgs doc v id | throw "Malformed portable if"
            let t ← decode limits doc labels depth bound visiting (some .bool) test
            let y ← decode limits doc labels depth bound visiting expected yes
            let n ← decode limits doc labels depth bound visiting (some y.ty) no
            return ⟨y.ty,.ite t.expr y.expr n.expr⟩
          else if id == applyId then
            let [(_,fn),(_,arg)] ← callArgs doc v id | throw "Malformed portable apply"
            let f ← decode limits doc labels depth bound visiting none fn
            let .arrow input _ := f.ty | throw "Portable apply needs a function"
            let a ← decode limits doc labels depth bound visiting (some input) arg
            applyOne f a
          else if let some p := primitive? id then
            let args ← callArgs doc v id
            let spec := p.contract
            unless args.length == spec.args.length do throw "Portable primitive arity mismatch"
            let xs ← (args.zip spec.args).mapM fun ((key,arg),ty) => do
              if ty == .label then
                unless Builtin.labelParams.contains key do throw "Portable label contract mismatch"
                let label ← asCell arg
                unless labels.contains label do throw "Portable label is not declared by this kind"
                return .label label
              else
                if Builtin.labelParams.contains key then throw "Portable label contract mismatch"
                let x ← decode limits doc labels depth bound visiting (some ty) arg
                return x.expr
            return ⟨spec.result,.prim p xs⟩
          else do
            if (Builtin.function? id).isSome then throw s!"Unsupported portable primitive {id.short}"
            let definition ← localDefinition limits doc id
            unless definition.kind? == some Kinds.lambda do
              throw s!"Unsupported portable callable {id.short}"
            let params ← exactCells (← needed definition Kinds.params)
            exactKeys v (Kinds.isa :: Kinds.function :: params)
            let f ← decode limits doc labels depth bound visiting none (.cell id)
            params.foldlM (fun current key => do
              let .arrow input _ := current.ty | throw "Portable helper arity mismatch"
              let a ← decode limits doc labels depth bound visiting (some input) (← needed v key)
              applyOne current a) f
        else throw "Unsupported portable record expression")

/-- Checked representation. Outside this module, ordinary Lean callers
cannot construct a plan or replace its expression, source scope or limits
with unchecked data. This is not protection against arbitrary unsafe Lean
or a complete imported source-file provenance policy. -/
structure Plan where
  private mk ::
  kind : CellId
  private labels : List CellId
  private term : Expr
  private limits : Limits
  private decodeSpent : Nat

/-- Decode an existing graph definition once, with host-capped limits.
This is the candidate representation only; no library policy or
user-facing routing is added. A future attachment validator must check
the complete source closure and immutable provenance before creating a
snapshot. The checked plan never serializes as graph data. -/
def decodeProjection (doc : Document) (kind : CellId) (limits : Limits := {}) : Except String Plan := do
  unless limits.withinCaps do throw "Portable limits exceed the fixed host profile"
  let cap := min limits.decodeWork limits.batchWork
  let action : Work (List CellId × Expr) := do
    let definition ← localDefinition limits doc kind
    unless definition.kind? == some Kinds.def_ do throw "Portable projection requires a kind definition"
    let labels ← exactCells (← needed definition Kinds.fields)
    for id in labels do
      let _ ← localDefinition limits doc id
      pure ()
    let source ← needed definition Kinds.projection
    let result ← decode limits doc labels limits.depth [] [] (some (.arrow .value .value)) source
    return (labels,result.expr)
  let ((labels,term),remain) ← action.run cap
  unless remain ≤ cap do throw "Portable decoder budget invariant violated"
  return ⟨kind,labels,term,limits,cap-remain⟩

/-- Pure evaluator values, with lexical closures and no editor, IO or Lean
compiler capability. -/
private inductive Data where
  | value (v : Value) | nat (n : Nat) | text (s : String) | bool (b : Bool)
  | label (id : CellId) | list (vs : List Data)
  | closure (param : CellId) (body : Expr) (env : List (CellId × Data))

private abbrev Env := List (CellId × Data)

private def boundedNat (limits : Limits) (n : Nat) : Work Data := do
  unless n ≤ limits.maxNat do throw "Portable Nat bound exceeded"
  return .nat n

private def checkedText (limits : Limits) (s : String) : Work Data := do
  chargeText limits s.utf8ByteSize
  return .text s

/-- The host Nat cap is 2^128, under 40 decimal digits. Count digits
before rendering to text, without constructing the string. -/
private def decimalDigits : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, n => if n < 10 then 1 else 1 + decimalDigits fuel (n/10)

private def checkedValue (limits : Limits) (v : Value) : Work Data := do
  scanned limits.depth v
  return .value v

private def rawValue : Data → Work Value
  | .value v => pure v
  | _ => throw "Portable IR value type mismatch"

/-- Check count and semantic child size before materializing the
Position.spread list and wrapper. With the explicit <=1024 profile cap,
positions made by the existing spread algorithm use at most two bytes;
charge a conservative per-entry allowance for its lists/position bytes.
This is not a proof of compiler allocation or CPU cycles. -/
private def prepareChildren (limits : Limits) (xs : List Data) : Work (List Value) := do
  let some n := boundedCount limits.maxListEntries xs | throw "Portable layout child bound exceeded"
  charge (16*(n+1))
  let values ← xs.mapM rawValue
  for value in values do scanned limits.depth value
  return values

private def prepareWrapper (limits : Limits) (value : Value) : Work Unit := do
  charge 16
  scanned limits.depth value

/-- Semantic operations call the original Prelude and Lean functions,
not an imitation of their layout/data formats. Every composite output
is checked against the remaining shared budget before it is retained. -/
private def execute (limits : Limits) (p : Prim) (args : List Data) : Work Data := do
  charge
  match p, args with
  | .addNat, [.nat a,.nat b] =>
    unless b ≤ limits.maxNat ∧ a ≤ limits.maxNat-b do throw "Portable Nat bound exceeded"
    boundedNat limits (a+b)
  | .lessNat, [.nat a,.nat b] => pure (.bool (decide (a<b)))
  | .equalsNat, [.nat a,.nat b] => pure (.bool (a == b))
  | .showNat, [.nat n] =>
    unless n ≤ limits.maxNat do throw "Portable Nat bound exceeded"
    charge 40
    let digits := decimalDigits 40 n
    chargeText limits digits
    checkedText limits (toString n)
  | .notBool, [.bool b] => pure (.bool (!b))
  | .field, [.value v,.label id] =>
    scanned limits.depth v
    checkedValue limits (Prelude.field v id.hex)
  | .part, [.label id] =>
    charge 48
    checkedValue limits (Prelude.part id.hex)
  | .count, [.value v] =>
    scanned limits.depth v
    boundedNat limits (Prelude.count v)
  | .content, [.value v] =>
    scanned limits.depth v
    rawTextBudget limits v
    checkedText limits (Prelude.content v)
  | .hasField, [.value v,.label id] =>
    scanned limits.depth v
    pure (.bool (Prelude.hasField v id.hex))
  | .elements, [.value v] =>
    scanned limits.depth v
    let n := match v with
      | .list items => items.size
      | _ => 0
    chargeList limits n
    charge n
    pure (.list ((Prelude.elements v).map .value))
  | .lengthValues, [.list xs] =>
    let some n := boundedCount limits.maxListEntries xs | throw "Portable list entry bound exceeded"
    chargeList limits n
    boundedNat limits n
  | .row, [.list xs] =>
    let values ← prepareChildren limits xs
    checkedValue limits (Prelude.row values)
  | .column, [.list xs] =>
    let values ← prepareChildren limits xs
    checkedValue limits (Prelude.column values)
  | .words, [.text s] =>
    chargeText limits s.utf8ByteSize
    charge 16
    checkedValue limits (Prelude.words s)
  | .faint, [.text s] =>
    chargeText limits s.utf8ByteSize
    charge 16
    checkedValue limits (Prelude.faint s)
  | .indent, [.value v] =>
    prepareWrapper limits v
    checkedValue limits (Prelude.indent v)
  | .center, [.value v] =>
    prepareWrapper limits v
    checkedValue limits (Prelude.center v)
  | .border, [.value v] =>
    prepareWrapper limits v
    checkedValue limits (Prelude.border v)
  | _,_ => throw "Portable IR primitive type/arity mismatch"

private def eval (limits : Limits) : Nat → Env → Expr → Work Data
  | 0, _, _ => throw "Portable evaluation depth exhausted"
  | depth+1, env, expr => do
    charge
    match expr with
    | .nat n => boundedNat limits n
    | .text s => checkedText limits s
    | .bool b => pure (.bool b)
    | .label id => pure (.label id)
    | .var id =>
      charge env.length
      let some (_,v) := env.find? (fun p => p.1 == id) | throw "Portable IR unbound variable"
      return v
    | .lambda id _ body => pure (.closure id body env)
    | .let_ id _ rhs body =>
      let a ← eval limits depth env rhs
      eval limits depth ((id,a)::env) body
    | .app fn arg =>
      let .closure id body captured ← eval limits depth env fn | throw "Portable IR application is not a function"
      let a ← eval limits depth env arg
      eval limits depth ((id,a)::captured) body
    | .list _ xs => do
      let some n := boundedCount limits.maxListEntries xs | throw "Portable list entry bound exceeded"
      chargeList limits n
      .list <$> xs.mapM (fun x => eval limits depth env x)
    | .prim p xs => do
      let args ← xs.mapM (fun x => eval limits depth env x)
      execute limits p args
    | .ite test yes no =>
      let .bool b ← eval limits depth env test | throw "Portable IR conditional is not Bool"
      eval limits depth env (if b then yes else no)

/-- Output is data, not a second opportunity to introduce arbitrary
layout functions by returning a Consumer field's stored Value. Verify
the same small constructor vocabulary and exact declared editable parts
before the ordinary Node reader. No linked text, drawing, padding or
arbitrary derived controls enter this backend via input data. -/
private def checkLayout (limits : Limits) (labels : List CellId) :
    Nat → Value → Work Unit
  | 0, _ => throw "Portable output depth exhausted"
  | depth+1, v => do
    scanned limits.depth v
    unless v.kind? == some Kinds.call do throw "Portable output is not a layout call"
    let id ← asCell (← needed v Kinds.function)
    if id == Builtin.Layout.row || id == Builtin.Layout.column then
      let key := if id == Builtin.Layout.row then Builtin.Layout.rowChildren else Builtin.Layout.columnChildren
      exactKeys v [Kinds.isa,Kinds.function,key]
      let .list items ← needed v key | throw "Portable layout children must be a list"
      chargeList limits items.size
      for (_, child) in items.toList do
        checkLayout limits labels depth child
    else if id == Builtin.Layout.words || id == Builtin.Layout.faint then
      let key := if id == Builtin.Layout.words then Builtin.Layout.wordsContent else Builtin.Layout.faintContent
      exactKeys v [Kinds.isa,Kinds.function,key]
      let content ← needed v key
      rawTextBudget limits content
      unless content.text?.isSome do throw "Portable layout content must be text"
    else if id == Builtin.Layout.indent || id == Builtin.Layout.center || id == Builtin.Layout.border then
      let key := if id == Builtin.Layout.indent then Builtin.Layout.indentChild
        else if id == Builtin.Layout.center then Builtin.Layout.centerChild else Builtin.Layout.borderChild
      exactKeys v [Kinds.isa,Kinds.function,key]
      checkLayout limits labels depth (← needed v key)
    else if id == Builtin.Layout.part then
      exactKeys v [Kinds.isa,Kinds.function,Builtin.Layout.partField]
      let label ← asCell (← needed v Builtin.Layout.partField)
      unless labels.contains label do throw "Portable output targets an undeclared field"
    else throw "Unsupported portable output layout"

structure BatchResult where
  values : List Value
  records : Nat
  decodeWork : Nat
  evalWork : Nat

def BatchResult.totalWork (r : BatchResult) : Nat := r.decodeWork + r.evalWork

/-- Decode work is charged once to this batch; evaluator work for one
ordered batch shares one remaining budget. Compute the closure once,
then apply to each record. The caller gets all results in order or one
error, never a partially accepted prefix. This is not a cross-document
or cross-kind global budget; a future host must meter whole passes. -/
def Plan.evaluateBatch (plan : Plan) (records : List Value) : Except String BatchResult := do
  let limits := plan.limits
  let some n := boundedCount limits.maxRecords records | throw "Portable batch record bound exceeded"
  unless plan.decodeSpent ≤ limits.batchWork do throw "Portable decode/batch budget invariant violated"
  let cap := min limits.evalWork (limits.batchWork-plan.decodeSpent)
  let action : Work (List Value) := do
    charge n
    if records.isEmpty then return []
    let .closure id body env ← eval limits limits.depth [] plan.term |
      throw "Portable projection is not a function"
    records.mapM fun record => do
      scanned limits.depth record
      unless record.kind? == some plan.kind do throw "Portable projection record has the wrong kind"
      let .value result ← eval limits limits.depth ((id,.value record)::env) body |
        throw "Portable projection did not return Value"
      checkLayout limits plan.labels limits.depth result
      unless (Node.read result).isSome do throw "Portable projection did not yield a static layout"
      return result
  let (values,remain) ← action.run cap
  unless remain ≤ cap do throw "Portable evaluation budget invariant violated"
  let spent := cap-remain
  unless plan.decodeSpent+spent ≤ limits.batchWork do throw "Portable aggregate budget invariant violated"
  return ⟨values,n,plan.decodeSpent,spent⟩

/-- Single record compatibility, with exactly the same batch/profile
semantics. Product callers must not reset budget once per record. -/
def Plan.evaluate (plan : Plan) (record : Value) : Except String Value := do
  let batch ← plan.evaluateBatch [record]
  let [value] := batch.values | throw "Portable singleton result invariant violated"
  return value

/-- Native lowering of the same typed IR, for checked parity experiments
only. It reuses Skinny.supplied for actual primitive syntax; there is
never native lowering/evaluation in the bounded interpreter. -/
private abbrev SyntaxTerm := TSyntax `term

private def lowerType : Ty → Skinny.M SyntaxTerm
  | .value => `(Progred.Value)
  | .nat => `(Nat)
  | .text | .label => `(String)
  | .bool => `(Bool)
  | .list item => do
    let t ← lowerType item
    `(List $t)
  | .arrow input output => do
    let a ← lowerType input
    let b ← lowerType output
    `(($a → $b))

private def suppliedId (id : CellId) (args : Array SyntaxTerm) : Skinny.M SyntaxTerm := do
  let some fn := Builtin.function? id | Skinny.fail 0 "Portable primitive has no builtin lowering"
  Skinny.supplied fn.name args

private def lower : Nat → Expr → Skinny.M SyntaxTerm
  | 0, _ => Skinny.fail 0 "Portable native lowering depth exhausted"
  | depth+1, expr => do
    match expr with
    | .nat n => do
      let literal : SyntaxTerm := ⟨Syntax.mkNumLit (toString n)⟩
      `(($literal : Nat))
    | .text s => pure ⟨Syntax.mkStrLit s⟩
    | .label id => pure ⟨Syntax.mkStrLit id.hex⟩
    | .bool true => `(true)
    | .bool false => `(false)
    | .var id => pure ⟨(Skinny.ident "p_" id).raw⟩
    | .lambda id ty body =>
      let t ← lowerType ty
      let b ← lower depth body
      let one ← `(Lean.Parser.Term.funBinder| ($(Skinny.ident "p_" id) : $t))
      let binders := #[one]
      `(fun $(binders)* => $b)
    | .let_ id ty rhs body =>
      let t ← lowerType ty
      let r ← lower depth rhs
      let b ← lower depth body
      `(let $(Skinny.ident "p_" id) : $t := $r; $b)
    | .app fn arg =>
      let f ← lower depth fn
      let a ← lower depth arg
      `(($f $a))
    | .list item xs =>
      let items ← xs.toArray.mapM (fun x => lower depth x)
      let ty ← lowerType item
      `(([$items,*] : List $ty))
    | .prim p xs =>
      suppliedId p.contract.id (← xs.toArray.mapM (fun x => lower depth x))
    | .ite test yes no =>
      let t ← lower depth test
      let y ← lower depth yes
      let n ← lower depth no
      suppliedId ifId #[t,y,n]

def Plan.nativeSyntax (plan : Plan) : Except String (Array Syntax × Syntax) :=
  let made : Skinny.M SyntaxTerm := do
    let f ← lower plan.limits.depth plan.term
    `(($f : Progred.Value → Progred.Value))
  match Unhygienic.run (made.run {}).run with
  | .ok (term, state) => .ok (state.commands,term.raw)
  | .error failure => .error failure.message

end Progred.PortableProjection
