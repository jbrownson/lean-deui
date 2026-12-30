import Lean
import Progred.Builtin
import Progred.Display
import Progred.Run
import Progred.Prelude
import Progred.PortableOwnership

/-!
Skinny: the subset of Lean a document is written in. A value becomes Lean
`Syntax`, built with quotations, never text. A text, a number or a boolean is its literal;
a list is a list; a lambda is `fun`; a call applies its function to its
arguments in its parameters' order; a cell that is a lambda's parameter is
its variable; a cell defined as a lambda or a value wrapper is a
definition, elaborated before what uses it; a function Lean supplies is
its Lean. A parameter may have a type and a lambda what it returns, which
are expressions like any other; a definition that refers to itself needs
them, and is a `partial def`. Each node is tagged with a number, so an
error comes back at the value it's about.
-/

namespace Progred.Skinny

open Lean Progred

/-- What went wrong, at a node: 0 for none. -/
structure Failure where
  node : Nat
  message : String

/-- Where a node's value is: its path from the expression, if it's in the
expression and not in a definition it uses. -/
abbrev Where := Option Path

structure State where
  /-- Only the picker asks for a hole in the expression. Definitions
  are translated without paths, so cannot be mistaken for that site. -/
  focus : Where := none
  /-- Only ordinary diagnostics need node positions. For completion a
  shared definition has the same syntax wherever it is used. -/
  numberNodes : Bool := true
  /-- Where each numbered node's value is: node `n` is at `nodes[n - 1]`. -/
  nodes : Array Where := #[]
  /-- The definitions needed, in the order they're elaborated. -/
  commands : Array Syntax := #[]
  defined : List CellId := []
  /-- The definitions being made, innermost first, and those found to refer
  to themselves. -/
  defining : List CellId := []
  recursive : List CellId := []
  /-- Exact source policy, installed by each public conversion entry point. -/
  private nativeScope : Option PortableOwnership.Scope := none

abbrev M := StateT State (ExceptT Failure Unhygienic)

def fail {α : Type} (node : Nat) (message : String) : M α := throw ⟨node, message⟩

/-- Every public conversion starts with the actual immutable graph and
library view. Existing direct recursive callers cannot acquire a bare
allow-all policy just by omitting an argument. -/
private def nativeScope (doc : Document) (lib : Library) : M PortableOwnership.Scope := do
  if let some seen := (← get).nativeScope then return seen
  let scope := PortableOwnership.classify doc lib
  modify fun s => {s with nativeScope := some scope}
  return scope

private def checkNativeScope (doc : Document) (lib : Library) : M Unit := do
  let scope ← nativeScope doc lib
  if let some reason := scope.problem then fail 0 reason

private def nativeLookup (doc : Document) (lib : Library) (id : CellId) (node : Nat := 0) : M (Option Value) := do
  let scope ← nativeScope doc lib
  match scope.nativeLookup id with
  | .error reason => fail node reason
  | .ok result => pure result

private def beginScope (scope : PortableOwnership.Scope) : M Unit := do
  if let some reason := scope.problem then fail 0 reason
  modify fun s => {s with nativeScope := some scope}

def node (at_ : Where) : M Nat := modifyGet fun s =>
  if s.numberNodes then (s.nodes.size + 1, { s with nodes := s.nodes.push at_ }) else (0, s)

/-- A step further in, where there's a path. -/
def into (at_ : Where) (steps : List Step) : Where := at_.map (· ++ steps)

def ident (pre : String) (c : CellId) : Ident := mkIdent (Name.mkSimple (pre ++ c.hex))

/-- Higher-level observation and planar review vocabulary shares the
same quotation boundary. Keep this separate from lattice primitives
so adding authored geometric operations does not enlarge one compiler
match dispatch unnecessarily. -/
private def suppliedPlanarReview (name : String) (args : Array Term) : M Term := do
  match name, args with
  | "layer strategy", #[levels, index, spacing, angle, phase, intervals, policy] =>
    `((Progred.Additive.makeLayerStrategy $levels $index $spacing $angle $phase $intervals $policy))
  | "observe scheduled layer", #[field, extent, schedule, index, strategy] =>
    `((Progred.Additive.observeLayer $field $extent $schedule $index $strategy))
  | "scheduled sample height", #[a,b] => `((Progred.Additive.scheduledCenter $a $b))
  | "band adjustment", #[a,b,c,d] => `((Progred.Additive.bandAdjustment $a $b $c $d))
  | "circle paths", #[a,b,c] => `((Progred.Additive.circlePaths $a $b $c))
  | "tangent circle paths", #[a,b,c] => `((Progred.Additive.tangentCirclePaths $a $b $c))
  | "nested circular centrelines", #[a,b,c] => `((Progred.Additive.nestedCircularCenterlines $a $b $c))
  | "circular clearance preview", #[a,b,c,d,e,f,g,h] =>
    `((Progred.Prelude.circularClearancePreview $a $b $c $d $e $f $g $h))
  | "observed contour paths", #[a] => `((Progred.Additive.observedContourPaths $a))
  | "observed hatch paths", #[a] => `((Progred.Additive.observedHatchPaths $a))
  | "planar path groups preview", #[a,b,c] => `((Progred.Prelude.planarPathGroupsPreview $a $b $c))
  | "observed layer paths", #[a] => `((Progred.Additive.observedLayerPaths $a))
  | "observed layer preview", #[a] => `((Progred.Prelude.observedLayerPreview $a))
  | "invalid layer observation", #[msg] => `((Progred.Additive.invalidLayerObservation $msg))
  | "Layer Strategy", #[] => `(Progred.Additive.LayerStrategyResult)
  | "Layer Observation", #[] => `(Progred.Additive.LayerObservationResult)
  | _, _ => fail 0 s!"Lean has no function {name} of {args.size} arguments"

/-- The additive translation vocabulary is a small independent group.
Keeping these syntax quotations out of the large general match avoids
LCNF compilation growth; it does not change authored evaluation or dispatch. -/
private def suppliedAdditive (name : String) (args : Array Term) : M Term := do
  match name, args with
  | "sample plane", #[a, b, c, d] => `((Progred.Additive.squareSlice $a $b $c $d))
  | "sample plane with policy", #[a,b,c,d,e] => `((Progred.Additive.squareSliceWith $a $b $c $d $e))
  | "review layer paths", #[total, queue, strategy] => `((Progred.Prelude.reviewLayerPaths $total $queue $strategy))
  | "layer queue preview", #[queue, paths, extent, radius, resolution] =>
    `((Progred.Prelude.layerQueuePreview $queue $paths $extent $radius $resolution))
  | "boundary layer schedule", #[cuts] => `((Progred.Additive.layerSlabsFromBoundaries $cuts))
  | "schedule layer count", #[schedule] => `((Progred.Additive.scheduleCount $schedule))
  | "sample scheduled levels", #[f, extent, intervals, policy, schedule, index, levels] =>
    `((Progred.Additive.sampleScheduledLevels $f $extent $intervals $policy $schedule $index $levels))
  | "sample plane levels", #[f, extent, z, intervals, policy, levels] =>
    `((Progred.Additive.squareSliceLevels $f $extent $z $intervals $policy $levels))
  | "ordered level contours", #[a] => `((Progred.Additive.levelContours $a))
  | "contour level at", #[a,b] => `((Progred.Additive.levelSliceAt $a $b))
  | "level path preview", #[a,b,c] => `((Progred.Prelude.levelPathPreview $a $b $c))
  | "invalid contour levels", #[msg] => `((Progred.Additive.invalidLevels $msg))
  | "Layer Schedule", #[] => `(Progred.Additive.LayerScheduleResult)
  | "Contour Levels", #[] => `(Progred.Additive.LevelSlicesResult)
  | "slice contours", #[a] => `((Progred.Additive.contours $a))
  | "scanline hatch", #[a, b, c, d] => `((Progred.Additive.infill $a $b $c $d))
  | "combine paths", #[a, b] => `((Progred.Additive.appendPaths $a $b))
  | "collect paths", #[a] => `((Progred.Additive.collectPaths $a))
  | "layer count", #[a, b, c] => `((Progred.Additive.layerCount $a $b $c))
  | "layer center", #[a, b, c, d] => `((Progred.Additive.layerCenter $a $b $c $d))
  | "invalid slice", #[a] => `((Progred.Additive.invalidSlice $a))
  | "Sampled Slice", #[] => `(Progred.Additive.SliceResult)
  | "slice path preview", #[a, b, c] => `((Progred.Prelude.slicePathPreview $a $b $c))
  | "ideal deposit preview", #[a, b, c, d] => `((Progred.Prelude.idealDepositPreview $a $b $c $d))
  | _, _ => suppliedPlanarReview name args


/-- What a function Lean supplies is, of its arguments. -/
private def suppliedCamReview (name : String) (args : Array Term) : M Term := do
  match name, args with
  | "world sweep group", #[d,p,r] => `((Progred.CAD.worldSweepGroup $d $p $r))
  | "indexed sweep group", #[d,p,r] => `((Progred.CAD.indexedSweepGroup $d $p $r))
  | "Sweep Group", #[] => `(Progred.CAD.SweepGroupAnswer)
  | "ideal timeline request", #[f,s,m,g,n] => `((Progred.Prelude.idealTimelineRequest $f $s $m $g $n))
  | "sweep review leaf", #[label,paths] => `((Progred.CamReview.leaf $label $paths))
  | "observed sweep review leaf", #[label,paths] => `((Progred.CamReview.observedLeaf $label $paths))
  | "observe producer", #[value] => `((Progred.Producer.unobserved $value))
  | "sweep review group", #[label,children] => `((Progred.CamReview.group $label $children))
  | "Sweep Review Tree", #[] => `(Progred.CamReview.AuthoredTree)
  | "grouped ideal timeline request", #[f,s,m,t,n] => `((Progred.Prelude.groupedIdealTimelineRequest $f $s $m $t $n))
  | "Sampled Raster Plan", #[] => `(Progred.CAD.RasterReview.Answer)
  | "sampled raster plan", #[f,s,r,o,d,floor,allowance,c,i] => `((Progred.CAD.RasterReview.sampledPlan $f $s $r $o $d $floor $allowance $c $i))
  | "checked raster levels", #[p,indices] => `((Progred.CAD.RasterReview.checkedSelection $p $indices))
  | "raster level paths", #[p,i] => `((Progred.CAD.RasterReview.levelPaths $p $i))
  | "raster plan summary", #[p] => `((Progred.CAD.RasterReview.describe $p))
  | _,_ => suppliedAdditive name args

def supplied (name : String) (args : Array Term) : M Term := do
  match name, args with
  | "add", #[a, b] => `(($a + $b))
  | "subtract", #[a, b] => `(($a - $b))
  | "multiply", #[a, b] => `(($a * $b))
  | "divide", #[a, b] => `(($a / $b))
  | "remainder", #[a, b] => `(($a % $b))
  | "equals", #[a, b] => `(($a == $b))
  | "less", #[a, b] => `((decide ($a < $b)))
  | "and", #[a, b] => `(($a && $b))
  | "or", #[a, b] => `(($a || $b))
  | "not", #[a] => `((!$a))
  | "if", #[c, t, e] => `((if $c then $t else $e))
  | "append", #[a, b] => `(($a ++ $b))
  | "length", #[l] => `((List.length $l))
  | "map", #[f, l] => `((List.map $f $l))
  | "filter", #[f, l] => `((List.filter $f $l))
  | "fold", #[f, s, l] => `((List.foldl $f $s $l))
  | "range", #[n] => `((List.range $n))
  | "show", #[v] => `((toString $v))
  | "Nat", #[] => `(Nat)
  | "Int", #[] => `(Int)
  | "Float", #[] => `(Float)
  | "ScalarExpr", #[] => `(Progred.Symbolic.Expr)
  | "FieldExpr", #[] => `(Progred.Symbolic.Field)
  | "field expression", #[f] => `((Progred.Symbolic.reify $f))
  | "analytic field preview", #[f,s,m,r] => `((Progred.Prelude.analyticFieldPreview $f $s $m $r))
  | "Text", #[] => `(String)
  | "Bool", #[] => `(Bool)
  | "List", #[a] => `((List $a))
  | "Function", #[a, b] => `(($a → $b))
  | "row", #[c] => `((Progred.Prelude.row $c))
  | "column", #[c] => `((Progred.Prelude.column $c))
  | "indent", #[c] => `((Progred.Prelude.indent $c))
  | "either", #[c] => `((Progred.Prelude.either $c))
  | "words", #[t] => `((Progred.Prelude.words $t))
  | "heading", #[n, t] => `((Progred.Prelude.heading $n $t))
  | "faint", #[t] => `((Progred.Prelude.faint $t))
  | "center", #[c] => `((Progred.Prelude.center $c))
  | "rule", #[] => `(Progred.Prelude.rule)
  | "pad", #[a, c] => `((Progred.Prelude.pad $a $c))
  | "panes", #[a, b] => `((Progred.Prelude.panes $a $b))
  | "border", #[c] => `((Progred.Prelude.border $c))
  | "part", #[l] => `((Progred.Prelude.part $l))
  | "field", #[v, l] => `((Progred.Prelude.field $v $l))
  | "number", #[v] => `((Progred.Prelude.number $v))
  | "count", #[v] => `((Progred.Prelude.count $v))
  | "content", #[v] => `((Progred.Prelude.content $v))
  | "repeat", #[t, n] => `((String.join (List.replicate $n $t)))
  | "hasField", #[v, l] => `((Progred.Prelude.hasField $v $l))
  | "isKind", #[v, k] => `((Progred.Prelude.isKind $v $k))
  | "elements", #[v] => `((Progred.Prelude.elements $v))
  | "head", #[l, d] => `((List.headD $l $d))
  | "tail", #[l] => `((List.tail $l))
  | "isEmpty", #[l] => `((List.isEmpty $l))
  | "nth", #[l, i, d] => `((List.getD $l $i $d))
  | "greater", #[a, b] => `((decide ($a > $b)))
  | "lessOrEqual", #[a, b] => `((decide ($a ≤ $b)))
  | "drawing", #[w, h, s] => `((Progred.Prelude.drawing $w $h $s))
  | "line", #[x1, y1, x2, y2, th, c] => `((Progred.Prelude.line $x1 $y1 $x2 $y2 $th $c))
  | "circle", #[x, y, r, c] => `((Progred.Prelude.circle $x $y $r $c))
  | "rect", #[x, y, w, h, c] => `((Progred.Prelude.rect $x $y $w $h $c))
  | "point", #[x, y] => `((Progred.Prelude.point $x $y))
  | "polygon", #[ps, c] => `((Progred.Prelude.polygon $ps $c))
  | "polyline", #[ps, th, c] => `((Progred.Prelude.polyline $ps $th $c))
  | "label", #[x, y, txt, sz, c] => `((Progred.Prelude.label $x $y $txt $sz $c))
  | "raster", #[x,y,w,h,cols,rows,rgba] => `((Progred.Prelude.raster $x $y $w $h $cols $rows $rgba))
  | "linked", #[tgt, sh] => `((Progred.Prelude.linked $tgt $sh))
  | "choice", #[fields, values, shape] => `((Progred.Prelude.choice $fields $values $shape))
  | "append item", #[fields, item, shape] => `((Progred.Prelude.appendItem $fields $item $shape))
  | "field key", #[field] => `((Progred.Prelude.fieldKey $field))
  | "random key", #[key, i] => `((Progred.Prelude.randomKey $key $i))
  | "random between", #[key, i, a, b] => `((Progred.Prelude.randomBetween $key $i $a $b))
  | "opacity", #[color, alpha] => `((Progred.Prelude.opacity $color $alpha))
  | "rgb", #[r, g, b] => `((Progred.Prelude.rgb $r $g $b))
  | "sin", #[x] => `((Float.sin $x))
  | "cos", #[x] => `((Progred.Symbolic.FieldMath.cosine $x))
  | "sqrt", #[x] => `((Float.sqrt $x))
  | "pi", #[] => `((3.141592653589793 : Float))
  | "neg", #[x] => `((-$x))
  | "toFloat", #[n] => `((Nat.toFloat $n))
  | "toNat", #[x] => `((Progred.Prelude.toNat $x))
  | "concat", #[ls] => `((List.flatten $ls))
  | "Value", #[] => `(Progred.Value)
  | "absolute", #[x] => `((Progred.Symbolic.FieldMath.absolute $x))
  | "minimum", #[a, b] => `((min $a $b))
  | "maximum", #[a, b] => `((Progred.Symbolic.HMaximum.maximum $a $b))
  | "implicit sphere", #[r] => `((Progred.CAD.sphere $r))
  | "implicit box", #[w, h, d] => `((Progred.CAD.cuboid $w $h $d))
  | "implicit union", #[a, b] => `((Progred.CAD.union $a $b))
  | "implicit intersection", #[a, b] => `((Progred.CAD.intersection $a $b))
  | "implicit difference", #[a, b] => `((Progred.CAD.difference $a $b))
  | "implicit translate", #[a, x, y, z] => `((Progred.CAD.translate $a $x $y $z))
  | "implicit preview", #[a, s, m, r] => `((Progred.Prelude.implicitPreview $a $s $m $r))
  | "machining preview", #[a, s, r, o, d, f, n, c, i] => `((Progred.Prelude.machiningPreview $a $s $r $o $d $f $n $c $i))
  | "machining preview request", #[a, s, r, o, d, f, n, c, i] => `((Progred.Prelude.machiningPreviewRequest $a $s $r $o $d $f $n $c $i))
  | "drawing layer", #[xs] => `((Progred.Prelude.drawingLayer $xs))
  | "machining code", #[a, s, r, o, d, f, n, c, i, feed, plunge, rpm] => `((Progred.Prelude.machiningCode $a $s $r $o $d $f $n $c $i $feed $plunge $rpm))
  | "maximum of", #[xs] => `((Progred.Symbolic.FieldMath.maximumOf $xs))
  | "point 3d", #[x, y, z] => `((Progred.CAD.Point.mk $x $y $z))
  | "unit vector", #[p] => `((Progred.CAD.Point.normalized $p))
  | "diagonal paths", #[s, n, k, d, r, e] => `((Progred.Prelude.diagonalPaths $s $n $k $d $r $e))
  | "knurl preview", #[f, s, r, m, p] => `((Progred.Prelude.knurlPreview $f $s $r $m $p))
  | "knurl preview request", #[f, s, r, m, p] => `((Progred.Prelude.knurlPreviewRequest $f $s $r $m $p))
  | "machining code with knurl", #[a, s, r, o, d, f, n, c, i, feed, plunge, rpm, p] => `((Progred.Prelude.machiningCodeWithKnurl $a $s $r $o $d $f $n $c $i $feed $plunge $rpm $p))
  | "knurled stock preview", #[f, s, r, m, p, n] => `((Progred.Prelude.knurledStockPreview $f $s $r $m $p $n))
  | "stock timeline request", #[f, s, r, m, p, n] => `((Progred.Prelude.stockTimelineRequest $f $s $r $m $p $n))
  | "knurled stock preview request", #[f, s, r, m, p, n] => `((Progred.Prelude.knurledStockPreviewRequest $f $s $r $m $p $n))
  | "ideal swept surface preview", #[f, s, r, m, p, n] => `((Progred.Prelude.idealSweptSurfacePreview $f $s $r $m $p $n))
  | "mono text", #[t, c] => `((Progred.Prelude.mono $t $c))
  | "linked mono text", #[t, c, a] => `((Progred.Prelude.linkedMono $t $c $a))
  | "disclose", #[title, body] => `((Progred.Prelude.disclose $title $body))
  | "Lean source projection", #[v] => `((Progred.Prelude.leanSourceProjection $v))
  | "indexed machining program", #[a, s, r, o, d, f, n, c, i, feed, plunge, rpm, p] => `((Progred.Prelude.indexedMachiningProgram $a $s $r $o $d $f $n $c $i $feed $plunge $rpm $p))
  | "invalid machining program", #[msg] => `((Progred.Prelude.invalidMachiningProgram $msg))
  | "Machining Program", #[] => `(Progred.CAD.ProgramResult)
  | "apply", #[f, a] => `(($f $a))
  | "apply two", #[f, a, b] => `(($f $a $b))
  | "ball tip", #[p, n, r, e] => `((Progred.CAD.ballTip $p $n $r $e))
  | "checked toolpaths", #[rows] => `((Progred.CAD.checkedRows $rows))
  | "invalid toolpaths", #[msg] => `((Progred.CAD.invalidRows $msg))
  | "Point 3D", #[] => `(Progred.CAD.Point)
  | "Toolpaths", #[] => `(Progred.CAD.PathAnswer)
  | _, _ => suppliedCamReview name args

variable (doc : Document) (lib : Library)

def cellsOf : Option Value → List CellId
  | some (.list items) => items.toList.filterMap fun (_, v) => match v with | .cell c => some c | _ => none
  | _ => []

private def selected (at_ : Where) : M Bool := do
  let some path := (← get).focus | return false
  return at_ == some path

/-- A missing sibling can still leave the selected argument constrained.
Ordinary evaluation and referenced definitions require all arguments. -/
private def missing (at_ : Where) (n : Nat) (message : String) : M Term := do
  if ← selected at_ then return ← `(?$(mkIdent `focus))
  if at_.isSome && (← get).focus.isSome then return ← `(?_)
  fail n message

/-- Carry a separate stored source path while preserving diagnostic numbering
and picker sites exactly. A detached expression has no stored owner. -/
private structure ProducerCursor where
  owner : CellId
  reversedSteps : TreePath

private def sourceInto (source : Option ProducerCursor) (step : TreeStep) : Option ProducerCursor :=
  source.map fun loc => {loc with reversedSteps := step::loc.reversedSteps}

private def cellTerm (c : CellId) : M Term := do
  let hi : Term := ⟨Syntax.mkNumLit (toString c.hi.toNat)⟩
  let lo : Term := ⟨Syntax.mkNumLit (toString c.lo.toNat)⟩
  `(Progred.CellId.mk $hi $lo)

private def treeStepTerm (step : TreeStep) : M Term := do
  match step with
  | .key c => `(Progred.TreeStep.key $(← cellTerm c))
  | .element p =>
    let bytes : Array Term := p.val.toArray.map fun b => ⟨Syntax.mkNumLit (toString b.toNat)⟩
    `(Progred.TreeStep.element ⟨[$bytes,*], by decide⟩)

/-- The compiler supplies this metadata only for an explicit capture call
in its stored definition, not an arbitrary runtime value/fallback. -/
private def captureTerm (source : Option ProducerCursor) (value : Term) : M Term := do
  let some loc := source | return ← `(Progred.Producer.unobserved $value)
  let owner ← cellTerm loc.owner
  let steps ← loc.reversedSteps.reverse.toArray.mapM treeStepTerm
  `(Progred.Producer.capture ⟨.cell $owner, [$steps,*]⟩ $value)

mutual

/-- A value as a Lean term. `bound` are the parameters in scope. -/
private partial def termAtCore (bound : List CellId) (at_ : Where) (source : Option ProducerCursor) (v : Value) : M Term := do
  checkNativeScope doc lib
  if ← selected at_ then return ← `(?$(mkIdent `focus))
  let n ← node at_
  let tagged (t : Term) : Term := ⟨Run.tagOuter n t.raw⟩
  match v with
  | .cell c =>
    if bound.contains c then return tagged (ident "p_" c)
    match ← nativeLookup doc lib c n with
    | none => fail n s!"{doc.shown lib c} has no definition"
    | some d =>
      if d.kind? == some Kinds.lambda || d.kind? == some Kinds.valueWrapper then
        let s ← get
        if s.defining.head? == some c then
          -- The definition being made, within itself.
          modify fun s => { s with recursive := c :: s.recursive }
        else if s.defining.contains c then
          fail n s!"{doc.shown lib c} is defined by way of another definition that uses it, which isn't supported yet"
        else defineCore c d
        return tagged (ident "d_" c)
      else if d.kind? == some Kinds.leanFunction then
        -- A supplied function, as a value: a function of its parameters.
        match Builtin.function? c with
        | some f =>
          let params := f.params.map fun (p, _) => ident "p_" p
          let body ← supplied f.name (params.map fun (p : Ident) => (⟨p.raw⟩ : Term)).toArray
          if params.isEmpty then return tagged body
          return tagged (← `(fun $(params.toArray)* => $body))
        | none => fail n s!"{doc.shown lib c} isn't a function Lean supplies"
      else
        if (← get).defining.contains c then
          fail n s!"{doc.shown lib c} refers to itself in a circle"
        else
          match d with
          | .record (.cons l _ _ .nil) =>
            if l == Kinds.name then fail n s!"{doc.shown lib c} is only a name: it has no value"
            else
              modify fun s => { s with defining := c :: s.defining }
              let r ← termAtCore bound (into at_ [.follow]) none d
              modify fun s => { s with defining := s.defining.erase c }
              return r
          | _ =>
            modify fun s => { s with defining := c :: s.defining }
            let r ← termAtCore bound (into at_ [.follow]) none d
            modify fun s => { s with defining := s.defining.erase c }
            return r
  | .blob _ => fail n "a blob isn't an expression"
  | .list items => do
    let parts ← items.toList.mapM fun (p, x) => termAtCore bound (into at_ [.element p]) (sourceInto source (.element p)) x
    return tagged (← `([$(parts.toArray),*]))
  | .record _ =>
    if let some s := v.text? then return tagged ⟨Syntax.mkStrLit s⟩
    if let some k := v.u64? then return tagged ⟨Syntax.mkNumLit (toString k)⟩
    if let some x := v.f64? then
      return tagged (← `((Float.ofBits $(⟨Syntax.mkNumLit (toString x.toBits.toNat)⟩))))
    if v.literal? Kinds.bool == some [1] then return tagged (← `(true))
    if v.literal? Kinds.bool == some [0] then return tagged (← `(false))
    match v.kind? with
    | some k =>
      if k == Kinds.lambda then
        let params := cellsOf (v.field? Kinds.params)
        let bodyAt := into at_ [.key Kinds.body]
        let body ← match v.field? Kinds.body with
          | none => missing bodyAt n "a lambda needs a body"
          | some b => termAtCore (params ++ bound) bodyAt (sourceInto source (.key Kinds.body)) b
        let body ← match v.field? Kinds.returns with
          | some r => do
            let type ← termAtCore bound (into at_ [.key Kinds.returns]) (sourceInto source (.key Kinds.returns)) r
            `(($body : $type))
          | none => pure body
        if params.isEmpty then return tagged body
        let binders ← params.mapM fun p => do
          match ← paramTypeCore bound p with
          | some type => `(Lean.Parser.Term.funBinder| ($(ident "p_" p) : $type))
          | none => `(Lean.Parser.Term.funBinder| $(ident "p_" p):ident)
        return tagged (← `(fun $(binders.toArray)* => $body))
      else if k == Kinds.let_ then
        match v.field? Kinds.binding, v.field? Kinds.value, v.field? Kinds.body with
        | some (.cell b), some val, some bod =>
          let valTerm ← termAtCore bound (into at_ [.key Kinds.value]) (sourceInto source (.key Kinds.value)) val
          let bodTerm ← termAtCore (b :: bound) (into at_ [.key Kinds.body]) (sourceInto source (.key Kinds.body)) bod
          match ← paramTypeCore bound b with
          | some type => return tagged (← `(let $(ident "p_" b) : $type := $valTerm; $bodTerm))
          | none => return tagged (← `(let $(ident "p_" b) := $valTerm; $bodTerm))
        | none, _, _ => fail n "a let needs a binding"
        | some (.cell _), none, _ => fail n "a let needs a value"
        | some (.cell _), some _, none => fail n "a let needs a body"
        | some _, _, _ => fail n "a let's binding must be a cell"
      else if k == Kinds.call then callAtCore bound at_ source n v
      else if k == Kinds.valueWrapper then
        match v.field? Kinds.value with
        | some x => termAtCore bound (into at_ [.key Kinds.value]) (sourceInto source (.key Kinds.value)) x
        | none => fail n "this has no value yet"
      else if k == Kinds.evaluation then
        match v.field? Kinds.expression with
        | some x => termAtCore bound (into at_ [.key Kinds.expression]) (sourceInto source (.key Kinds.expression)) x
        | none => fail n "an evaluation needs an expression"
      else fail n s!"a {doc.shown lib k} isn't an expression"
    | none => fail n "a record isn't an expression"

/-- A call: its function applied to its arguments, in the order of the
function's parameters. -/
private partial def callAtCore (bound : List CellId) (at_ : Where) (source : Option ProducerCursor) (n : Nat) (v : Value) : M Term := do
  let tagged (t : Term) : Term := ⟨Run.tagOuter n t.raw⟩
  match v.field? Kinds.function with
  | none => fail n "a call needs a function"
  | some fn =>
    let target : Option (CellId × Value) ← match fn with
      | .cell c => (fun found => found.map (fun d => (c,d))) <$> nativeLookup doc lib c n
      | _ => pure none
    let params := match target with
      | some (_, d) => cellsOf (d.field? Kinds.params)
      | none => []
    let args ← params.mapM fun p =>
      match v.field? p with
      | some a =>
        if Builtin.labelParams.contains p then
          -- A field's label is the cell itself: its id goes across.
          match a with
          | .cell c => pure (⟨Syntax.mkStrLit c.hex⟩ : Term)
          | _ => fail n s!"{doc.shown lib p} takes a field's label"
        else termAtCore bound (into at_ [.key p]) (sourceInto source (.key p)) a
      | none => missing (into at_ [.key p]) n s!"no {doc.shown lib p} given"
    match target with
    | some (c, d) =>
      if d.kind? == some Kinds.leanFunction then
        match Builtin.function? c with
        | some f =>
          if c == (cell! "d770530b658843f487f39d662deedd0f") then
            match args with
            | [value] => return tagged (← captureTerm source value)
            | _ => fail n "observe producer takes one value"
          return tagged (← supplied f.name args.toArray)
        | none => fail n s!"{doc.shown lib c} isn't a function Lean supplies"
      else
        let f ← termAtCore bound (into at_ [.key Kinds.function]) (sourceInto source (.key Kinds.function)) fn
        return tagged (← `(($f $(args.toArray)*)))
    | none =>
      let f ← termAtCore bound (into at_ [.key Kinds.function]) (sourceInto source (.key Kinds.function)) fn
      return tagged f

/-- A parameter's type, if its definition gives one. -/
private partial def paramTypeCore (bound : List CellId) (p : CellId) : M (Option Term) := do
  match (← nativeLookup doc lib p).bind (·.field? Kinds.type_) with
  | some type => return some (← termAtCore bound none none type)
  | none => return none

/-- A cell's definition as a Lean definition, elaborated once, before what
uses it. One that refers to itself is a `partial def`, which needs its
parameters' types and what it returns. -/
private partial def defineCore (c : CellId) (d : Value) : M Unit := do
  if (← get).defined.contains c then return
  modify fun s => { s with defining := c :: s.defining }
  let source : Option ProducerCursor := if (doc.definition? c).isSome then some ⟨c,[]⟩ else none
  let body ← termAtCore [] none source d
  let command ←
    if (← get).recursive.contains c then
      let params := cellsOf (d.field? Kinds.params)
      let types ← params.mapM fun p => paramTypeCore [] p
      let returns ← match d.field? Kinds.returns with
        | some r => some <$> termAtCore [] none (sourceInto source (.key Kinds.returns)) r
        | none => pure none
      match returns, d.field? Kinds.body, d.kind? == some Kinds.lambda && types.all (·.isSome) with
      | some returns, some b, true =>
        let inner ← termAtCore params none (sourceInto source (.key Kinds.body)) b
        let binders ← (params.zip types).mapM fun (p, type) =>
          `(Lean.Parser.Term.bracketedBinderF| ($(ident "p_" p) : $(type.getD ⟨.missing⟩)))
        `(command| partial def $(ident "d_" c) $(binders.toArray)* : $returns := $inner)
      | _, _, _ =>
        fail 0 s!"{doc.shown lib c} refers to itself, so its parameters and what it returns need types"
    else `(command| def $(ident "d_" c) := $body)
  modify fun s =>
    { s with commands := s.commands.push command, defined := c :: s.defined, defining := s.defining.erase c }

end

/-- Keep the public source conversion helpers rooted in a fresh exact
scope. Recursive implementations alone can reuse the private cached
scope, so passing a prior State to another document is not permission. -/
def termAt (bound : List CellId) (at_ : Where) (source : Option ProducerCursor) (v : Value) : M Term := do
  let scope := PortableOwnership.classify doc lib
  beginScope scope
  termAtCore scope.document scope.library bound at_ source v

def callAt (bound : List CellId) (at_ : Where) (source : Option ProducerCursor) (n : Nat) (v : Value) : M Term := do
  let scope := PortableOwnership.classify doc lib
  beginScope scope
  callAtCore scope.document scope.library bound at_ source n v

def paramType (bound : List CellId) (p : CellId) : M (Option Term) := do
  let scope := PortableOwnership.classify doc lib
  beginScope scope
  paramTypeCore scope.document scope.library bound p

def define (c : CellId) (d : Value) : M Unit := do
  let scope := PortableOwnership.classify doc lib
  beginScope scope
  let _ ← nativeLookup scope.document scope.library c
  defineCore scope.document scope.library c d

def termWithScope (scope : PortableOwnership.Scope) (bound : List CellId) (at_ : Where) (v : Value) : M Term := do
  beginScope scope
  termAtCore scope.document scope.library bound at_ none v

/-- Existing completion/diagnostic interface deliberately supplies no source
for a detached term. Named definitions establish their own stored owner. -/
def term (bound : List CellId) (at_ : Where) (v : Value) : M Term :=
  termWithScope (PortableOwnership.classify doc lib) bound at_ v

def call (bound : List CellId) (at_ : Where) (n : Nat) (v : Value) : M Term := do
  let scope := PortableOwnership.classify doc lib
  beginScope scope
  callAtCore scope.document scope.library bound at_ none n v

/-- A preclassified scope carries the *same* immutable document/library
view as its semantic lookup policy, rather than accepting an unrelated
caller-provided document with a borrowed allow-list. -/
def convertWithScope (scope : PortableOwnership.Scope) (expression : Value) :
    Except Failure (Array Syntax × Syntax × Array Where) :=
  match Unhygienic.run ((termWithScope scope [] (some []) expression).run {}).run with
  | .ok (t, s) => .ok (s.commands, t.raw, s.nodes)
  | .error f => .error f

/-- An expression as Lean: the definitions it needs, in order, its term,
and where each numbered node's value is; or what's wrong with it. -/
def convert (expression : Value) : Except Failure (Array Syntax × Syntax × Array Where) :=
  convertWithScope (PortableOwnership.classify doc lib) expression

def layerWithScope (scope : PortableOwnership.Scope) (expression : Value) : Except Failure (Array Syntax × Syntax) :=
  let made : M Term := do
    let shapes ← termWithScope scope [] none expression
    `(Progred.Prelude.layerOutput $shapes)
  match Unhygienic.run (made.run {}).run with
  | .ok (t, s) => .ok (s.commands, t.raw)
  | .error f => .error f

/-- A drawing layer produces a pure typed request or ordinary drawing values.
The outside evaluator, not authored code, chooses how to fulfill the request. -/
def layer (expression : Value) : Except Failure (Array Syntax × Syntax) :=
  layerWithScope (PortableOwnership.classify doc lib) expression

def functionWithScope (scope : PortableOwnership.Scope) (projection : Value) : Except Failure (Array Syntax × Syntax) :=
  let made : M Term := do
    let f ← termWithScope scope [] none projection
    `(($f : Progred.Value → Progred.Value))
  match Unhygienic.run (made.run {}).run with
  | .ok (t, s) => .ok (s.commands, t.raw)
  | .error f => .error f

/-- A projection that's a function, as Lean: the definitions it needs, and
its term, a function from a record to its layout. -/
def function (projection : Value) : Except Failure (Array Syntax × Syntax) :=
  functionWithScope (PortableOwnership.classify doc lib) projection

/-- Every evaluation's expression in a document. -/
def expressions : List Value :=
  ((doc.root.map Display.expressionsIn).getD [] ++ doc.cells.toList.flatMap fun (_, v) => Display.expressionsIn v).eraseDups

end Progred.Skinny
