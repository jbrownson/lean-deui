import Progred.Toolpaths

/-! Specialized ideal spherical-sweep union. The pure semantics are the
existing sweptVolume/removeSweeps; bounds accelerate the actual Float
residual operations, not an assumed signed-distance field. No shank,
fixture, roughing path, controller state, or collision validation. -/
namespace Progred.CAD.IdealSweep
open Progred.CAD

def coordinateLimit : Float := 1000000

def boundedPoint (p : Point) : Bool :=
  [p.x,p.y,p.z].all (fun x => finite x && decide (x.abs ≤ coordinateLimit))

structure Prepared where
  sweep : BallSweep
  delta : Point
  denominator : Float
  centre : Point
  ordinal : Nat

def Prepared.of (s : BallSweep) (ordinal : Nat) : Prepared :=
  let a := s.centres.start
  let b := s.centres.stop
  let d := b.add (a.scale (-1))
  ⟨s,d,d.dot d,(a.add b).scale 0.5,ordinal⟩

/-- Identical operation order to Point.segmentDistanceSquared; only
query-independent operations are hoisted. -/
def Prepared.at (s : Prepared) (p : Point) : Float :=
  let q := p.add (s.sweep.centres.start.scale (-1))
  let t := if s.denominator > 0 then max 0 (min 1 ((q.dot s.delta)/s.denominator)) else 0
  let d := q.add (s.delta.scale (-t))
  Float.sqrt (d.dot d) - s.sweep.radius

theorem Prepared.at_of (s : BallSweep) (i : Nat) (p : Point) :
    (Prepared.of s i).at p = s.field p.x p.y p.z := by
  cases p
  rfl

structure Bounds where
  startLo : Point
  startHi : Point
  motionLo : Point
  motionHi : Point
  radius : Float

def pointMin (a b : Point) : Point := ⟨min a.x b.x,min a.y b.y,min a.z b.z⟩
def pointMax (a b : Point) : Point := ⟨max a.x b.x,max a.y b.y,max a.z b.z⟩

/-- Since the reference clamps t to [0,1], each computed delta*(-t)
lies in these per-axis numeric bounds. -/
def Bounds.of (s : Prepared) : Bounds :=
  let a := s.sweep.centres.start
  let neg := s.delta.scale (-1)
  let zero : Point := ⟨0,0,0⟩
  ⟨a,a,pointMin zero neg,pointMax zero neg,s.sweep.radius⟩

def Bounds.join (a b : Bounds) : Bounds :=
  ⟨pointMin a.startLo b.startLo,pointMax a.startHi b.startHi,
   pointMin a.motionLo b.motionLo,pointMax a.motionHi b.motionHi,max a.radius b.radius⟩

/-- Under the guarded finite range, rounded addition and multiplication
are monotone. This bounds actual computed residuals, avoiding an arbitrary
epsilon. An unexpected inverted interval conservatively contributes zero.
The IEEE monotonicity argument is tested against the flat Float reference;
it is not claimed as a proved Lean Float runtime theorem. -/
def lowerAbs (p lo hi motionLo motionHi : Float) : Float :=
  let a := (p + (-hi)) + motionLo
  let b := (p + (-lo)) + motionHi
  if a ≤ b then
    if a > 0 then a else if b < 0 then -b else 0
  else 0

def Bounds.lower (b : Bounds) (p : Point) : Float :=
  let d : Point :=
    ⟨lowerAbs p.x b.startLo.x b.startHi.x b.motionLo.x b.motionHi.x,
     lowerAbs p.y b.startLo.y b.startHi.y b.motionLo.y b.motionHi.y,
     lowerAbs p.z b.startLo.z b.startHi.z b.motionLo.z b.motionHi.z⟩
  Float.sqrt (d.dot d) - b.radius

inductive Tree where
  | leaf (bounds : Bounds) (segments : List Prepared)
  | branch (bounds : Bounds) (left right : Tree)

def Tree.bounds : Tree → Bounds
  | .leaf b _ => b
  | .branch b _ _ => b

def boundsFor (head : Prepared) (tail : List Prepared) : Bounds :=
  tail.foldl (fun b s => b.join (Bounds.of s)) (Bounds.of head)

def axis (b : Bounds) : Nat :=
  let dx := b.startHi.x-b.startLo.x
  let dy := b.startHi.y-b.startLo.y
  let dz := b.startHi.z-b.startLo.z
  if dx ≥ dy && dx ≥ dz then 0 else if dy ≥ dz then 1 else 2

def coordinate (i : Nat) (p : Point) : Float :=
  if i == 0 then p.x else if i == 1 then p.y else p.z

def ordered (i : Nat) (a b : Prepared) : Bool :=
  let x := coordinate i a.centre
  let y := coordinate i b.centre
  if x < y then true else if y < x then false else decide (a.ordinal ≤ b.ordinal)

/-- Finite fuel only stops subdivision, never drops sweeps. Spatial order
affects visit order, not the original stable ordinal used for equal min. -/
def buildTree : Nat → List Prepared → Option Tree
  | _, [] => none
  | 0, head :: tail => some (.leaf (boundsFor head tail) (head :: tail))
  | fuel+1, head :: tail =>
    let all := head :: tail
    let b := boundsFor head tail
    if all.length ≤ 8 then some (.leaf b all)
    else
      let sorted := all.mergeSort (ordered (axis b))
      let mid := sorted.length/2
      match buildTree fuel (sorted.take mid), buildTree fuel (sorted.drop mid) with
      | some l, some r => some (.branch b l r)
      | _,_ => some (.leaf b all)

structure Best where
  value : Float
  ordinal : Option Nat

def Best.add (best : Best) (s : Prepared) (p : Point) : Best :=
  let v := s.at p
  if v < best.value then ⟨v,some s.ordinal⟩
  else if v ≤ best.value ∧ best.value ≤ v then
    match best.ordinal with
    | none => ⟨v,some s.ordinal⟩
    | some i => if s.ordinal < i then ⟨v,some s.ordinal⟩ else best
  else best

/-- Strict lower > incumbent prune preserves equal-valued first min
including signed-zero ties even after spatial reordering. -/
def Tree.walk (tree : Tree) (p : Point) (lower : Float) (best : Best) : Best :=
  if lower > best.value then best
  else
    match tree with
    | .leaf _ items => items.foldl (fun acc s => acc.add s p) best
    | .branch _ l r =>
      let a := l.bounds.lower p
      let b := r.bounds.lower p
      if a ≤ b then r.walk p b (l.walk p a best)
      else l.walk p a (r.walk p b best)
termination_by structural tree

/-- Separate sign query: max(base,-sweep) ≤ 0 retains the exact cutter
boundary; only a strictly negative cutter field removes the point. -/
def Tree.hasNegative (tree : Tree) (p : Point) (lower : Float) : Bool :=
  if lower ≥ 0 then false
  else
    match tree with
    | .leaf _ items => items.any (fun s => decide (s.at p < 0))
    | .branch _ l r =>
      let a := l.bounds.lower p
      let b := r.bounds.lower p
      if a ≤ b then l.hasNegative p a || r.hasNegative p b
      else r.hasNegative p b || l.hasNegative p a
termination_by structural tree

def rowSweeps (axis : ToolAxis) (rows : Rows) (radius : Float) : List (List BallSweep) :=
  rows.map (fun row => orientedSweeps axis [row] radius)

theorem rowSweeps_flatten (axis : ToolAxis) (rows : Rows) (radius : Float) :
    (rowSweeps axis rows radius).flatten = orientedSweeps axis rows radius := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    change orientedSweeps axis [row] radius ++ (rowSweeps axis rest radius).flatten =
      orientedSweeps axis (row :: rest) radius
    rw [ih]
    exact (orientedSweeps_append axis [row] rest radius).symm

structure SweepRows where
  private mk ::
  rows : List (List BallSweep)
  sweeps : List BallSweep

structure Volume where
  private mk ::
  source : SweepRows
  tree : Option Tree

def Volume.sweeps (v : Volume) : List BallSweep := v.source.sweeps

def faces : List Face := [.top,.bottom,.right,.left,.front,.back]

/-- Validate and prepare the actual world row data once. Browser Worker
needs only this data, not the native tree. Native fallback builds a tree
only when requested. -/
@[noinline] def prepareRows (paths : PathAnswer) (radius : Float) : Except String SweepRows := do
  let rows ← paths
  let rows ← checkedRows rows
  if !finite radius || !(radius > 0) || radius > coordinateLimit then
    throw "Invalid ideal swept-ball radius"
  if rows.length*6 > 4096 then throw "Ideal swept volume exceeds row budget"
  let localCount := rows.foldl (fun n row =>
    n + (if row.isEmpty then 0 else max 1 (row.length-1))) 0
  if localCount*6 > 100000 then throw "Ideal swept volume exceeds segment budget"
  let mut groups : List (List BallSweep) := []
  for face in faces do
    let g ← OrientedPaths.ofIndexed face rows
    groups := groups ++ rowSweeps g.axis g.rows radius
  let sweeps := groups.flatten
  if sweeps.length > 100000 then throw "Ideal swept volume exceeds segment budget"
  if !sweeps.all (fun s => boundedPoint s.centres.start && boundedPoint s.centres.stop) then
    throw "Ideal swept volume exceeds finite coordinate budget"
  return ⟨groups,sweeps⟩

/-- Concrete immutable volume; no eta-expanded construction per ray. -/
@[noinline] def SweepRows.build (rows : SweepRows) : Volume := Id.run do
  let mut prepared : Array Prepared := #[]
  for s in rows.sweeps do
    prepared := prepared.push (Prepared.of s prepared.size)
  return ⟨rows,buildTree 32 prepared.toList⟩

def prepare (paths : PathAnswer) (radius : Float) : Except String Volume :=
  (prepareRows paths radius).map SweepRows.build

def Volume.raw (v : Volume) (p : Point) : Float :=
  if !boundedPoint p then (sweptVolume v.sweeps).at p
  else
    match v.tree with
    | none => 1/0
    | some t => (t.walk p (t.bounds.lower p) ⟨1/0,none⟩).value

/-- Exact CSG value; when every cutter is irrelevant to max(base,-min),
return base without evaluating a fictitious distance to far-away cuts. -/
def Volume.at (v : Volume) (base : Field) (p : Point) : Float :=
  let b := base.at p
  if !finite b || !boundedPoint p then max b (-((sweptVolume v.sweeps).at p))
  else
    match v.tree with
    | none => b
    | some t =>
      let best := t.walk p (t.bounds.lower p) ⟨-b,none⟩
      match best.ordinal with
      | none => b
      | some _ => max b (-best.value)

def Volume.field (v : Volume) (base : Field) : Field :=
  fun x y z => v.at base ⟨x,y,z⟩

def Volume.contains (v : Volume) (base : Field) (p : Point) : Bool :=
  let b := base.at p
  if !finite b || !boundedPoint p then decide ((removeSweeps base v.sweeps).at p ≤ 0)
  else if b > 0 then false
  else
    match v.tree with
    | none => true
    | some t => !t.hasNegative p (t.bounds.lower p)

/-- Compact binary actual world sweeps for optional browser worker. The
typed document retains ordinary path values, not a native tree or tape. -/
def pushBits (b : ByteArray) (v : UInt64) : ByteArray := Id.run do
  let mut out := b
  for n in [:8] do
    out := out.push ((v >>> (8*n).toUInt64).toNat.toUInt8)
  return out

def pushPoint (b : ByteArray) (p : Point) : ByteArray :=
  pushBits (pushBits (pushBits b p.x.toBits) p.y.toBits) p.z.toBits

def SweepRows.pack (v : SweepRows) : ByteArray :=
  v.sweeps.foldl (fun b s =>
    pushBits (pushPoint (pushPoint b s.centres.start) s.centres.stop) s.radius.toBits) ByteArray.empty

def SweepRows.rowCounts (v : SweepRows) : Array Nat :=
  v.rows.toArray.map List.length

/-- Validate general ordered world sweeps, without imposing setup symmetry. -/
def prepareWorldRows (rows : List (List BallSweep)) : Except String SweepRows := do
  if rows.length > 4096 || rows.foldl (fun n row => n+row.length) 0 > 100000 then
    throw "World swept volume exceeds row/segment budget"
  let flat := rows.flatten
  if !flat.all (fun s =>
      boundedPoint s.centres.start && boundedPoint s.centres.stop &&
      finite s.radius && decide (0 < s.radius ∧ s.radius ≤ coordinateLimit)) then
    throw "Invalid finite world sweep"
  return ⟨rows,flat⟩

def prepareOriented (groups : List (OrientedPaths × Float)) : Except String SweepRows := do
  if groups.length > 4096 then throw "World swept volume exceeds group budget"
  let mut rows : List (List BallSweep) := []
  let mut count : Nat := 0
  for (g,radius) in groups do
    if !finite radius || !(0 < radius ∧ radius ≤ coordinateLimit) then throw "Invalid ball radius"
    let checked ← checkedRows g.rows
    if rows.length+checked.length > 4096 then throw "World swept volume exceeds row budget"
    count := count+checked.foldl (fun n row => n+(if row.isEmpty then 0 else max 1 (row.length-1))) 0
    if count > 100000 then throw "World swept volume exceeds segment budget"
    rows := rows ++ rowSweeps g.axis checked radius
  prepareWorldRows rows

def prefixRows {α : Type} : List (List α) → Nat → List (List α)
  | [],_ => []
  | row::rest,n => row.take n :: prefixRows rest (n-row.length)

theorem prefixRows_flatten {α : Type} (rows : List (List α)) (n : Nat) :
    (prefixRows rows n).flatten = rows.flatten.take n := by
  induction rows generalizing n with
  | nil => simp [prefixRows]
  | cons row rest ih =>
    simp [prefixRows,List.take_append,ih]

def SweepRows.prefix (r : SweepRows) (n : Nat) : SweepRows :=
  let rows := prefixRows r.rows n
  ⟨rows,rows.flatten⟩

theorem SweepRows.prefix_sweeps (r : SweepRows) (n : Nat) :
    (r.prefix n).sweeps = r.rows.flatten.take n := prefixRows_flatten r.rows n

end Progred.CAD.IdealSweep
