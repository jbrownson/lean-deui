import Progred.CamExport
import Progred.Slicing
import Lean.Data.Json

/-! Read-only fixture acceptance through the actual edited GID and its
authored Lean functions. No writes, alternate puzzle/geometry solver,
or fixture-specific logic in the editor implementation. Stable IDs select
the exact fixture fields and function cells, not matching labels. -/
open Progred Lean
namespace Progred.WasmDomainChecks

private def idOf (hex : String) : IO CellId :=
  match CellId.ofHex? hex with
  | some id => pure id
  | none => throw (IO.userError s!"Invalid fixture id {hex}")

private def rootOf (doc : Document) : IO Value :=
  match doc.root with
  | some v => pure v
  | none => throw (IO.userError "Missing fixture root")

private def fieldOf (v : Value) (hex : String) : IO Value := do
  let id ← idOf hex
  match v.field? id with
  | some x => pure x
  | none => throw (IO.userError s!"Missing fixture field {hex}")

private def elements (v : Value) : IO (List Value) :=
  match v with
  | .list xs => pure (xs.toList.map Prod.snd)
  | _ => throw (IO.userError "Expected list in fixture")

private def natOf (v : Value) : IO Nat :=
  match v.u64? with
  | some n => pure n.toNat
  | none => throw (IO.userError "Expected natural in fixture")

private def cellOf (v : Value) : IO CellId :=
  match v with
  | .cell c => pure c
  | _ => throw (IO.userError "Expected cell reference in fixture")

private def wrapper (doc : Document) (hex : String) : IO Value := do
  let id ← idOf hex
  let some v := doc.cells.get? id | throw (IO.userError s!"Missing value cell {hex}")
  let some x := v.field? Kinds.value | throw (IO.userError s!"Missing value {hex}")
  return x

private def arrow (a b : Expr) : Expr := .forallE .anonymous a b .default
private def listType (a : Expr) : Expr := mkApp (mkConst ``List [.zero]) a

/-- Compile the actual authored function by identity. For Value arguments
the runtime closure is applied to actual document values, not converted
into fake Skinny expression literals. -/
private unsafe def typedFunction (rt : Run.Runtime) (doc : Document) (hex : String)
    (α : Type) (type : Expr) : IO α := do
  let id ← idOf hex
  match Skinny.convert doc Builtin.library (.cell id) with
  | .error e => throw (IO.userError e.message)
  | .ok (commands, term, _) =>
    match ← rt.typed α type commands term with
    | .ok v => return v
    | .error ps => throw (IO.userError (String.intercalate "\n" (ps.map (·.message))))

private def rowIds : List String :=
  ["4c945cf658591bc62b5d5fdf5329741a", "f477941e5ae7cc369e1694cb1b911b60",
   "65187570597f9a7db04cb5b1292cf7d0", "6376dc58526dbef0ab9aacafa46148ce",
   "7312f4830a551ac5f29ce400f2f91a77", "27c03a76b672519db3c6c781e72122a5",
   "28ea2fd15a5f3623bd83652f36ab012e"]

private def colIds : List String :=
  ["c4e2aff90c6e7c5246862a31cf2b2808", "4f1c2b4d3d2f9478c9bdff43327c6e50",
   "41d227da54fdb3d6a6a9c04937fb6f24", "69cf0ebd08f0fbb9714a79273500b013",
   "2b96272834861faa362122feb251657f", "262f76085d195e0530982ae9c3c4d3c8",
   "ddd9378e42e2f5d84dc86456383fdf24"]

private def naturals (v : Value) : IO (List Nat) := do
  let xs ← elements v
  xs.mapM natOf

unsafe def checkNonogram (rt : Run.Runtime) (doc : Document) : IO Json := do
  let root ← rootOf doc
  let rows ← rowIds.mapM (fieldOf root)
  let board ← rows.mapM fun row => colIds.mapM fun col => do natOf (← fieldOf row col)
  let rowClues ← rows.mapM fun row => do naturals (← fieldOf row "5ef70db8102f38b44f44a9eb7e90895d")
  let clues ← fieldOf root "dbf716e68c1a2449607893eb841f7e22"
  let colClues ← colIds.mapM fun col => do naturals (← fieldOf clues col)
  -- Only extract stored data and transpose. The solver is the fixture's
  -- actual authored "statuses" function, including runs/completions.
  let columns := (List.range 7).map fun i => board.map (·.getD i 0)
  let nats := listType (mkConst ``Nat)
  let matrix := listType nats
  let statuses ← typedFunction rt doc "01b922e8ce57d53485588df93d9640bd"
    (List (List Nat) → List (List Nat) → List Nat) (arrow matrix (arrow matrix nats))
  let ss := statuses (board ++ columns) (rowClues ++ colClues)
  let complete := (ss.filter (· == 1)).length
  let contradictions := (ss.filter (· == 2)).length
  let marksOK := board.length == 7 && board.all (fun row => row.length == 7 && row.all (· ≤ 2))
  return Json.mkObj [
    ("verified", toJson (ss.length == 14 && ss.all (· ≤ 2) && marksOK)),
    ("a1", toJson ((board.headD []).headD 0)), ("board", toJson board),
    ("statuses", toJson ss), ("complete", toJson complete),
    ("contradictions", toJson contradictions)]

private def claimIds : List String :=
  ["7c7348ae4344ab698b2568d6d21bc994","959a28bd95ad1bc2b842e89626e8f026",
   "7003035470f3c648a8e671eba48ff482"]
private def observationIds : List String :=
  ["29da9ddc7bf76a00194f3da0fc995ce4","32a14a9589a3b447e2a77cc23492d0c6",
   "28d8e46f207c8bb939c1a6db386929a8","c74dda67611fe5b3ca57c6c340994d65"]

unsafe def checkEvidence (rt : Run.Runtime) (doc : Document) : IO Json := do
  let root ← rootOf doc
  let claims ← claimIds.mapM (fieldOf root)
  let observations ← observationIds.mapM (fieldOf root)
  let value := mkConst ``Progred.Value
  let values := listType value
  let nat := mkConst ``Nat
  let links ← typedFunction rt doc "ac332928b0bac695c5b61e5cbacf7a3c"
    (List Value → List Value → List Nat) (arrow values (arrow values (listType nat)))
  let unresolved ← typedFunction rt doc "0b16b6a4a0d8305d6199e5f0536bec34"
    (Value → List Value → Nat) (arrow value (arrow values nat))
  let matrix := links claims observations
  let unknown := claims.foldl (fun sum claim => sum + unresolved claim observations) 0
  let target ← fieldOf (claims.getD 1 root) "ac29c43da9a6f39218863cfcd5317f35"
  let refs ← (← elements target).mapM cellOf
  let ids ← observations.mapM fun x => do cellOf (← fieldOf x "6c1630126d3000213669bea18e568cb9")
  let supports := (matrix.filter fun n => n == 1 || n == 3).length
  let challenges := (matrix.filter fun n => n == 2 || n == 3).length
  return Json.mkObj [
    ("verified", toJson (matrix.length == 12 && matrix.all (· ≤ 3) && ids.length == 4)),
    ("relationships", toJson matrix), ("supports", toJson supports),
    ("challenges", toJson challenges), ("unresolved", toJson unknown),
    ("challengeIds", toJson (refs.map CellId.hex)), ("observationIds", toJson (ids.map CellId.hex))]

private def close (a b : Float) : Bool := (a-b).abs < 1e-7

unsafe def checkSlice (rt : Run.Runtime) (doc : Document) : IO Json := do
  let spacingVal ← wrapper doc "5cd5217d095df992bbabf2e9b70610b0"
  let some spacing := spacingVal.f64? | throw (IO.userError "Expected float spacing")
  let layer ← natOf (← wrapper doc "278b8064567eddd74d0f43e8fdac32cc")
  let layers ← CamExport.evalAt rt doc (← idOf "2d4f23f0da6b48f8ce27a74783fbf325") [] Nat (mkConst ``Nat)
  let sel := Value.u64 layer.toUInt64
  let s ← CamExport.evalAt rt doc (← idOf "6c23e361dd4257a63ef69482b0ad2952")
    [sel] Additive.SliceResult (mkConst ``Additive.SliceResult)
  let slice ← match s with | .ok x => pure x | .error e => throw (IO.userError e)
  let p ← CamExport.evalAt rt doc (← idOf "1a56d61e4a147f67dcf2dbe7e80aa9a2")
    [sel] CAD.PathAnswer (mkConst ``CAD.PathAnswer)
  let paths ← match p with | .ok x => pure x | .error e => throw (IO.userError e)
  let contours := slice.contours.paths.length
  let hatch := paths.length - contours
  let onPlane := paths.all fun row => row.length ≥ 2 && row.all (fun p => close p.z slice.grid.z)
  return Json.mkObj [
    ("verified", toJson (layers == 6 && layer == 2 && close slice.grid.z (-0.5) &&
      contours == 2 && slice.contours.closed && !slice.touchesBoundary && hatch > 0 && onPlane)),
    ("spacing", toJson (toString spacing)), ("wideSpacing", toJson (close spacing 2.4)),
    ("defaultSpacing", toJson (close spacing 1.2)), ("layer", toJson layer),
    ("layers", toJson layers), ("contours", toJson contours), ("hatch", toJson hatch),
    ("sampleZ", toJson (toString slice.grid.z))]
end Progred.WasmDomainChecks
