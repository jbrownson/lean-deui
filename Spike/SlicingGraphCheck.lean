import Progred.CamExport
import Progred.Slicing

/-! Evaluate the actual GID strategy, not a second Lean model. As an
ordinary native executable this uses the same runtime as the editor.
The alternate explicit search-path setup permits lightweight direct
Lean --run validation without a second full application build. -/

open Progred Lean

def checkGraph (b : Bool) (s : String) : IO Unit :=
  unless b do throw (IO.userError s)

def replaceInput (doc : Document) (name : String) (newValue : Value) : IO Document := do
  let some (id,v) := CamExport.namedCell doc name | throw (IO.userError s!"Missing {name}")
  let .record fields := v | throw (IO.userError "Input is not a value wrapper")
  let new := Value.ofKind Kinds.valueWrapper
    ((fields.toList.filter fun (k,_) => k != Kinds.isa && k != Kinds.value) ++ [(Kinds.value,newValue)])
  return {doc with cells := doc.cells.insert id new}

unsafe def runtimeForGraphCheck (direct : Bool) : IO Run.Runtime := do
  if !direct then return ← Run.Runtime.load
  Lean.enableInitializersExecution
  let paths := ((← IO.getEnv "LEAN_PATH").getD "").splitOn ":" |>.filter (!·.isEmpty) |>.map System.FilePath.mk
  Lean.initSearchPath (← Lean.findSysroot) paths
  return ⟨← Lean.importModules #[{module := `Init},{module := `Progred.Prelude}] {} (loadExts := true),true⟩

unsafe def graphSlice (rt : Run.Runtime) (doc : Document) (index : Nat) : IO Additive.Slice := do
  let a ← CamExport.eval rt doc "plane for layer" [Value.u64 index.toUInt64]
    Additive.SliceResult (mkConst ``Additive.SliceResult)
  match a with | .ok s => pure s | .error e => throw (IO.userError e)

unsafe def graphPaths (rt : Run.Runtime) (doc : Document) (name : String) (args : List Value) :
    IO CAD.Rows := do
  let a ← CamExport.eval rt doc name args CAD.PathAnswer (mkConst ``CAD.PathAnswer)
  match a with | .ok ps => pure ps | .error e => throw (IO.userError e)

def near (a b : Float) : Bool := (a-b).abs < 1e-7

unsafe def main (args : List String) : IO Unit := do
  let doc ← CamExport.readDoc (args.head?.getD "examples/programmable-slice.gid")
  let rt ← runtimeForGraphCheck (args.contains "--direct")
  let layers ← CamExport.eval rt doc "number of sample layers" [] Nat (mkConst ``Nat)
  checkGraph (layers == 6) "Default graph must select six geometric layers"
  let slice2 ← graphSlice rt doc 2
  checkGraph (near slice2.grid.z (-0.5) && slice2.contours.paths.length == 2 &&
    slice2.contours.closed) "Actual tapered ring slice/height"
  let paths0 ← graphPaths rt doc "paths for layer" [Value.u64 0]
  let paths1 ← graphPaths rt doc "paths for layer" [Value.u64 1]
  let hatch0 := paths0.filter (·.length == 2)
  let hatch1 := paths1.filter (·.length == 2)
  checkGraph (!hatch0.isEmpty && !hatch1.isEmpty &&
    hatch0.all (fun row => near row.head!.y row.getLast!.y) &&
    hatch1.all (fun row => near row.head!.x row.getLast!.x))
      "Graph alternating angle must change actual paths"
  let spaced ← replaceInput doc "hatch spacing · mm" (Value.f64 2.4)
  let spacedRows ← graphPaths rt spaced "paths for layer" [Value.u64 0]
  checkGraph (spacedRows.length < paths0.length) "Editing spacing should reduce hatch intervals"
  let thick ← replaceInput doc "sample layer pitch · mm" (Value.f64 2)
  let count ← CamExport.eval rt thick "number of sample layers" [] Nat (mkConst ``Nat)
  checkGraph (count == 3) "Editing pitch should change layer sequence"
  let preview ← graphPaths rt doc "preview path sequence" []
  checkGraph (!preview.isEmpty && preview.all (fun r => r.all (fun p =>
    p.z ≥ -2.500001 && p.z ≤ 2.500001))) "Preview sequence must contain sampled layer centres"
  let short ← replaceInput doc "layers to preview" (Value.u64 2)
  let shorter ← graphPaths rt short "preview path sequence" []
  checkGraph (shorter.length < preview.length && shorter.all (fun r =>
    r.all (fun p => p.z ≤ -1.499999))) "Changing preview scope should affect actual path sequence"
  let type := mkApp (mkConst ``List [.zero]) (mkConst ``Value)
  let layerShape ← CamExport.eval rt doc "selected layer preview" [] (List Value) type
  let depositShape ← CamExport.eval rt doc "ideal deposit preview" [] (List Value) type
  checkGraph (layerShape.length > 4 && depositShape.length == 4)
    "Actual projection functions must render geometric layer and deposit"
  checkGraph (match Prelude.reviewLayerIndices (Value.listOf [Value.text "2"]) with
    | .error _ => true | _ => false) "Text queue silently coerced to a layer index"
  checkGraph (match Prelude.reviewLayerIndices (Value.listOf [Value.f64 1.0]) with
    | .error _ => true | _ => false) "Float queue silently coerced to a whole-number layer index"
  checkGraph (match Prelude.reviewLayerIndices (Value.u64 2) with
    | .error _ => true | _ => false) "Non-list queue silently coerced to an empty queue"
  let parsed ← GidText.parse (GidText.write doc Builtin.library)
  checkGraph (match parsed with | .ok d => d.root == doc.root && d.cells.toList == doc.cells.toList | _ => false)
    "Structured slice document roundtrip failed"
  IO.println s!"Actual editable graph: six layers, alternating paths, spacing/pitch/preview-scope edits, {layerShape.length} layer shapes and {depositShape.length} ideal-deposit shapes; GID roundtrip checked."
