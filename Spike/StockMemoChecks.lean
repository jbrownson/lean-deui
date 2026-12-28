import Progred.CamExport
import Progred.Outside

/-! Exact production stock memo regression, shared by native and the actual
current-profile Wasm Worker. The test changes only an in-memory authored
document. No machine action, no alternate field/path geometry. -/
namespace Progred.StockMemoChecks
open Progred Lean Deui

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def replaceControl (doc : Document) (name : String) (value : Value) : IO Document := do
  let some (id,v) := CamExport.namedCell doc name | throw (IO.userError s!"Missing {name}")
  let .record fields := v | throw (IO.userError "Expected a value wrapper")
  let edited := Value.ofKind Kinds.valueWrapper ((fields.toList.filter fun (k,_) =>
    k != Kinds.isa && k != Kinds.value) ++ [(Kinds.value,value)])
  return {doc with cells := doc.cells.insert id edited}

private def syntaxFor (doc : Document) (name : String) : IO Evaluation.Request := do
  let v ← match CamExport.namedCall doc name [] with
    | .ok value => pure value
    | .error e => throw (IO.userError e)
  match Skinny.layer doc Builtin.library v with
  | .ok (commands,term) => return ⟨commands,term⟩
  | .error e => throw (IO.userError e.message)

private unsafe def requestFor (rt : Run.Runtime) (doc : Document) (name : String) :
    IO Prelude.StockPreviewRequest := do
  match ← CamExport.eval rt doc name [] Prelude.LayerOutput (mkConst ``Prelude.LayerOutput) with
  | .stock r => pure r
  | _ => throw (IO.userError s!"Expected actual typed stock request from {name}")

private def sameGraphics (a b : Outside.LayerAnswer) : Bool :=
  match a,b with
  | .ok xs,.ok ys => decide (xs = ys)
  | _,_ => false

private def reference (r : Prelude.StockPreviewRequest) : Outside.LayerAnswer :=
  let shapes := match r.view with
    | .passes => Prelude.knurlPreview r.field.run r.size r.radius r.material r.paths
    | .sixFace res | .timeline res => Prelude.knurledStockPreview r.field.run r.size r.radius r.material r.paths res
  match shapes.mapM Graphic.read with
  | some gs => .ok gs
  | none => .error [⟨0,"Expected a list of drawing shapes"⟩]

private def sameHeight : Option Float → Option Float → Bool
  | none, none => true
  | some a, some b => a.toBits == b.toBits
  | _, _ => false

private def sameGrid (a b : Array (Option Float)) : Bool :=
  a.size == b.size && (a.toList.zip b.toList).all (fun (x,y) => sameHeight x y)

private def preserved (before after : Outside.StockBaseMemo) : Bool :=
  before.entries.all fun (key,grid) =>
    after.entries.any fun (other,value) => decide (key = other) && sameGrid grid value

private def counters (m : Outside.StockBaseMemo) (hits misses count : Nat) : Bool :=
  m.hits == hits && m.misses == misses && m.entries.length == count

private def lightCounters (m : Outside.StockBaseMemo) (hits misses count : Nat) : Bool :=
  m.lightHits == hits && m.lightMisses == misses && m.lightEntries.length == count

private def baseExact (m : Outside.StockBaseMemo) (r : Prelude.StockPreviewRequest) : Bool :=
  let n := r.view.gridSize
  let k := Outside.StockBaseKey.of r.field r.size n
  m.entries.any fun (other,grid) =>
    decide (other = k) && sameGrid grid (CAD.stockBaseGrid r.field.run r.size n)

private def sameLightKeys (a b : Outside.StockBaseMemo) : Bool :=
  decide (a.lightEntries.map Prod.fst = b.lightEntries.map Prod.fst) &&
  lightCounters b a.lightHits a.lightMisses a.lightEntries.length

private unsafe def renderOne (rt : Run.Runtime) (cache : IO.Ref Outside.Projections)
    (doc : Document) (name : String) (n rows : Nat) (tag : String) :
    IO (Outside.LayerAnswer × Prelude.StockPreviewRequest) := do
  let r ← requestFor rt doc name
  check (r.view.gridSize == n) "Stock request selected wrong lattice"
  match r.paths with
  | .error e => throw (IO.userError e)
  | .ok paths => check (paths.length == rows) "Stock request lost authored rows"
  let q ← syntaxFor doc name
  let t ← IO.monoMsNow
  let actual ← Outside.runLayerCached rt cache q
  let elapsed := (← IO.monoMsNow)-t
  check (sameGraphics actual (reference r)) s!"Exact decoded Graphic parity failed: {tag}/{n}"
  let m := (← cache.get).stock
  IO.println s!"STOCK_MEMO {tag} n={n} elapsed={elapsed}ms hits={m.hits} misses={m.misses} entries={m.entries.length} lightHits={m.lightHits} lightMisses={m.lightMisses} lightEntries={m.lightEntries.length}"
  return (actual,r)

private unsafe def pair (rt : Run.Runtime) (cache : IO.Ref Outside.Projections)
    (doc : Document) (tag : String) (rows : Nat) :
    IO ((Outside.LayerAnswer × Prelude.StockPreviewRequest) ×
        (Outside.LayerAnswer × Prelude.StockPreviewRequest)) := do
  let a ← renderOne rt cache doc "knurl passes preview" 36 rows tag
  let b ← renderOne rt cache doc "machined cube preview" 64 rows tag
  return (a,b)

private def key (r : Prelude.StockPreviewRequest) : Outside.StockBaseKey :=
  Outside.StockBaseKey.of r.field r.size r.view.gridSize

private def checkKeys (r : Prelude.StockPreviewRequest) : IO Unit := do
  let k := key r
  let plus := Float.ofBits 0
  let minus := Float.ofBits 0x8000000000000000
  let fplus := Symbolic.reify (fun _ _ _ => Symbolic.Expr.lit plus)
  let fminus := Symbolic.reify (fun _ _ _ => Symbolic.Expr.lit minus)
  let f1 := Symbolic.reify (fun x y z => x + y * z)
  let f2 := Symbolic.reify (fun x y z => (x + y) * z)
  check (decide (key {r with size := plus} ≠ key {r with size := minus}))
    "Size signed zero collapsed"
  check (decide (key {r with field := fplus} ≠ key {r with field := fminus}))
    "FIELD1 literal signed zero collapsed"
  check (decide (key {r with field := f1} ≠ key {r with field := f2}))
    "FIELD1 graph shape collapsed"
  check (decide (key {r with view := .sixFace 96} ≠ key {r with view := .passes}))
    "Distinct lattices collapsed"
  check (decide (key {r with view := .sixFace 48} = key {r with view := .sixFace 96}))
    "Image resolution should not determine base lattice"
  check (decide (k = key {r with
    radius := r.radius+0.25
    material := "Brass C360"
    paths := .error "changed authored rows"}))
    "Radius/material/paths should not determine uncut base"
  let empty : Outside.StockBaseMemo := {}
  let mut m := empty
  for size in ([4,5,6,7] : List Float) do
    let (_,next) := m.base f1 size 2
    m := next
  let oldest := Outside.StockBaseKey.of f1 4 2
  let nextOldest := Outside.StockBaseKey.of f1 5 2
  let (_,hit) := m.base f1 4 2
  let (_,evicted) := hit.base f1 8 2
  check (counters evicted 1 5 4 && evicted.entries.any (fun e => decide (e.1 = oldest)) &&
    !evicted.entries.any (fun e => decide (e.1 = nextOldest))) "Bounded MRU eviction"
  let (bad,next) := evicted.base f1 minus 2
  check (bad.isEmpty && counters next 1 5 4 && preserved evicted next) "Invalid base mutated memo"
  check (empty.entries.isEmpty && empty.hits == 0 && empty.misses == 0 &&
    lightCounters empty 0 0 0) "Cross-session state"
  -- Exact complete post-stamp sampled-display inputs, not a prior shade.
  let g : Array (Option Float) := #[none,some plus,some minus]
  let lk := Outside.StockLightKey.of 30 64 96 g
  for other in [Outside.StockLightKey.of 30 64 96 #[some plus,some plus,some minus],
                Outside.StockLightKey.of 30 64 96 #[none,some minus,some minus],
                Outside.StockLightKey.of 30 64 96 #[none,some minus,some plus],
                Outside.StockLightKey.of 30 64 96 #[none,some plus],
                Outside.StockLightKey.of 30 64 48 g,
                Outside.StockLightKey.of 30 36 96 g,
                Outside.StockLightKey.of 36 64 96 g] do
    check (decide (lk ≠ other)) "Lighting key lost an exact geometry input"

unsafe def run (rt : Run.Runtime) (doc : Document) : IO Unit := do
  let density ← replaceControl doc "knurl density" (.u64 8)
  let radius ← replaceControl doc "ball tool radius · mm" (.f64 1.25)
  let bigger ← replaceControl doc "size · mm" (.f64 36)
  let brass ← replaceControl doc "material" (Value.text "Brass C360")
  let invalid ← replaceControl doc "knurl density" (.u64 41)
  let cache ← IO.mkRef ({} : Outside.Projections)
  let ((a36,r36),(a64,r64)) ← pair rt cache doc "default" 18
  let initial := (← cache.get).stock
  check (counters initial 0 2 2 && lightCounters initial 0 1 1 &&
    baseExact initial r36 && baseExact initial r64) "Expected exact frozen grid and illumination misses"
  -- A separate actual evaluator cache retains the default illumination.
  -- Material-only edit + undo must not retrace its rays.
  let colorCache ← IO.mkRef ({stock := initial} : Outside.Projections)
  let (b64,rb64) ← renderOne rt colorCache brass "machined cube preview" 64 18 "material-six-hit"
  let recolored := (← colorCache.get).stock
  check (rb64.material == "Brass C360" && !sameGraphics b64 a64 &&
    counters recolored 1 2 2 && lightCounters recolored 1 1 1 &&
    decide (recolored.lightEntries.map Prod.fst = initial.lightEntries.map Prod.fst))
    "Material recoloring did not reuse exact illumination"
  let (back64,_) ← renderOne rt colorCache doc "machined cube preview" 64 18 "material-six-undo"
  check (sameGraphics back64 a64 && lightCounters (← colorCache.get).stock 2 1 1)
    "Material undo did not restore exact decoded Graphic via retained light"
  -- The generation can become obsolete after numeric work, before cache install.
  let staleCache ← IO.mkRef ({stock := initial} : Outside.Projections)
  let visits ← IO.mkRef (0 : Nat)
  let current : IO Bool := do
    let n ← visits.get
    visits.set (n+1)
    return n == 0
  let progress : NativeField.Progress := ⟨1,current,fun _ _ _ => pure ()⟩
  let staleAnswer ← Outside.runLayerMaybeProgress rt staleCache (← syntaxFor brass "machined cube preview") (some progress)
  let staleMemo := (← staleCache.get).stock
  check (staleAnswer.isNone && (← visits.get) == 2 && counters staleMemo 0 2 2 &&
    preserved initial staleMemo && sameLightKeys initial staleMemo)
    "Obsolete stock work was installed or published"
  checkKeys r36
  check (decide (key r36 ≠ key r64)) "Both lattice sizes must be retained"
  let ((d36,rd36),(d64,rd64)) ← pair rt cache density "density" 30
  let afterDensity := (← cache.get).stock
  check (counters afterDensity 2 2 2 && preserved initial afterDensity && lightCounters afterDensity 0 2 2)
    "Density must reuse immutable uncut grids"
  check (decide (key r36 = key rd36 ∧ key r64 = key rd64))
    "Authored density unexpectedly changed base key"
  check (!sameGraphics a36 d36 && !sameGraphics a64 d64)
    "Changed paths must change both rendered stock drawings"
  let ((t36,rt36),(t64,rt64)) ← pair rt cache radius "radius" 18
  check (counters (← cache.get).stock 4 2 2 && preserved initial (← cache.get).stock && lightCounters (← cache.get).stock 0 3 2)
    "Radius must reuse immutable base, not prior stamp"
  check (rt36.radius.toBits != r36.radius.toBits &&
    decide (key r36 = key rt36 ∧ key r64 = key rt64)) "Radius request/key mismatch"
  check (!sameGraphics a36 t36 || !sameGraphics a64 t64) "Changed radius reused old cuts"
  let (color,rColor) ← renderOne rt cache brass "knurl passes preview" 36 18 "material"
  check (rColor.material == "Brass C360" && decide (key r36 = key rColor) &&
    !sameGraphics color a36 && counters (← cache.get).stock 5 2 2 && lightCounters (← cache.get).stock 0 3 2) "Top material must recolor a fresh stamp"
  let beforeInvalid := (← cache.get).stock
  let invalidLabel := (Graphic.read (Prelude.label 10 25 "Invalid dimensions" 15 0xde5746)).toList
  for name in ["knurl passes preview","machined cube preview"] do
    let bad ← Outside.runLayerCached rt cache (← syntaxFor invalid name)
    check (sameGraphics bad (.ok invalidLabel) && invalidLabel.length == 1)
      "Authored invalid dimensions label changed"
  for r in [{r36 with radius := 0}, {r36 with paths := .error "no authored paths"},
            {r64 with paths := .error "no authored paths"}] do
    let (a,n) := beforeInvalid.ask r
    check (sameGraphics a (reference r) && counters n 5 2 2 && preserved beforeInvalid n && sameLightKeys beforeInvalid n)
      "Invalid request touched memo or changed label"
  let emptyPath := {r64 with paths := .ok [], view := .sixFace 8}
  let (emptyImage,next) := beforeInvalid.ask emptyPath
  check (sameGraphics emptyImage (reference emptyPath) && counters next 5 2 2 &&
    preserved beforeInvalid next && sameLightKeys beforeInvalid next) "Empty six-face fallback sampled stock"
  let (badImage,next) := beforeInvalid.ask {r64 with view := .sixFace 0}
  let boundsLabel := (Graphic.read (Prelude.label 18 32 "Invalid model bounds or resolution" 15 0xde5746)).toList
  check (sameGraphics badImage (.ok boundsLabel) && boundsLabel.length == 1 &&
    counters next 5 2 2 && preserved beforeInvalid next && sameLightKeys beforeInvalid next) "Invalid image resolution changed label or memo"
  check (counters (← cache.get).stock 5 2 2 && preserved initial (← cache.get).stock &&
    sameLightKeys beforeInvalid (← cache.get).stock)
    "Authored invalid controls mutated memo"
  let ((s36,rs36),(s64,rs64)) ← pair rt cache bigger "size" 18
  check (counters (← cache.get).stock 5 4 4 && preserved initial (← cache.get).stock &&
    lightCounters (← cache.get).stock 0 4 2 && baseExact (← cache.get).stock rs36 && baseExact (← cache.get).stock rs64)
    "Size must miss both lattice keys and retain prior size"
  check (decide (key r36 ≠ key rs36 ∧ key r64 ≠ key rs64) &&
    !sameGraphics a36 s36 && !sameGraphics a64 s64) "Size reused old geometry"
  let ((u36,_),(u64,_)) ← pair rt cache doc "undo" 18
  check (counters (← cache.get).stock 7 4 4 && preserved initial (← cache.get).stock &&
    sameGraphics a36 u36 && sameGraphics a64 u64 && lightCounters (← cache.get).stock 0 5 2) "Undo did not restore exact drawings or bounded illumination"
  IO.println "Exact authored frozen grids, prepared sweep, packed display, full keys, bounded illumination MRU, invalid guards, radius/paths, material recolor, size and undo checked."

end Progred.StockMemoChecks
