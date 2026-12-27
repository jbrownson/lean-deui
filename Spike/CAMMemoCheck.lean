import Progred.CamExport
import Progred.Outside

/-! The actual GID computes a typed independent raster request. Check exact
semantic memo keys, invalid branch, original drawing, eviction, actual
size misses and density/undo hits. No duplicate geometry or machine IO. -/
open Progred Lean Deui

def checkMemo (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

def replacingControl (doc : Document) (name : String) (value : Value) : IO Document := do
  let some (id,v) := CamExport.namedCell doc name | throw (IO.userError s!"Missing {name}")
  let .record fields := v | throw (IO.userError "Not a control")
  let changed := Value.ofKind Kinds.valueWrapper
    ((fields.toList.filter fun (k,_) => k != Kinds.isa && k != Kinds.value) ++ [(Kinds.value,value)])
  return {doc with cells := doc.cells.insert id changed}

def camSyntax (doc : Document) : IO Evaluation.Request := do
  let v ← match CamExport.namedCall doc "CAM preview" [] with
    | .ok x => pure x | .error e => throw (IO.userError e)
  match Skinny.layer doc Builtin.library v with
  | .ok (commands,term) => return ⟨commands,term⟩
  | .error e => throw (IO.userError e.message)

unsafe def planRequest (rt : Run.Runtime) (doc : Document) : IO Prelude.MachiningPreviewRequest := do
  match ← CamExport.eval rt doc "CAM preview" [] Prelude.LayerOutput (mkConst ``Prelude.LayerOutput) with
  | .machining req => pure req
  | _ => throw (IO.userError "Expected actual machining preview request")

def sameGraphics (a b : Outside.LayerAnswer) : Bool :=
  match a,b with
  | .ok xs,.ok ys => decide (xs = ys)
  | _,_ => false

/-- Render the original pure expression, compare its complete decoded graphics.
A cache's numerical result is never used as a proof or exported toolpath. -/
def directGraphics (r : Prelude.MachiningPreviewRequest) : Outside.LayerAnswer :=
  let s := r.setup
  match (Prelude.machiningPreview r.field.run s.stockSize s.radius s.stepover
      s.stepdown s.floor s.allowance s.clearance r.faceNumber).mapM Graphic.read with
  | some gs => .ok gs
  | none => .error [⟨0,"Expected a list of drawing shapes"⟩]

unsafe def timedLayer (rt : Run.Runtime) (cache : IO.Ref Outside.Projections)
    (doc : Document) (name : String) : IO Outside.LayerAnswer := do
  let q ← camSyntax doc
  let begin ← IO.monoMsNow
  let result ← Outside.runLayerCached rt cache q
  let elapsed := (← IO.monoMsNow)-begin
  let memo := (← cache.get).machining
  IO.println s!"{name} elapsed={elapsed}ms hits={memo.hits} misses={memo.misses} entries={memo.entries.length}"
  return result

unsafe def main (args : List String) : IO Unit := do
  let doc ← CamExport.readDoc (args.head?.getD "examples/fidget-cube.gid")
  let rt ← Run.Runtime.load
  let density ← replacingControl doc "knurl density" (.u64 8)
  let invalid ← replacingControl doc "knurl density" (.u64 41)
  let bigger ← replacingControl doc "size · mm" (.f64 36)
  let groove ← replacingControl doc "groove depth · mm" (.f64 0.4)
  let a ← planRequest rt doc
  let b ← planRequest rt density
  let c ← planRequest rt bigger
  let g ← planRequest rt groove
  let key := Outside.MachiningKey.ofRequest
  checkMemo (decide ((← camSyntax doc) ≠ (← camSyntax density)))
    "The authored broad validity guard should still capture density"
  checkMemo (decide (key a = key b ∧ key a = key g ∧ key a ≠ key c))
    "Density/groove must retain same exact semantic preview key, size must change it"

  -- Do not use approximate Float/hashed key equivalence. All seven pieces of
  -- Setup, face, and actual field structure must distinguish cache inputs.
  let s := a.setup
  for t in [{s with stockSize := s.stockSize+1}, {s with radius := s.radius+0.1},
      {s with stepover := s.stepover+0.1},{s with stepdown := s.stepdown+0.1},
      {s with floor := s.floor+0.1},{s with allowance := s.allowance+0.1},
      {s with clearance := s.clearance+0.1}] do
    checkMemo (decide (key a ≠ key {a with setup := t})) "setup key omitted an input"
  checkMemo (decide (key a ≠ key {a with faceNumber := a.faceNumber+1})) "face omitted"
  let plus := Float.ofBits 0
  let minus := Float.ofBits 0x8000000000000000
  checkMemo (decide (key {a with setup := {s with floor := plus}} ≠
      key {a with setup := {s with floor := minus}})) "setup signed zero collapsed"
  let fieldPlus := Symbolic.reify (fun _ _ _ => Symbolic.Expr.lit plus)
  let fieldMinus := Symbolic.reify (fun _ _ _ => Symbolic.Expr.lit minus)
  checkMemo (decide (key {a with field := fieldPlus} ≠ key {a with field := fieldMinus}))
    "expression signed zero collapsed"
  let field1 := Symbolic.reify (fun x y z => x + y * z)
  let field2 := Symbolic.reify (fun x y z => (x + y) * z)
  checkMemo (decide (key {a with field := field1} ≠ key {a with field := field2}))
    "expression shape collapsed"

  let cache ← IO.mkRef ({} : Outside.Projections)
  let first ← timedLayer rt cache doc "default miss"
  checkMemo (sameGraphics first (directGraphics a)) "new request differs from original pure preview"
  -- Actual graphics parity on every indexed face, including the invalid
  -- face diagnostic. The reference route is intentionally unspecialized.
  for faceNumber in List.range 7 do
    let request := {a with faceNumber}
    checkMemo (sameGraphics (Outside.machiningGraphics request) (directGraphics request))
      s!"Specialized indexed preview differs at face {faceNumber}"
  let second ← timedLayer rt cache density "density hit"
  checkMemo (sameGraphics first second) "density changed independent base view"
  let grooveHit ← timedLayer rt cache groove "groove hit"
  checkMemo (sameGraphics first grooveHit) "groove changed independent base view"
  let bad ← timedLayer rt cache invalid "invalid guard"
  let invalidLabel := (Graphic.read (Prelude.label 10 25 "Invalid dimensions" 15 0xde5746)).toList
  checkMemo (sameGraphics bad (.ok invalidLabel) && invalidLabel.length == 1) "invalid label changed"
  let state := (← cache.get).machining
  checkMemo (state.hits == 2 && state.misses == 1 && state.entries.length == 1)
    "invalid guard invoked or poisoned semantic memo"

  let large ← timedLayer rt cache bigger "size miss"
  checkMemo (sameGraphics large (directGraphics c) && !sameGraphics first large)
    "size result must be new and exactly original renderer"
  let undo ← timedLayer rt cache doc "size undo hit"
  checkMemo (sameGraphics first undo) "size undo did not restore exact drawing"
  let state := (← cache.get).machining
  checkMemo (state.hits == 3 && state.misses == 2 && state.entries.length == 2)
    "expected two-entry memo with LRU hit"
  -- A third distinct but inexpensive invalid setup still runs the checked
  -- pure preview and produces its own diagnostic, not a cached valid drawing.
  let cheap := {a with setup := {s with radius := 0}}
  let (third, next) := state.ask cheap
  checkMemo (sameGraphics third (directGraphics cheap) && !sameGraphics third first)
    "different invalid setup reused a valid preview"
  checkMemo (next.entries.length == 2 && next.misses == 3 &&
    next.entries.any (fun e => decide (e.1 = key a)) &&
    !next.entries.any (fun e => decide (e.1 = key c))) "LRU failed to evict older size"
  let independent : Outside.MachiningMemo := {}
  checkMemo (independent.entries.isEmpty && independent.hits == 0) "cross-session cache"
  IO.println "Exact typed semantic preview memo, guard, original shapes, misses/hits, LRU and independent session checks passed."
