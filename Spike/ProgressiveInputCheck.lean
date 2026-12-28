import Progred.Outside
import Progred.CamExport
import Spike.ProgressiveScheduleCheck

/-! Drive the same headless native Window/Outside event loop as SDL, not
a direct numerical probe. Native Fidget is not installed on the CI host;
an injected-success test separately protects its full-frame-only behavior. -/
open Lean Progred Deui
namespace Progred.ProgressiveInputCheck

def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

structure Hit where
  text : String
  x : Float
  y : Float
  size : Float

def coord (n : Int) : Float :=
  if n < 0 then -n.natAbs.toFloat else n.natAbs.toFloat

partial def texts (origin : Deui.Point) : Scene → List Hit
  | .group p xs | .clip p xs _ _ => xs.flatMap (texts (origin+p))
  | .shape (.text p _ size _ text) =>
    let p := origin+p
    [⟨text,coord p.x.count,coord p.y.count,size.count.toFloat⟩]
  | _ => []

partial def rasters : Scene → List Raster
  | .group _ xs | .clip _ xs _ _ => xs.flatMap rasters
  | .shape (.raster _ _ _ image) => [image]
  | _ => []

def inScene (w : Boxed.Window) (needle : String) : Bool :=
  (texts ⟨0,0⟩ w.scene).any (fun h => h.text.contains needle)

def progressInfo (w : Boxed.Window) : Option (Nat × Nat × Nat) :=
  w.m.layouts.val.findSome? fun
    | .layer _ _ (.progress g n total _) => some (g,n,total)
    | _ => none

structure Context where
  async : Outside.AsyncEval
  effects : Outside.Effects
  cache : IO.Ref Outside.Projections

unsafe def tick (ctx : Context) (w : Boxed.Window) (events : List App.Event := []) :
    IO Boxed.Window := do
  let w ← Outside.batch ctx.effects w (App.batches events)
  return (← Outside.given ctx.effects w).1.sent

unsafe def settle (ctx : Context) (initial : Boxed.Window) (obsolete : Option Nat := none) :
    IO Boxed.Window := do
  let mut w := initial
  for _ in [:12000] do
    if let some (gen,_,_) := progressInfo w then
      if let some old := obsolete then check (gen > old) "stale partial in native frame"
    if !(← ctx.async.busy) then
      check ((progressInfo w).isNone) "settled with partial layer"
      return w
    IO.sleep 10
    w ← tick ctx w
  throw (IO.userError "Native evaluation timeout")

unsafe def firstPartial (ctx : Context) (initial : Boxed.Window) :
    IO (Boxed.Window × Nat × Nat) := do
  let mut w := initial
  for _ in [:12000] do
    if let some (gen,n,total) := progressInfo w then
      check (([1024,4096,16384,65536] : List Nat).contains n && total == 512*512 &&
        inScene w "Refining") "Actual partial not rendered and labeled"
      check (← ctx.async.busy) "Partial incorrectly reported complete"
      return (w,gen,n)
    if !(← ctx.async.busy) then throw (IO.userError "No native partial frame")
    IO.sleep 10
    w ← tick ctx w
  throw (IO.userError "Native first partial timeout")

unsafe def editControl (ctx : Context) (w : Boxed.Window) (name old next : String) : IO Boxed.Window := do
  let hits := texts ⟨0,0⟩ w.scene
  let some label := hits.find? (fun h => h.text == name)
    | throw (IO.userError s!"{name} control is not drawn")
  let some number := hits.find? (fun h => (h.text == old || h.text == "\"" ++ old ++ "\"") && h.x ≥ label.x &&
      (h.y-label.y).abs < 2)
    | throw (IO.userError s!"{name} value {old} is not drawn")
  let x := number.x+3
  let y := number.y-number.size/2
  let w ← tick ctx w [.press x y 0 true,.press x y 0 false]
  tick ctx w [.key 97 true 2,.key 97 false 2,.text next,.key 13 true 0,.key 13 false 0]

unsafe def editSize (ctx : Context) (w : Boxed.Window) (old next : String) : IO Boxed.Window :=
  editControl ctx w "size · mm" old next

unsafe def undo (ctx : Context) (w : Boxed.Window) : IO Boxed.Window :=
  tick ctx w [.key 122 true 2,.key 122 false 2]

def exported (w : Boxed.Window) : String := GidText.write w.m.doc w.m.library

unsafe def exactReference (rt : Run.Runtime) (doc : Document) : IO (ByteArray × String) := do
  let r ← CamExport.eval rt doc "analytic field view" [] Prelude.AnalyticFieldRequest
    (mkConst ``Prelude.AnalyticFieldRequest)
  let some bytes := Prelude.implicitRGBA r.field.run r.size r.material (NativeField.fallbackResolution r)
    | throw (IO.userError "Invalid reference image")
  let p ← CamExport.eval rt doc "machining program" [Value.u64 0]
    CAD.ProgramResult (mkConst ``CAD.ProgramResult)
  match p with
  | .ok review => return (bytes,review.gcode)
  | .error e => throw (IO.userError e)

def matchesRaster (w : Boxed.Window) (bytes : ByteArray) : Bool :=
  (rasters w.scene).any (fun r => r.columns == 512 && r.rows == 512 && r.rgba.data == bytes.data)

def nativeFirstChoice : IO Unit := do
  let mut bytes := ByteArray.empty
  for _ in [:8*8*4] do bytes := bytes.push 42
  let request := Prelude.analyticFieldPreview (Symbolic.reify (fun x _ _ => x)) 8 "Brass" 8
  let notices ← IO.mkRef 0
  let ctx : NativeField.Progress := ⟨1,pure true,fun _ _ _ => notices.modify (·+1)⟩
  let actual ← NativeField.fulfillProgressiveWith (fun _ _ _ _ => pure bytes) request ctx
  let some image := Prelude.compactRaster 0 0 360 360 8 8 bytes
    | throw (IO.userError "Injected native bytes invalid")
  check (decide (actual = some [image]) && (← notices.get) == 0) "Native result wasted a Lean draft"

def sameMemo (m : NativeField.AnalyticLightMemo) (hits misses count : Nat) : Bool :=
  m.hits == hits && m.misses == misses && m.entries.length == count

/-- Cheap deterministic boundary tests. Real 96² field/raster edits are
separately driven through actual UI below. -/
unsafe def analyticBoundary (rt : Run.Runtime) (doc : Document) : IO Unit := do
  let authored ← CamExport.eval rt doc "analytic field view" [] Prelude.AnalyticFieldRequest
    (mkConst ``Prelude.AnalyticFieldRequest)
  let r := {authored with resolution := 8}
  let k := NativeField.AnalyticLightKey.of r
  let plus := Float.ofBits 0
  let minus := Float.ofBits 0x8000000000000000
  let fplus := Symbolic.reify (fun _ _ _ => Symbolic.Expr.lit plus)
  let fminus := Symbolic.reify (fun _ _ _ => Symbolic.Expr.lit minus)
  let f1 := Symbolic.reify (fun x y z => x + y * z)
  let f2 := Symbolic.reify (fun x y z => (x + y) * z)
  let key := NativeField.AnalyticLightKey.of
  check (decide (key {r with size := plus} ≠ key {r with size := minus}) &&
    decide (key {r with field := fplus} ≠ key {r with field := fminus}) &&
    decide (key {r with field := f1} ≠ key {r with field := f2}) &&
    decide (key {r with resolution := 16} ≠ k) &&
    decide (key {r with material := "Brass C360"} = k))
    "Analytic lighting key lost exact inputs or included material"
  let fail : NativeField.Renderer := fun _ _ _ _ => throw (IO.userError "Injected renderer unavailable")
  let run := fun m request =>
    NativeField.fulfillCachedWith fail request m none
  let empty : NativeField.AnalyticLightMemo := {}
  let some (a,m) ← run empty r | throw (IO.userError "Missing pure analytic image")
  check (sameMemo m 0 1 1) "No complete fallback memo"
  let some (b,m) ← run m {r with material := "Brass C360"}
    | throw (IO.userError "Missing recolored analytic image")
  check (sameMemo m 1 1 1 && decide (a ≠ b)) "Material miss instead of exact recolor"
  let some (_,m) ← run m {r with size := r.size+1} | throw (IO.userError "Missing second geometry")
  let some (again,m) ← run m r | throw (IO.userError "Missing former geometry")
  check (sameMemo m 2 2 2 && decide (again = a)) "Analytic undo missed retained geometry"
  let some (_,m) ← run m {r with size := r.size+2} | throw (IO.userError "Missing third geometry")
  check (sameMemo m 2 3 2 && m.entries.any (fun e => decide (e.1 = k)) &&
    !m.entries.any (fun e => decide (e.1 = key {r with size := r.size+1})))
    "Analytic two-entry MRU eviction"
  let active ← IO.mkRef true
  let notices ← IO.mkRef 0
  let cancel : NativeField.Progress := ⟨10,active.get,fun _ _ _ => do
    notices.modify (·+1)
    active.set false⟩
  let obsolete ← NativeField.fulfillCachedWith fail {r with resolution := 16} m (some cancel)
  check (obsolete.isNone && (← notices.get) == 1) "Cancelled partial returned a memo"
  -- A real successful renderer is always preferred even with a memo hit.
  let mut bytes := ByteArray.empty
  for _ in [:8*8*4] do bytes := bytes.push 42
  let some nativeImage := Prelude.compactRaster 0 0 360 360 8 8 bytes
    | throw (IO.userError "Invalid injected native result")
  let some (gs,nativeMemo) ← NativeField.fulfillCachedWith
      (fun _ _ _ _ => pure bytes) r m none
    | throw (IO.userError "Native success cancelled")
  check (decide (gs = [nativeImage]) && sameMemo nativeMemo 2 3 2 &&
    decide (nativeMemo.entries.map Prod.fst = m.entries.map Prod.fst))
    "Native shader was replaced with Lean memo"
  let some (_,badMemo) ← run m {r with size := minus} | throw (IO.userError "Invalid request disappeared")
  check (sameMemo badMemo 2 3 2) "Invalid analytic request changed memo"
  let some (_,oddMemo) ← run m {r with resolution := 9} | throw (IO.userError "Odd lattice disappeared")
  check (sameMemo oddMemo 2 3 2) "Uncacheable lattice changed memo"
  IO.println "Analytic complete-light exact keys, MRU, invalid/odd requests, cancellation and native priority checked."

unsafe def run (doc : Document) : IO Unit := do
  nativeFirstChoice
  let rt ← Run.Runtime.load
  analyticBoundary rt doc
  let async ← Outside.AsyncEval.new
  let files ← Outside.Files.inMemory
  let cache ← IO.mkRef ({} : Outside.Projections)
  let effects := Outside.editsAsync rt (← IO.mkRef []) cache async files .none (← Outside.Clipboard.inMemory)
  let m : Model := {doc,preset := .all,file := some "document.gid"}
  let order ← ProgressiveScheduleCheck.check m
  IO.println s!"Deferred display order: {String.intercalate ", " order}"
  let w : Boxed.Window := {m := m.taken,d := ⟨1,1⟩,width := .ofDevice 1440,height := .ofDevice 1800}
  let ctx : Context := ⟨async,effects,cache⟩
  let a ← settle ctx (← tick ctx w)
  check (inScene a "Exact F64 fallback") "Test requires exact F64 fallback"
  let original := exported a
  let (pixels,code) ← exactReference rt a.m.doc
  check (matchesRaster a pixels) "Initial native exact raster"
  check (sameMemo (← cache.get).analytic 0 1 1) "Initial complete pure Lean lighting not retained"
  -- Deliberately lag the early cancellation callback; the real production
  -- commit mutex must still refuse the stale result after a memo hit.
  let expr ← match CamExport.namedCall doc "analytic field view" [] with
    | .ok v => pure v
    | .error e => throw (IO.userError e)
  let q ← match Skinny.layer doc Builtin.library expr with
    | .ok (commands,term) => pure (⟨commands,term⟩ : Evaluation.Request)
    | .error e => throw (IO.userError e.message)
  let active ← Std.Mutex.new (2 : Nat)
  let late : NativeField.Progress := ⟨1,pure true,fun _ _ _ => pure ()⟩
  let stale ← Outside.runLayerMaybeProgress rt cache q (some late) (some active)
  check (stale.isNone && sameMemo (← cache.get).analytic 0 1 1)
    "Obsolete analytic answer changed production memo after generation advance"
  let t ← IO.monoMsNow
  let brass ← settle ctx (← editControl ctx a "material" "Aluminum 6061" "Brass C360")
  let brassMs := (← IO.monoMsNow)-t
  let (brassPixels,brassCode) ← exactReference rt brass.m.doc
  check (sameMemo (← cache.get).analytic 1 1 1 &&
    matchesRaster brass brassPixels && brassPixels.data != pixels.data &&
    brassCode == code && exported brass != original)
    "Actual material edit must recolor exact already-computed analytic light without a ray miss"
  let t ← IO.monoMsNow
  let a ← settle ctx (← undo ctx brass)
  let materialUndoMs := (← IO.monoMsNow)-t
  check (sameMemo (← cache.get).analytic 2 1 1 && exported a == original &&
    matchesRaster a pixels) "Actual material undo retraced or changed original analytic raster"
  IO.println s!"Actual material settle={brassMs}ms material undo={materialUndoMs}ms (two analytic light hits, no misses)"
  let t ← IO.monoMsNow
  let b ← editSize ctx a "30" "36"
  let ack := (← IO.monoMsNow)-t
  let (b,g,n) ← firstPartial ctx b
  let first := (← IO.monoMsNow)-t
  let b ← settle ctx b
  let full := (← IO.monoMsNow)-t
  let (bPixels,_) ← exactReference rt b.m.doc
  check (matchesRaster b bPixels && bPixels.data != pixels.data &&
    exported b != original && !(inScene b "Refining") &&
    sameMemo (← cache.get).analytic 2 2 2) "Completed native B parity and analytic miss"
  let tUndo ← IO.monoMsNow
  let a ← settle ctx (← undo ctx b)
  let geometryUndoMs := (← IO.monoMsNow)-tUndo
  check (exported a == original && matchesRaster a pixels &&
    sameMemo (← cache.get).analytic 3 2 2) "Native undo parity and exact retained geometry"
  IO.println s!"Actual size settle={full}ms size undo={geometryUndoMs}ms (one analytic miss then exact hit)"
  let c ← editSize ctx a "30" "34"
  let (c,obsolete,_) ← firstPartial ctx c
  check (obsolete > g) "Generation did not advance"
  let u ← IO.monoMsNow
  let a ← undo ctx c
  let undoAck := (← IO.monoMsNow)-u
  if let some (gen,_,_) := progressInfo a then check (gen > obsolete) "Old frame survived undo"
  let a ← settle ctx a (some obsolete)
  let (aPixels,aCode) ← exactReference rt a.m.doc
  check (exported a == original && matchesRaster a aPixels && aPixels.data == pixels.data &&
    aCode == code && !(inScene a "Refining")) "Rapid undo exact document/raster/G-code parity"
  check (ack < 5000 && undoAck < 5000) "Native input was blocked"
  IO.println s!"Native actual input: ack={ack}ms firstPartial={first}ms ({n} rays) settled={full}ms rapidUndoAck={undoAck}ms; exact raster, GID, G-code and generation passed."

end Progred.ProgressiveInputCheck

unsafe def main (args : List String) : IO Unit := do
  let doc ← CamExport.readDoc (args.head?.getD "examples/fidget-cube.gid")
  Progred.ProgressiveInputCheck.run doc
