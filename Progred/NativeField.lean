import Progred.Prelude
import Progred.ProgressiveRaster
import Progred.NativeExactField
import Progred.OrbitSurface

/-! Native geometry is an explicitly effectful renderer, never the field's
logical value. A failure or unavailable backend falls back to the pure Lean
interpreter of the same reified expression. -/
namespace Progred.NativeField
open Progred

@[extern "progred_fidget_render"]
opaque renderNative (graph : @& String) (resolution : UInt32)
    (scale : Float) (rgb : UInt32) : IO ByteArray

/-- The boundary accepts a renderer as an ordinary effect so byte-count,
fallback, and output-parity behavior can be exercised independently of
the optional backend. Production uses the existing native renderer. -/
abbrev Renderer := String → UInt32 → Float → UInt32 → IO ByteArray

private def valid (r : Prelude.AnalyticFieldRequest) : Bool :=
  CAD.finite r.size && decide (r.size > 0) && decide (8 ≤ r.resolution ∧ r.resolution ≤ 1024)

private def invalid : List Graphic :=
  [.label (12*16) (28*16) "Invalid analytic field view" 14 0xde5746]

private def nativeImage (render : Renderer) (r : Prelude.AnalyticFieldRequest) :
    IO (List Graphic) := do
  let graph := Symbolic.exportExpr r.field.expression
  let rgba ← render graph r.resolution.toUInt32 (r.size * 0.8)
    (CAD.packColor (CAD.materialColor r.material)).toUInt32
  let some image := Prelude.compactRaster 0 0 360 360 r.resolution r.resolution rgba
    | throw (IO.userError "Invalid native raster dimensions or byte count")
  return [image]

/-- The browser demo's bounded pure fallback is deliberately independent
of the native authored preview quality. Invalid requests remain invalid. -/
def presentationResolution (requested : Nat) : Nat :=
  if System.Platform.isEmscripten && requested > 160 && requested ≤ 512 then 96 else requested

def fallbackResolution (r : Prelude.AnalyticFieldRequest) : Nat :=
  if System.Platform.isEmscripten then min r.resolution 96 else min r.resolution 512

/-- Quality describes actual sampled pixels; the logical drawing remains 360 × 360. -/
def qualityText (requested effective : Nat) (samples : Option Nat := none) : String :=
  match samples with
  | some n => s!"Refining · {Nat.sqrt n}² of {effective}²"
  | none => if requested == effective then s!"Final · {effective}×{effective}"
    else s!"Final · {effective}² / requested {requested}²"

def qualityBadge (requested effective : Nat) (samples : Option Nat := none) : Graphic :=
  .label (8*16) (17*16) (qualityText requested effective samples) 11 0xd4e6f0

private def fallbackLabel : Graphic :=
  .label (8*16) (345*16) "Pure Lean fallback" 12 0xd4e6f0

/-- The same binary64 Lean ray geometry with an optional exact scalar callback. -/
private def progressiveLabel : Graphic :=
  .label (8*16) (345*16) "Exact F64 fallback · Lean rays" 12 0xd4e6f0

private def fallback (r : Prelude.AnalyticFieldRequest) : List Graphic :=
  Prelude.implicitPreviewCompact r.field.run r.size r.material (fallbackResolution r) ++
    [fallbackLabel]

def fulfillWith (render : Renderer) (r : Prelude.AnalyticFieldRequest) : IO (List Graphic) := do
  if !valid r then return invalid
  try
    nativeImage render r
  catch e =>
    IO.eprintln s!"Native field preview: {e}; using Lean fallback"
    return fallback r

def fulfill (r : Prelude.AnalyticFieldRequest) : IO (List Graphic) :=
  fulfillWith renderNative r

/-- An explicit effect scoped to one actual deferred request. Cancellation
is not a failed drawing and therefore cannot enter a syntax-answer cache. -/
structure Progress where
  generation : Nat
  isCurrent : IO Bool
  publish : Nat → Nat → List Graphic → IO Unit

private def progressiveFallbackSamples (r : Prelude.AnalyticFieldRequest) (p : Progress) (angles : OrbitAngles := .home) :
    IO (Option (List Graphic × Option (Array (Option ProgressiveRaster.Lighting)))) := do
  let n := fallbackResolution r
  if !(← p.isCurrent) then return none
  let prepared ← NativeExactField.prepare r.field
  if !(← p.isCurrent) then return none
  let some initial := ProgressiveRaster.start p.generation (prepared.getD r.field.run) r.size r.material n (OrbitCamera.of angles)
    | return some (fallback r,none)
  let mut state := initial
  for _ in [:5] do
    let some done ← ProgressiveRaster.finishStage p.isCurrent state | return none
    if !(← p.isCurrent) then return none
    let some frame := ProgressiveRaster.frame done
      | throw (IO.userError "Invalid progressive sample stage")
    let some image := Prelude.compactRaster 0 0 360 360 n n frame.rgba
      | throw (IO.userError "Invalid progressive raster bytes")
    if !(← p.isCurrent) then return none
    if frame.complete then return some ([image,progressiveLabel,qualityBadge r.resolution n],done.completeLights)
    p.publish frame.samples (n*n) [image,progressiveLabel,qualityBadge r.resolution n (some frame.samples)]
    let some next := done.next | throw (IO.userError "Missing progressive sample stage")
    state := next
  throw (IO.userError "Progressive raster did not finish")

private def progressiveFallback (r : Prelude.AnalyticFieldRequest) (p : Progress) :
    IO (Option (List Graphic)) := do
  return (← progressiveFallbackSamples r p).map Prod.fst

/-- Native Fidget stays the first choice: no speculative low-res Lean image
when the native renderer succeeds. Only the existing pure fallback refines
the exact final Lean pixels, yielding one labelled frame per stage. -/
def fulfillProgressiveWith (render : Renderer) (r : Prelude.AnalyticFieldRequest)
    (p : Progress) : IO (Option (List Graphic)) := do
  if !(← p.isCurrent) then return none
  if !valid r then return some invalid
  try
    let gs ← nativeImage render r
    if ← p.isCurrent then return some gs else return none
  catch e =>
    IO.eprintln s!"Native field preview: {e}; using Lean fallback"
    if !(← p.isCurrent) then return none
    progressiveFallback r p

def fulfillProgressive (r : Prelude.AnalyticFieldRequest) (p : Progress) :
    IO (Option (List Graphic)) :=
  fulfillProgressiveWith renderNative r p

/-! The retained exact pure-Lean final lighting, independent of material.
No native backend result, preview approximation, or tool target enters it. -/

structure AnalyticLightKey where
  graph : String
  sizeBits : UInt64
  requestedResolution : Nat
  resolution : Nat
  angles : OrbitAngles
  -- The exact camera is keyed separately; this memo has one backend/lattice
  -- policy. Include its identity explicitly; no disk cache/version mixing.
  policy : String
  deriving DecidableEq

def AnalyticLightKey.of (r : Prelude.AnalyticFieldRequest) (angles : OrbitAngles := .home) : AnalyticLightKey :=
  ⟨Symbolic.exportExpr r.field.expression,r.size.toBits,r.resolution,fallbackResolution r,angles,
    "exact-f64-orthographic-trace32-bisect10-central-normal-fixed-light-v3"⟩

structure AnalyticLightMemo where
  entries : List (AnalyticLightKey × Array (Option ProgressiveRaster.Lighting)) := []
  hits : Nat := 0
  misses : Nat := 0

private def fallbackCached (m : AnalyticLightMemo) (r : Prelude.AnalyticFieldRequest)
    (p : Progress) (angles : OrbitAngles := .home) : IO (Option (List Graphic × AnalyticLightMemo)) := do
  if !(← p.isCurrent) then return none
  let key := AnalyticLightKey.of r angles
  let retain := decide (key.graph.length ≤ 262144 ∧
    8 ≤ key.resolution ∧ key.resolution ≤ 512 ∧ key.resolution % 8 = 0)
  if retain then
    if let some (_,lights) := m.entries.find? (fun e => decide (e.1 = key)) then
      if lights.size == key.resolution*key.resolution then
        let bytes := ProgressiveRaster.recolor lights r.material
        if let some image := Prelude.compactRaster 0 0 360 360 key.resolution key.resolution bytes then
          if !(← p.isCurrent) then return none
          let rest := m.entries.filter (fun e => decide (e.1 ≠ key))
          return some ([image,progressiveLabel,qualityBadge r.resolution key.resolution],
            {m with entries := ((key,lights)::rest).take 2, hits := m.hits+1})
  let some (gs,samples) ← progressiveFallbackSamples r p angles | return none
  if !(← p.isCurrent) then return none
  if retain then
    if let some lights := samples then
      if lights.size == key.resolution*key.resolution then
        let rest := m.entries.filter (fun e => decide (e.1 ≠ key))
        return some (gs,{m with entries := ((key,lights)::rest).take 2, misses := m.misses+1})
  return some (gs,m)

/-- Native renderer remains first choice, including when a pure fallback
memo could hit. A native success is never shaded using cached Lean light.
Cancellation yields neither a final answer nor a modified memo; caller
installs the new memo only for the generation still current. -/
def fulfillCachedWith (render : Renderer) (r : Prelude.AnalyticFieldRequest)
    (memo : AnalyticLightMemo) (progress : Option Progress) :
    IO (Option (List Graphic × AnalyticLightMemo)) := do
  let p := progress.getD ⟨0,pure true,fun _ _ _ => pure ()⟩
  if !(← p.isCurrent) then return none
  if !valid r then return some (invalid,memo)
  try
    let gs ← nativeImage render r
    if ← p.isCurrent then return some (gs,memo) else return none
  catch e =>
    IO.eprintln s!"Native field preview: {e}; using Lean fallback"
    fallbackCached memo r p

def fulfillCached (r : Prelude.AnalyticFieldRequest) (memo : AnalyticLightMemo)
    (progress : Option Progress) : IO (Option (List Graphic × AnalyticLightMemo)) := do
  let result ← fulfillCachedWith renderNative r memo progress
  -- Native Fidget success is full-frame-only. Its actual dimensions match
  -- the authored request; the exact fallback already supplies a badge.
  return result.map fun (gs,next) =>
    if gs.length == 1 && (gs.head! matches .raster ..) then
      (gs ++ [qualityBadge r.resolution r.resolution],next)
    else (gs,next)

/-- A non-default camera cannot use the fixed-camera optional Fidget ABI.
Every final pixel is traced by the same reference ray kernel at the requested
camera; default view preserves the original exact/Fidget path. -/
def fulfillOrbitCached (r : Prelude.AnalyticFieldRequest) (memo : AnalyticLightMemo)
    (progress : Option Progress) (angles : OrbitAngles) :
    IO (Option (List Graphic × AnalyticLightMemo)) := do
  if angles.defaultView then return ← fulfillCached r memo progress
  let p := progress.getD ⟨0,pure true,fun _ _ _ => pure ()⟩
  if !(← p.isCurrent) then return none
  if !valid r then return some (invalid,memo)
  fallbackCached memo r p angles

/-- If a sampled proxy is unavailable or a cap is exceeded, active motion
uses a small independent exact-ray draft, never an incorrect final. -/
def orbitDraftField (field : Unit → IO CAD.Field) (size : Float) (material : String)
    (resolution : Nat) (angles : OrbitAngles)
    (surface : Option OrbitSurface.Surface) (live : IO Bool) : IO (Option (List Graphic)) := do
  if !(← live) then return none
  if !CAD.finite size || !(size > 0) || resolution == 0 || resolution > 1024 then return some invalid
  let camera := OrbitCamera.of angles
  let proxySize := min 288 resolution
  if let some s := surface then
    if let some bytes ← s.draw camera material proxySize then
      if !(← live) then return none
      if let some image := Prelude.compactRaster 0 0 360 360 proxySize proxySize bytes then
        return some [image,.label (8*16) (17*16) "Mesh preview · release for detail" 11 0xd4e6f0]
  let f ← field ()
  let n := min 32 resolution
  let k := ProgressiveRaster.Kernel.of f size material n camera
  let mut lights := #[]
  for j in [:n] do
    if !(← live) then return none
    for i in [:n] do lights := lights.push (k.sampleLight i j)
  let bytes := ProgressiveRaster.recolor lights material
  if !(← live) then return none
  let some image := Prelude.compactRaster 0 0 360 360 n n bytes | return some invalid
  return some [image,.label (8*16) (17*16) s!"Ray draft · {n}² · release for detail" 11 0xd4e6f0]

def orbitDraft (r : Prelude.AnalyticFieldRequest) (angles : OrbitAngles)
    (surface : Option OrbitSurface.Surface) (live : IO Bool) : IO (Option (List Graphic)) := do
  if !valid r then return some invalid
  orbitDraftField (fun _ => do return (← NativeExactField.prepare r.field).getD r.field.run)
    r.size r.material (fallbackResolution r) angles surface live

end Progred.NativeField
