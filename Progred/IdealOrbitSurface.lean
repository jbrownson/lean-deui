import Progred.IdealLocality

namespace Progred.IdealOrbitSurface
open Progred CAD CAD.IdealSweep

abbrev keyOf := IdealLocality.keyOf

/-- Reuse already prepared world rows independently of the selected camera.
The selected scalar is the actual ideal swept-volume model, not sampled stock. -/
def field (r : Prelude.IdealTimelineRequest) (scene : IdealTimeline.Scene)
    (completed : Nat) : IO CAD.Field := do
  let base := (← NativeExactField.prepare r.field).getD r.field.run
  return fun x y z => scene.selectedScalar (base x y z) ⟨x,y,z⟩ completed

/-- Bounded selected geometry, separate from exact temporal rays. The
model-space surface memo owns at most two lattice/mesh entries and the
most recently selected valid one has cached block thresholds. -/
structure Memo where
  surfaces : OrbitSurface.Memo := {}
  selected : Option IdealLocality.Frame := none
  localityHits : Nat := 0
  localityFallbacks : Nat := 0
  lastReused : Nat := 0

def ask (memo : Memo) (r : Prelude.IdealTimelineRequest)
    (world : SweepRows) (scene : IdealTimeline.Scene) (completed : Nat)
    (live : IO Bool) : IO (Option (Option OrbitSurface.Surface × Memo)) := do
  if !(← live) then return none
  let key := keyOf r world completed
  let made ← IO.mkRef (none : Option (IdealLocality.Frame × IdealLocality.Counts))
  let some (surface,surfaces) ← memo.surfaces.askWith key live fun _ => do
    let base := (← NativeExactField.prepare r.field).getD r.field.run
    if let some previous := memo.selected then
      if let some (updated,counts) ← IdealLocality.refresh r world scene base completed previous live then
        if let some proxy ← OrbitSurface.mesh updated.lattice live then
          if !(← live) then return none
          made.set (some (updated,counts))
          return some proxy
    if !(← live) then return none
    let f := fun x y z => scene.selectedScalar (base x y z) ⟨x,y,z⟩ completed
    OrbitSurface.buildPrepared key f r.size live false
    | return none
  if !(← live) then return none
  let attempted ← made.get
  let selected := match attempted with
    | some (f,_) => some f
    | none => match surface with
      | none => none
      | some s => match memo.selected with
        | some old => if old.lattice.owner == s.lattice.owner then some old
          else IdealLocality.Frame.ofLattice s.lattice r.size completed
        | none => IdealLocality.Frame.ofLattice s.lattice r.size completed
  let rebuilt := surfaces.misses > memo.surfaces.misses
  let didLocal := attempted.isSome
  let repl := if rebuilt && memo.selected.isSome && !didLocal then 1 else 0
  let next : Memo := {
    surfaces := surfaces
    selected := selected
    localityHits := memo.localityHits+(if didLocal then 1 else 0)
    localityFallbacks := memo.localityFallbacks+repl
    lastReused := (surface.map fun s => s.lattice.reused).getD 0 }
  return some (surface,next)

end Progred.IdealOrbitSurface
