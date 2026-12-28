import Progred.Outside
import Progred.CamExport
import Spike.Shown
import Deui.WebWire

/-! Paired actual native page preparation. The reference is the old
two-map implementation reconstructed at the same real page boundary;
both its output AND full cache are proved equal to production paged.f. -/
namespace Progred.NativeLayoutPrepareCheck
open Progred Deui Progred.Boxed

def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

@[noinline] def referenceMade (s : Setting) (m : Model) : List Piece × paged.Cache :=
  let a := Boxed.source.f (s,m)
  let ks := (a.2.map fun x => (pieceU.f (a.1,x)).2).toArray
  (a.2.map fun x => (pieceU.f (a.1,x)).1,
    ((s,m),(a.1,ks,Lists.countBad adjKind (ks.toList.map pieceKind),Lists.allBlocks pieceMask ks)))

theorem referenceMade_eq (s : Setting) (m : Model) : referenceMade s m = paged.f (s,m) := by
  simp only [referenceMade,paged,compose,cached]
  let a : Boxed.Context.Value × List Display.Entry :=
    ((s,m.selection,m.seen,m.doc.cells),m.viewEntries)
  change _ = (((Lists.mapUnderAtU pieceU idle quiet pieceKind adjKind pieceMask targets).f a).1,
    ((s,m),((Lists.mapUnderAtU pieceU idle quiet pieceKind adjKind pieceMask targets).f a).2))
  rw [Lists.mapUnderAtU_f]
  rfl

@[noinline] def referenceKept (s : Setting) (m : Model) : Kept s m :=
  let made := referenceMade s m
  ⟨made,referenceMade_eq s m,(⟨made.1⟩ : Page).height,rfl⟩

@[noinline] def fusedKept (s : Setting) (m : Model) : Kept s m := Kept.of s m

theorem exactFullCache (s : Setting) (m : Model) :
    (referenceKept s m).made = (fusedKept s m).made :=
  (referenceKept s m).fresh.trans (fusedKept s m).fresh.symm

/-- A pure let may float across clock reads in generated Lean C. Force
the actual result into an effectful reference before the second clock, and
recover it afterward. Generated C must call the closure between timestamps. -/
@[noinline] def timed {α : Type} (work : Unit → α) : IO (α × Nat) := do
  let held ← IO.mkRef (none : Option α)
  let t ← IO.monoNanosNow
  held.set (some (work ()))
  let dt := ((← IO.monoNanosNow)-t)/1000
  let some result ← held.get | throw (IO.userError "timed result missing")
  return (result,dt)

structure Timing where
  us : Nat
  pieces : Nat
  height : Nat
  deriving Repr, Inhabited

unsafe def measure (s : Setting) (m : Model) (fused : Bool) : IO (Kept s m × Timing) := do
  let ((k,pieces,h),dt) ← timed fun _ =>
    let k := if fused then fusedKept s m else referenceKept s m
    (k,k.pieces.length,k.height.count)
  return (k,⟨dt,pieces,h⟩)

def pageAgree (a b : Boxed.Window) : Bool :=
  a.page.pieces.length == b.page.pieces.length &&
    (a.page.pieces.zip b.page.pieces).all fun (x,y) =>
      x.fitted.extent == y.fitted.extent && x.fitted.occs == y.fitted.occs &&
      x.selection == y.selection && x.lines == y.lines && x.at_ == y.at_ &&
      x.room == y.room && plainOf x.fitted.placed == plainOf y.fitted.placed

def hitsAgree (a b : Boxed.Window) : Bool :=
  ([50,100,200,400,600,900] : List Int).all fun x =>
    ([40,80,130,260,500,750] : List Int).all fun y =>
      let p : Point := ⟨.ofDevice x,.ofDevice y⟩
      a.laid.targetAt p == b.laid.targetAt p

def windowAgree (a b : Boxed.Window) : Bool :=
  a.scene == b.scene && pageAgree a b && hitsAgree a b &&
    (SavedOpen.Snapshot.of a.m).matches b.m && a.m.selection == b.m.selection &&
    a.m.folds == b.m.folds

unsafe def warm (a b : Boxed.Window) (path phase : String) : IO Unit := do
  let mut a := a
  let mut b := b
  for (e,i) in [App.Event.move 100 100,.press 105 101 0 true,.press 105 101 0 false,
      .scroll 390 300 0 (-3),.scroll 390 300 0 3,.resize 1180 890,.resize 1200 900].zipIdx do
    let ((nextA,fa,ca),ta) ← timed fun _ =>
      let next := a.input e
      let frame := next.frame
      (next,frame,frame.length)
    let ((nextB,fb,cb),tb) ← timed fun _ =>
      let next := b.input e
      let frame := next.frame
      (next,frame,frame.length)
    check (windowAgree nextA nextB && ca == cb && WebWire.framePacket fa Editor.paper == WebWire.framePacket fb Editor.paper &&
      Deui.run sceneEdits fa a.scene == nextA.scene &&
      Deui.run sceneEdits fb b.scene == nextB.scene) s!"Warm exact frame/hit/page mismatch {path} {phase} {i}"
    IO.println s!"WARM path={path} phase={phase} step={i} old_us={ta} fused_us={tb} edits={ca}"
    a := nextA.sent
    b := nextB.sent

unsafe def pairs (m0 : Model) (path phase : String) : IO Unit := do
  let m := m0.taken
  let d : Density := ⟨1,1⟩
  let width : Pixels := .ofDevice 1200
  let height : Pixels := .ofDevice 900
  let s := paneSetting d width m.split.isSome
  let (old,ta) ← measure s m false
  let (fused,tb) ← measure s m true
  let (_,tc) ← measure s m true
  let (_,td) ← measure s m false
  IO.println s!"COLD path={path} phase={phase} pieces={ta.pieces} height={ta.height} old_us={ta.us},{td.us} fused_us={tb.us},{tc.us}"
  check (ta.pieces == tb.pieces && ta.height == tb.height) "Whole page size differs"
  let a : Boxed.Window := {m,d,width,height,layout := old}
  let b : Boxed.Window := {m,d,width,height,layout := fused}
  check (windowAgree a b) s!"Independent initial page/scene/hit mismatch {path} {phase}"
  warm a b path phase
  IO.println s!"PASS exact complete cache proof and actual initial/warm editor frames {path} {phase}"

unsafe def prepare (rt : Run.Runtime) (path : String) : IO (Model × Model) := do
  let d : Density := ⟨1,1⟩
  let width : Pixels := .ofDevice 1200
  let height : Pixels := .ofDevice 900
  let old : Boxed.Window := {m := ({} : Model).taken,d,width,height}
  let result ← Outside.readSaved .onDisk path []
  let .ok loaded := result | throw (IO.userError "Cannot load actual benchmark document")
  let applied := SavedOpen.applyLoaded old.m path (.ok loaded)
  let raw := applied.taken
  -- The ordinary accepted Open uses the incremental whole-document edit,
  -- not a fresh Kept.of. Measure it separately from the cold initializer.
  let ((opened,frame,count),dt) ← timed fun _ =>
    let opened := (old.edited applied.emitted).settled.pruneView
    let frame := opened.frame
    (opened,frame,frame.length)
  check (SavedOpen.sameDocument opened.m.doc raw.doc &&
    Deui.run sceneEdits frame old.scene == opened.scene) "Actual Open derivative mismatch"
  IO.println s!"OPEN_DERIVATIVE path={path} frame_us={dt} edits={count} pieces={opened.page.pieces.length}"
  let give := Outside.edits rt (← IO.mkRef {}) (← IO.mkRef []) (← IO.mkRef {}) .onDisk .none (← Outside.Clipboard.inMemory)
  let es ← give.respond raw
  let settled := (Deui.run Editor.edits es raw).taken
  check (SavedOpen.sameDocument raw.doc settled.doc && settled.file == some path) "Projection changed saved graph"
  return (raw,settled)

/-- Opening a different large file may unnecessarily refresh all the
old pieces before deleting them. Compare the actual derivative with an
exact fresh prepared-page reset; no partial scene or approximate cache. -/
unsafe def switchBench (rt : Run.Runtime) : IO Unit := do
  let (_,prior) ← prepare rt "Progred/Completion.lean.gid"
  let prior := prior.taken
  let d : Density := ⟨1,1⟩
  let width : Pixels := .ofDevice 1200
  let height : Pixels := .ofDevice 900
  let old : Boxed.Window := {m := prior,d,width,height}
  let loaded ← Outside.readSaved .onDisk "Progred/Scrub.lean.gid" prior.sessionLib
  let .ok loaded := loaded | throw (IO.userError "Cannot load second authority")
  let applied := SavedOpen.applyLoaded old.m "Progred/Scrub.lean.gid" (.ok loaded)
  let ((a,af,ac),ta) ← timed fun _ =>
    let w := (old.edited applied.emitted).settled.pruneView
    let frame := w.frame
    (w,frame,frame.length)
  let m := applied.taken
  let ((b,bf,bc),tb) ← timed fun _ =>
    let prepared := fusedKept (paneSetting d width m.split.isSome) m
    let w := (old.notingReset {old with m,takenUp := rfl,layout := prepared,other := none,offerStart := none}).settled.pruneView
    let frame := w.frame
    (w,frame,frame.length)
  check (windowAgree a b && Deui.run sceneEdits af old.scene == a.scene &&
    Deui.run sceneEdits bf old.scene == b.scene) "Fresh reset differs from actual whole-file derivative"
  IO.println s!"SWITCH Completion→Scrub derivative_us={ta} prepared_reset_us={tb} edits={ac},{bc}"
  warm a.sent b.sent "Completion→Scrub" "whole-file-reset"

def rss : IO Unit := do
  let path : System.FilePath := "/proc/self/status"
  if ← path.pathExists then
    let status ← IO.FS.readFile path
    for line in status.splitOn "\n" do
      if line.startsWith "VmHWM:" || line.startsWith "VmRSS:" then IO.println line

unsafe def single (_rt : Run.Runtime) (path : String) (fused : Bool) : IO Unit := do
  let result ← Outside.readSaved .onDisk path []
  let m := (SavedOpen.applyLoaded {} path result).taken
  check (m.file == some path && m.prompt.isNone) "Single-arm exact saved document load failed"
  let s := paneSetting ⟨1,1⟩ (.ofDevice 1200) m.split.isSome
  for _ in [:3] do
    let (kept,t) ← measure s m fused
    IO.println s!"SINGLE fused={fused} path={path} {repr t} valid_height={kept.height.count}"
  rss

end Progred.NativeLayoutPrepareCheck

open Progred.NativeLayoutPrepareCheck in
unsafe def main (args : List String) : IO Unit := do
  let rt ← Progred.Run.Runtime.load
  if let [mode,path] := args then
    if mode == "reference" || mode == "fused" then
      single rt path (mode == "fused")
      return
  let paths := if args.isEmpty then ["Progred/Completion.lean.gid","Progred/Scrub.lean.gid","examples/projections.gid","examples/evidence.gid","examples/fidget-cube.gid"] else args
  for path in paths do
    let (raw,projected) ← prepare rt path
    pairs raw path "initial"
    pairs projected path "projected"
  if args.isEmpty then switchBench rt
  rss
  IO.println "PASS all actual native initial/projected page and warm input comparisons"
