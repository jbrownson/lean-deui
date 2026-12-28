import Progred.NativeSourceWorkspace
import Progred.NativeAuthoring
import Progred.NativeCheck
import Progred.NativeEquationSwap
import Progred.CamExport
import Spike.Script
import Spike.Shown
import Deui.WebWire

/-! Actual native Main effect stack, File menu, path and platform dialog
answer. Test only the headless host; no display or GPU is initialized. -/
namespace Progred.NativeSavedOpenCheck
open Progred Deui

def check (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

def require (r : Except String α) : IO α :=
  match r with | .ok x => pure x | .error e => throw (IO.userError e)

structure Replay where
  before : Boxed.Window
  edits : List Model.Edit
  after : Boxed.Window

structure Context where
  async : Outside.AsyncEval
  source : NativeSourceWorkspace.SourceWork
  swap : NativeEquationSwap.Work
  work : SavedOpen.Work
  give : Outside.Effects
  enabled : Bool
  prepare : Bool
  checks : IO.Ref (List Replay)

unsafe def context (rt : Run.Runtime) (enabled : Bool) (files : Outside.Files := .onDisk)
    (dialogs : Outside.Dialogs := .none) (prepare : Bool := false) : IO Context := do
  let work ← SavedOpen.Work.new
  let async ← Outside.AsyncEval.new (savedOpen := if enabled then some work else none)
  let give := NativeAuthoring.withAppend <| Outside.editsAsync rt (← IO.mkRef []) (← IO.mkRef {}) async files dialogs (← Outside.Clipboard.inMemory)
  let give := NativeCheck.withCheck give
  let swap ← NativeEquationSwap.Work.new
  let give := NativeEquationSwap.withSwap swap give
  let source ← NativeSourceWorkspace.SourceWork.new
  let give := NativeSourceWorkspace.withWorkspace (← IO.mkRef none) source give
  return ⟨async,source,swap,work,give,enabled,prepare,← IO.mkRef []⟩

def Context.busy (c : Context) : IO Bool := do
  return (← c.async.busy) || (← c.source.busy) || (← c.swap.busy)

structure Turn where
  inputUs : Nat
  respondUs : Nat
  frameUs : Nat
  totalUs : Nat
  frameEdits : Nat
  prepared : Bool
  deriving Inhabited, Repr

unsafe def turn (c : Context) (w : Boxed.Window) (events : List App.Event := []) (label : String := "") : IO (Boxed.Window × Turn) := do
  let t ← IO.monoNanosNow
  let candidate ← Outside.batch c.give w (App.batches events)
  let input ← IO.monoNanosNow
  if c.prepare then c.async.savedViewport candidate
  let edits ← c.give.respond candidate.m
  let ready ← c.async.takeSavedReady
  let response ← IO.monoNanosNow
  let held ← IO.mkRef none
  let (edited,used) := if edits.isEmpty then (candidate,false) else SavedOpen.installOrEdit candidate edits ready
  let next := if edits.isEmpty then candidate else edited.settled.pruneView
  let frame := if events.isEmpty && edits.isEmpty then [] else next.frame
  let count := frame.length
  held.set (some (next,frame,used,count))
  let drew ← IO.monoNanosNow
  let some (next,frame,used,count) ← held.get | throw (IO.userError "Missing frame barrier")
  if used then c.checks.modify (fun xs => ⟨candidate,edits,next⟩ :: xs)
  let stats : Turn := ⟨(input-t)/1000,(response-input)/1000,(drew-response)/1000,(drew-t)/1000,count,used⟩
  check (Deui.run sceneEdits frame w.scene == next.scene) s!"Scene edits failed {label}"
  check (next.m.log.isEmpty && (next.m.selection.isNone || next.reading.drawn next.m)) s!"Undrawn selection or unaccounted edit {label}"
  unless label.isEmpty do IO.println s!"TURN async={c.enabled} label={label} {repr stats}"
  return (next.sent,stats)

unsafe def settle (c : Context) (w : Boxed.Window) : IO Boxed.Window := do
  let mut w := w
  let t ← IO.monoMsNow
  while ← c.busy do
    if (← IO.monoMsNow)-t > 65000 then throw (IO.userError "Saved open settle timeout")
    IO.sleep 16
    w := (← turn c w).1
  return w

unsafe def events (c : Context) (w : Boxed.Window) (es : List App.Event) : IO Boxed.Window := do
  let mut w := w
  for e in es do w := (← turn c w [e]).1
  return w

unsafe def play (c : Context) (w : Boxed.Window) (keys : String) : IO Boxed.Window :=
  events c w (script keys)

unsafe def click (c : Context) (w : Boxed.Window) (target : Boxed.Target) : IO Boxed.Window := do
  let some (p,room) := w.laid.roomOf target | throw (IO.userError "Missing actual UI target")
  let x := (p.x+room.width.half).count
  let y := p.y.count
  let w ← play c w s!"~{x},{y}"
  check (w.laid.targetAt ⟨.ofDevice x,.ofDevice y⟩ == some target) "Actual target hit differs"
  play c w s!"@{x},{y}"

unsafe def chooseMenu (c : Context) (w : Boxed.Window) (command : Command) : IO Boxed.Window := do
  let some menu := Menu.all.findIdx? (fun m => m.commands.contains command) | throw (IO.userError "Missing menu")
  let some index := Menu.all[menu]?.bind (fun m => m.commands.findIdx? (· == command)) | throw (IO.userError "Missing menu entry")
  click c (← click c w (.menu menu)) (.menu (Menu.entryTag+index))

unsafe def initial (c : Context) (doc : Document := {}) (file : Option String := none) : IO Boxed.Window := do
  let m := NativeSourceWorkspace.available {doc,file,nativeAppend := true,nativeCheck := true,nativeEquationSwap := true,nativeLibraries := true} "."
  let m := m.folding (LeanData.initialFolds doc)
  let w : Boxed.Window := {m := m.taken,d := ⟨1,1⟩,width := .ofDevice 1200,height := .ofDevice 900}
  settle c (← turn c w).1

unsafe def prepareOpen (c : Context) (w : Boxed.Window) (path : String) : IO Boxed.Window := do
  let dialog ← chooseMenu c w .open_
  let dialog ← if dialog.m.prompt matches some (.discard .open_ _) then play c dialog "<enter>" else pure dialog
  check (dialog.m.prompt matches some (.path .open_ _ _)) "Open path chooser missing"
  events c dialog (script "<c-a>" ++ [.text path])

unsafe def openPhysical (c : Context) (w : Boxed.Window) (path : String) : IO (Boxed.Window × Turn) := do
  let typed ← prepareOpen c w path
  turn c typed (script "<enter>") s!"open:{path}"

def loading? (m : Model) : Option (String × Nat) :=
  match m.prompt with
  | some (.browse b) =>
    match b.view with | .fileLoading path gen _ => some (path,gen) | _ => none
  | _ => none

def loadingProgress? (m : Model) : Option (Nat × Nat) :=
  match m.prompt with
  | some (.browse b) =>
    match b.view with | .fileLoading _ _ progress => progress | _ => none
  | _ => none

def error? (m : Model) : Option String :=
  match m.prompt with | some (.path .open_ _ problem) => problem | _ => none

def sameSnapshot (a b : Model) : Bool :=
  (SavedOpen.Snapshot.of a).matches b && a.selection == b.selection && a.folds == b.folds

def freshMatches (w : Boxed.Window) : Bool :=
  let fresh := Boxed.pieces w.setting w.m.doc w.m.seen w.m.selection
  w.page.pieces.length == fresh.length &&
    (w.page.pieces.zip fresh).all fun (a,b) =>
      a.fitted.extent == b.fitted.extent && a.fitted.occs == b.fitted.occs &&
      a.lines == b.lines && a.selection == b.selection && a.at_ == b.at_ &&
      a.room == b.room && plainOf a.fitted.placed == plainOf b.fitted.placed

def verifyPrepared (c : Context) (count : Nat) : IO Unit := do
  let checks ← c.checks.get
  check (checks.length == count) s!"Prepared installation count: {checks.length} expected {count}"
  for r in checks do
    let reference := (r.before.edited r.edits).settled.pruneView
    check (reference.scene == r.after.scene && sameSnapshot reference.m r.after.m &&
      reference.m.results == r.after.m.results && reference.m.layouts == r.after.m.layouts &&
      reference.m.projectionErrors == r.after.m.projectionErrors && freshMatches r.after)
      "Prepared frame differs from ordinary derivative"
    for x in [50,200,400,700,1100] do
      for y in [40,140,300,600,850] do
        let p : Point := ⟨.ofDevice x,.ofDevice y⟩
        check (reference.laid.targetAt p == r.after.laid.targetAt p) "Prepared hit target differs"
  IO.println s!"PASS {count} prepared installations equal ordinary scene, fresh pieces, model, hit targets"

def snap (dir : System.FilePath) (name : String) (w : Boxed.Window) : IO Unit :=
  IO.FS.writeFile (dir / (name ++ "-scene.json")) (WebWire.resetPacket w.scene Editor.paper).compress

def firstTextPoint (w : Boxed.Window) (value : Value) : IO Point := do
  for (base,piece) in w.presented.placed do
    for (mark,origin,room) in piece.fitted.placed.rooms do
      if let .text path := mark then
        if w.m.at? path == some value then
          return w.origin + base + origin + (⟨room.width.half,0⟩ : Point)
  throw (IO.userError "Missing editable projected value")

unsafe def editNumber (c : Context) (w : Boxed.Window) (old : Nat) (text : String) : IO Boxed.Window := do
  let p ← firstTextPoint w (.u64 old.toUInt64)
  let w ← play c w s!"@{p.x.count},{p.y.count} <c-a>"
  settle c (← turn c w [.text text]).1

def plainDoc (text : String) : Document := {root := some (.text text)}

def saveFixture (dir : System.FilePath) (name : String) (doc : Document) : IO String := do
  let path := dir / name
  IO.FS.writeFile path (GidText.writeCompactIds doc)
  return path.toString

/-- Controlled read delay exposes real generation cancellation/queueing
without relying on a loaded machine to make a small disk file slow. -/
unsafe def interaction (rt : Run.Runtime) (dir : System.FilePath) : IO Unit := do
  let oldDoc ← CamExport.readDoc "examples/projections.gid"
  let oldPath ← saveFixture dir "old.gid" oldDoc
  let slowDoc := plainDoc "Obsolete delayed graph"
  let slowPath ← saveFixture dir "slow.gid" slowDoc
  let newDoc := plainDoc "Latest saved graph"
  let newPath ← saveFixture dir "latest.gid" newDoc
  let badPath := (dir / "invalid.gid").toString
  IO.FS.writeFile badPath "{ invalid"
  let marker := dir / "native-open-must-not-execute"
  let leanPath := (dir / "untrusted.lean").toString
  IO.FS.writeFile leanPath s!"#eval IO.FS.writeFile {repr marker.toString} \"executed\"\n"
  let readLog ← Std.Mutex.new (#[] : Array String)
  let started ← IO.Promise.new
  let release ← IO.Promise.new
  let files : Outside.Files := {Outside.Files.onDisk with read := fun path => do
    readLog.atomically (modify (·.push path))
    if path == slowPath then
      started.resolve ()
      discard (IO.wait release.result?)
    Outside.Files.onDisk.read path}
  let c ← context rt true files
  let old ← initial c oldDoc (some oldPath)
  let one ← editNumber c old 7 "3"
  let two ← editNumber c one 1 "5"
  let dirty ← settle c (← play c two "<c-z>")
  check (dirty.m.dirty && !dirty.m.undo.isEmpty && !dirty.m.redo.isEmpty && !SavedOpen.sameDocument old.m.doc dirty.m.doc) "Missing actual dirty Undo/Redo setup"
  let beforeReads := (← readLog.atomically get).size
  let discard ← chooseMenu c dirty .open_
  check (discard.m.prompt matches some (.discard .open_ _)) "Open bypassed dirty discard"
  let canceledDiscard ← play c discard "<esc>"
  check (sameSnapshot dirty.m canceledDiscard.m && (← readLog.atomically get).size == beforeReads) "Cancel discard changed graph or read a file"
  let (pending,ack) ← openPhysical c canceledDiscard slowPath
  let some (got,gen) := loading? pending.m | throw (IO.userError "No native loading card on actual Open")
  check (got == slowPath && sameSnapshot dirty.m pending.m &&
    (pending.laid.roomOf (.prompt Prompt.cancelTag)).isSome) "Pending open displaced current dirty graph/history or no Cancel"
  IO.println s!"Controlled delayed read acknowledgement: {ack.totalUs}us"
  snap dir "01-pending-dirty" pending
  let waitStart ← IO.monoMsNow
  while !(← started.isResolved) do
    check ((← IO.monoMsNow)-waitStart < 2000) "Read worker did not start"
    IO.sleep 1
  let pending ← events c pending ([.text "ignored",.resize 1170 890] ++ script "<c-z>")
  check (sameSnapshot dirty.m pending.m && loading? pending.m == some (slowPath,gen)) "Pending modal leaked input to dirty graph"
  let canceled ← click c pending (.prompt Prompt.cancelTag)
  check (sameSnapshot dirty.m canceled.m && canceled.m.prompt.isNone) "Cancel loading lost dirty graph/history"
  check ((← c.work.running.get).any (!·.retained)) "Canceled running task not marked obsolete"
  snap dir "02-cancel-kept-dirty" canceled
  let (latest,_) ← openPhysical c canceled newPath
  let some (got,newGen) := loading? latest.m | throw (IO.userError "Latest open not acknowledged")
  check (got == newPath && newGen > gen && sameSnapshot dirty.m latest.m) "Latest queued generation or current graph incorrect"
  check ((← c.work.queued.get).any (fun job => job.path == newPath && job.generation == newGen)) "Latest request not queued behind cancelled decode"
  release.resolve ()
  let final ← settle c latest
  check (SavedOpen.sameDocument final.m.doc newDoc && final.m.file == some newPath &&
    final.m.prompt.isNone && !final.m.dirty && final.m.undo.isEmpty && final.m.redo.isEmpty &&
    !(← c.work.busy)) "Obsolete worker installed wrong graph or retained history"
  check (freshMatches final) "Fresh new page differs"
  let reads ← readLog.atomically get
  check ((reads.filter (· == slowPath)).size == 1 && (reads.filter (· == newPath)).size == 2) "Cancel read again or latest file not revalidated"
  snap dir "03-latest" final
  let (bad,_) ← openPhysical c final badPath
  let fail ← settle c bad
  check ((error? fail.m).isSome && sameSnapshot final.m fail.m) "Parse failure replaced prior document/history"
  let fail ← play c fail "<esc>"
  let (refused,_) ← openPhysical c fail leanPath
  check ((error? refused.m).any (·.contains "Import") && sameSnapshot final.m refused.m &&
    !(← c.work.busy) && !(← marker.pathExists)) "Ordinary Open crossed trusted Lean Import boundary"
  IO.println "PASS actual dirty/discard/cancel/input/supersession, parse error and untrusted source refusal"

unsafe def libraries (rt : Run.Runtime) (dir : System.FilePath) : IO Unit := do
  let id ← CellId.new
  let value := Value.text "Readonly library value"
  let lib : Document := {cells := ({} : Std.ExtTreeMap CellId Value).insert id value}
  let libPath ← saveFixture dir "readonly.gid" lib
  let consumer : Document := {root := some (Value.ofKind Kinds.notebook [(Kinds.entries,Value.listOf [.cell id])])}
  let consumer ← require (LibraryAttach.appended consumer "readonly.gid")
  let path ← saveFixture dir "consumer.gid" consumer
  let other ← CellId.new
  let hostile : Document := {cells := ({} : Std.ExtTreeMap CellId Value).insert other (Value.ofKind Kinds.lambda [])}
  discard (saveFixture dir "hostile.gid" hostile)
  let invalid ← require (LibraryAttach.appended {} "hostile.gid")
  let invalidPath ← saveFixture dir "rejected-consumer.gid" invalid
  let c ← context rt true
  let (w,_) ← openPhysical c (← initial c) path
  let w ← settle c w
  let absolute ← IO.FS.realPath libPath
  check (SavedOpen.sameDocument w.m.doc consumer && w.m.doc.definition? id == none &&
    w.m.doc.lookup? w.m.library id == some value &&
    w.m.documentSources == [⟨absolute.toString,[id]⟩] && w.m.undo.isEmpty && !w.m.dirty)
    "Static attached library was copied/lost or attribution changed"
  snap dir "04-static-library" w
  let (bad,_) ← openPhysical c w invalidPath
  let bad ← settle c bad
  check ((error? bad.m).any (·.contains "executable") && sameSnapshot w.m bad.m &&
    bad.m.doc.lookup? bad.m.library id == some value && bad.m.doc.lookup? bad.m.library other == none)
    "Invalid executable static library installed partial data"
  snap dir "05-denied-library" bad
  IO.println "PASS strict static library read/identity/attribution, executable rejection preserves prior snapshot"

unsafe def platformDialog (rt : Run.Runtime) (dir : System.FilePath) : IO Unit := do
  let doc := plainDoc "Platform dialog selected saved GID"
  let path ← saveFixture dir "native-dialog.gid" doc
  let answer ← IO.mkRef (none : Option (Except String (Option String)))
  let asked ← IO.mkRef false
  let dialogs : Outside.Dialogs := {
    file := fun intent _ => do asked.set true; pure (intent == .open_)
    answer := answer.modifyGet (fun a => (a,none))
    ask := fun _ _ => pure none}
  let c ← context rt true .onDisk dialogs
  let old ← initial c
  let waiting ← chooseMenu c old .open_
  check ((← asked.get) && (waiting.m.prompt matches some (.file .open_ _ true))) "Platform dialog path not reached"
  answer.set (some (.ok (some path)))
  let (pending,ack) ← turn c waiting [] "platform-file-answer"
  check ((loading? pending.m).any (·.1 == path) && sameSnapshot old.m pending.m) "Actual platform file result bypassed async reader"
  let final ← settle c pending
  check (SavedOpen.sameDocument final.m.doc doc && final.m.file == some path && !final.m.dirty) "Platform save Open failed"
  IO.println s!"PASS actual platform-dialog answer acknowledgement {ack.totalUs}us"

unsafe def changedDuringRead (rt : Run.Runtime) (dir : System.FilePath) : IO Unit := do
  let old := plainDoc "Previous graph"
  let first := plainDoc "Read snapshot"
  let second := plainDoc "Changed externally"
  let path := (dir / "changes.gid").toString
  let count ← Std.Mutex.new 0
  let files : Outside.Files := {Outside.Files.onDisk with
    read := fun p => do
      if p == path then
        let n ← count.atomically (modifyGet fun n => (n,n+1))
        return .ok (GidText.writeCompactIds (if n == 0 then first else second))
      else return ← Outside.Files.onDisk.read p}
  let c ← context rt true files
  let old ← initial c old
  let (pending,_) ← openPhysical c old path
  let failed ← settle c pending
  check ((error? failed.m).any (·.contains "changed during open") &&
    sameSnapshot old.m failed.m && (← count.atomically get) == 2) "Concurrent file replacement accepted an obsolete snapshot"
  IO.println "PASS selected file revalidation rejects changed bytes"

def exactGuards : IO Unit := do
  let cell ← CellId.new
  let base : Model := {
    doc := plainDoc "Same document"
    file := some "prior.gid"
    undo := [[.write ⟨.cell cell,[]⟩ (some (.text "old history"))]]
    stepsFromSave := some 1}
  let job : SavedOpen.Job := ⟨"next.gid",4,SavedOpen.Snapshot.of base,pure (.error "unused")⟩
  let pending : Model := {base with prompt := some (.browse {view := job.view})}
  let answer : Except String SavedOpen.Loaded := .ok ⟨plainDoc "New graph",[],[],pure (.ok ())⟩
  check (job.current pending && (job.accept pending answer).file == some "next.gid") "Exact current guard rejected valid job"
  let negative : List Model := [
    {pending with prompt := some (.browse {view := .fileLoading "next.gid" 5})},
    {((Change.document (plainDoc "Different graph") pending.extraLib pending.documentSources).apply pending) with documentRevision := pending.documentRevision},
    {pending with documentRevision := pending.documentRevision+1},
    {pending with file := some "different.gid"},
    {pending with stepsFromSave := some 2},
    (Change.libraryView ⟨[(cell,.text "Different library")]⟩ pending.documentSources).apply pending,
    (Change.libraryView pending.extraLib [⟨"different-library.gid",[cell]⟩]).apply pending,
    {pending with sessionLib := [(cell,.text "Different session")]},
    {pending with undo := [[.write ⟨.cell cell,[]⟩ (some (.text "different same-length undo"))]]},
    {pending with redo := [[.write ⟨.cell cell,[]⟩ none]]}]
  for m in negative do
    check (!job.current m && (SavedOpen.Snapshot.of m).matches (job.accept m answer)) "Changed snapshot incorrectly accepted"
  IO.println "PASS exact same-card negative generation/document/library/file/dirty/history guards"

/-- A quit stops the worker even if its view is still the matching
loading card. A late finished pure result cannot change this model. -/
def quitStops : IO Unit := do
  let work ← SavedOpen.Work.new
  let gate ← IO.Promise.new
  let old : Model := {doc := plainDoc "Quit while opening"}
  let pending ← work.begin old "never-install.gid" (do
    discard (IO.wait gate.result?)
    return .ok ⟨plainDoc "Late quit result",[],[],pure (.ok ())⟩)
  check ((← work.running.get).isSome) "Quit test did not start worker"
  work.stop
  gate.resolve ()
  let mut m := pending
  let started ← IO.monoMsNow
  while ← work.busy do
    check ((← IO.monoMsNow)-started < 5000) "Stopped worker failed to finish"
    IO.sleep 1
    m := (← work.poll m).1
  check ((SavedOpen.Snapshot.of old).matches m && m.file.isNone) "Quit allowed late graph install"
  IO.println "PASS stop/quit ignores late matching-card completion"

/-- Wait for an actual complete-part progress message, not a simulated UI state. -/
unsafe def waitProgress (c : Context) (w : Boxed.Window) : IO Boxed.Window := do
  let mut w := w
  let t ← IO.monoMsNow
  while (loadingProgress? w.m).isNone do
    check ((← IO.monoMsNow)-t < 20000 && (loading? w.m).isSome) "No actual preparation progress"
    IO.sleep 2
    w := (← turn c w).1
  return w

unsafe def preparedControls (rt : Run.Runtime) (dir : System.FilePath) (path : String) : IO Unit := do
  let c ← context rt true .onDisk .none true
  let old ← initial c (plainDoc "Keep this graph during complete page preparation")
  let (pending,_) ← openPhysical c old path
  let progress ← waitProgress c pending
  check (sameSnapshot old.m progress.m) "Preparation displaced current graph"
  let canceled ← click c progress (.prompt Prompt.cancelTag)
  let canceled ← settle c canceled
  check (sameSnapshot old.m canceled.m && canceled.m.prompt.isNone) "Cancel preparing page lost prior graph"
  verifyPrepared c 0
  let (pending,_) ← openPhysical c canceled path
  let progress ← waitProgress c pending
  let resized ← events c progress [.resize 900 760]
  check (resized.setting != progress.setting) "Resize did not change setting"
  let final ← settle c resized
  check (final.m.file == some path && freshMatches final) "Viewport fallback failed"
  verifyPrepared c 0
  let selected ← IO.FS.readFile path
  let reads ← Std.Mutex.new 0
  let files : Outside.Files := {Outside.Files.onDisk with read := fun p => do
    if p == path then
      let n ← reads.atomically (modifyGet fun n => (n,n+1))
      return .ok (if n < 2 then selected else "{}")
    else Outside.Files.onDisk.read p}
  let changed ← context rt true files .none true
  let old ← initial changed (plainDoc "Previous graph unchanged by replacement")
  let (pending,_) ← openPhysical changed old path
  let failed ← settle changed pending
  check ((error? failed.m).any (·.contains "changed during open") &&
    sameSnapshot old.m failed.m && (← reads.atomically get) == 3) "Prepared file snapshot was not revalidated"
  verifyPrepared changed 0
  snap dir "10-resized-fallback" final
  IO.println "PASS actual preparation cancel, resized viewport fallback and post-preparation selected bytes revalidation"

structure Bench where
  scene : Scene
  doc : Document
  file : Option String
  sources : List LibrarySource

unsafe def bench (rt : Run.Runtime) (asyncRead : Bool) (dir : System.FilePath) (path : String) (prepare : Bool := false) (prior : Option String := none) : IO Bench := do
  let oldDoc ← match prior with | some p => CamExport.readDoc p | none => pure (plainDoc "Current document stays visible while opening")
  let c ← context rt asyncRead .onDisk .none prepare
  let old ← initial c oldDoc prior
  let typed ← prepareOpen c old path
  let t ← IO.monoNanosNow
  let (first,ack) ← turn c typed (script "<enter>") "large-authority-submit"
  let ackAt ← IO.monoNanosNow
  if asyncRead then
    check ((loading? first.m).any (·.1 == path) && sameSnapshot old.m first.m) "Actual large read did not acknowledge before replacement"
    snap dir "06-large-pending" first
  else
    check (first.m.file == some path && first.m.prompt.isNone) "Synchronous baseline did not install saved authority"
  let mut w := first
  let mut acceptedAt := if w.m.file == some path then ackAt else 0
  let mut acceptedFrame : Turn := if acceptedAt != 0 then ack else default
  let mut progressSeen := false
  while ← c.busy do
    check (((← IO.monoNanosNow)-t)/1000000 < 65000) "Large saved open timeout"
    IO.sleep 16
    let (next,stats) ← turn c w
    if !progressSeen && (loadingProgress? next.m).isSome then
      progressSeen := true
      if prior.isNone then snap dir "08-preparing-progress" next
    if acceptedAt == 0 && next.m.file == some path then
      acceptedAt ← IO.monoNanosNow
      acceptedFrame := stats
    w := next
  let done ← IO.monoNanosNow
  check (acceptedAt != 0 && w.m.file == some path && w.m.prompt.isNone && LeanData.isAuthoritative w.m.doc &&
    w.m.undo.isEmpty && w.m.redo.isEmpty && !w.m.dirty) "Large saved authority not accepted exactly"
  check (!prepare || (acceptedFrame.prepared && progressSeen)) "Expected actual prepared acceptance and progress"
  verifyPrepared c (if prepare then 1 else 0)
  let external ← CamExport.readDoc path
  check (SavedOpen.sameDocument external w.m.doc && freshMatches w) "Saved authority or fresh layout differs"
  IO.println s!"BENCH async={asyncRead} prepare={prepare} prior={repr prior} path={path} ack_us={ack.totalUs} accepted_us={(acceptedAt-t)/1000} settle_us={(done-t)/1000} accepted_respond_us={acceptedFrame.respondUs} accepted_frame_us={acceptedFrame.frameUs} cells={w.m.doc.cells.size}"
  if asyncRead && prior.isNone then snap dir (if prepare then "09-prepared-accepted" else "07-large-accepted") w
  return ⟨w.scene,w.m.doc,w.m.file,w.m.documentSources⟩

end Progred.NativeSavedOpenCheck

open Progred.NativeSavedOpenCheck in
unsafe def main (args : List String) : IO Unit := do
  let dir : System.FilePath := args.headD ".lake/build/native-saved-open-evidence"
  IO.FS.createDirAll dir
  let rt ← Progred.Run.Runtime.load
  exactGuards
  quitStops
  interaction rt dir
  libraries rt dir
  platformDialog rt dir
  changedDuringRead rt dir
  let path := args[1]?.getD "Progred/Completion.lean.gid"
  preparedControls rt dir path
  let a ← bench rt false dir path
  let b ← bench rt true dir path
  check (a.scene == b.scene && Progred.SavedOpen.sameDocument a.doc b.doc && a.file == b.file && a.sources == b.sources) "Sync/async settled exact source scene or graph differs"
  let c ← bench rt true dir path true
  check (b.scene == c.scene && Progred.SavedOpen.sameDocument b.doc c.doc && b.file == c.file && b.sources == c.sources) "Prepared settled exact source scene or graph differs"
  let scrub := "Progred/Scrub.lean.gid"
  let d ← bench rt true dir scrub false (some path)
  let e ← bench rt true dir scrub true (some path)
  check (d.scene == e.scene && Progred.SavedOpen.sameDocument d.doc e.doc && d.file == e.file && d.sources == e.sources) "Prepared switched authority differs"
  IO.println "PASS exact synchronous, asynchronous and prepared source graph, source attribution and settled scene"
