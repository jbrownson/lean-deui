import Progred.GidText.Selective
import Progred.Outside
import Progred.LeanAuthoritative.Capture
import Progred.LeanCompilerStore

/-!
Native implementation reading. The opt-in workspace supplies the actual
source paths; choosing ordinary Lean captures complete authoritative Syntax
via the real trusted frontend and opens an untitled editable graph. Saved
Lean GIDs open unchanged. Failed capture preserves a clearly labelled
reading snapshot, including the exact unread source remainder.
The editor's generic outline and reference graph then do the navigation.
The common editor has no source compiler or filesystem discovery.
-/

open Progred
namespace Progred.NativeSourceWorkspace

structure Workspace where
  root : System.FilePath
  modules : List String

/-- Native launch exposes ordinary source-opening actions without trusting
a folder or spending work on discovery. Only the host installs this
session capability. Keeping startup and physical acceptance on the same
constructor prevents a source mode creeping back into the launcher. -/
def available (m : Model) (base : String) : Model :=
  { m with nativeSource := true, sourceBase := base, sourceFolder := none, sourceModules := [] }

/-- Discover ordinary Lean source and .lean.gid files recursively, without reading or
elaborating them. Hidden/generated directories and symbolic links are not
entered; bounded discovery prevents an accidentally broad folder selection
from making an unusable catalog. The caller asks for explicit folder trust
before this operation. -/
def discover (root : String) : IO Workspace := do
  let root ← IO.FS.realPath ⟨root⟩
  unless (← root.symlinkMetadata).type == .dir do
    throw (IO.userError "Choose a directory containing Lean source files")
  let mut pending : List (System.FilePath × String) := [(root, "")]
  let mut modules := #[]
  let mut visited := 0
  for _ in [:4096] do
    let (directory, relative) :: rest := pending | break
    pending := rest
    unless (← IO.FS.realPath directory) == directory do
      throw (IO.userError "Workspace directory changed during discovery")
    let entries ← directory.readDir
    visited := visited + entries.size
    if visited > 16384 then
      throw (IO.userError "Workspace is too broad; choose a smaller source folder")
    for entry in entries do
      let name := entry.fileName
      if name.startsWith "." || name == "node_modules" then continue
      let path := entry.path
      let rel := if relative.isEmpty then name else relative ++ "/" ++ name
      match (← path.symlinkMetadata.toBaseIO).toOption.map (·.type) with
      | some IO.FS.FileType.dir => pending := (path, rel) :: pending
      | some IO.FS.FileType.file =>
        if name.endsWith ".lean" || name.endsWith ".lean.gid" then
          modules := modules.push rel
          if modules.size > 2048 then
            throw (IO.userError "Workspace has too many modules; choose a smaller source folder")
      | _ => pure ()
  unless pending.isEmpty do
    throw (IO.userError "Workspace has too many directories; choose a smaller source folder")
  if modules.isEmpty then
    throw (IO.userError "No Lean source or .lean.gid modules in this folder")
  return ⟨root, modules.toList.mergeSort (· ≤ ·)⟩

private def failure (m : Model) (browser : Browser) (message : String) : Model :=
  { m with openAsked := none, prompt := some (.browse { browser with problem := some message }) }

/-- All module switching crosses the existing document-open boundary.
No stored graph, edit history or Back trail can carry across the switch. -/
def opened (m : Model) (doc : Document) : Model :=
  let m := Protocol.exampleOpened m (.ok doc)
  m.folding (LeanData.initialFolds doc)

/-- Opening a module establishes a new isolated reading document.
Neither editing history nor either pane's navigation history leaks from
a previously opened module. No save path is assigned to imported text. -/
theorem opened_clean (m : Model) (doc : Document) :
    let next := opened m doc
    next.doc = doc ∧ next.undo = [] ∧ next.redo = [] ∧ next.trail = [] ∧
      next.otherTrail = [] ∧ next.focus = none ∧ next.otherFocus = none ∧
      next.file = none ∧ next.dirty = false ∧ next.preset = .all :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Bounds on the trusted reader's input and response; unusually large
modules can still be imported separately by the native command-line tool. -/
def sourceLimit : Nat := 1024 * 1024
def graphLimit : Nat := 64 * 1024 * 1024

/-- A failed or unsupported authoritative capture is still useful to read.
Only the real parser's captured prefix supplies structure; no second
elaboration (or source execution) is attempted. Preserve exact bytes,
including the unread suffix, with an explicit historical import problem. -/
private def snapshot (label : String) (bytes : ByteArray) (capture : LeanCompile.SourceCapture)
    (problem : String) : IO Document := do
  let result := LeanImport.fromSyntax bytes capture.header (capture.commands.map (·.stx))
    capture.refs [problem] true
  let doc ← LeanImport.asDocument label result
  let some root := doc.root.bind (fun r => r.setStep (.key LeanData.sourceImportProblem)
    (.text ((problem.take 1024).toString)))
    | throw (IO.userError "Missing reading snapshot root")
  return { doc with
    root := some root
    cells := doc.cells.insert LeanData.sourceImportProblem (Builtin.named "Authoritative import problem") }

/-- A fresh process owns each trusted import. Lean's importing and
initializer flags are global and not safe to toggle concurrently with
the editor's ordinary evaluation worker. Its working directory is the
chosen source root for actual module identity/dependencies; the saved
virtual filename is absolute so filename-sensitive code keeps its context.
Only a bounded compact GID response or diagnostic crosses back. -/
unsafe def worker (absolute label output : String) : IO Unit := do
  try
    Lean.enableInitializersExecution
    discard <| Run.Runtime.initRequiredSearchPath
    unless (← (System.FilePath.mk absolute).metadata).byteSize.toNat ≤ sourceLimit do
      throw (IO.userError "Source module exceeds the native reader's 1 MiB limit")
    let bytes ← IO.FS.readBinFile absolute
    let some source := String.fromUTF8? bytes | throw (IO.userError "Source is not valid UTF-8")
    let moduleName ← Lean.moduleNameOfFileName ⟨absolute⟩ (some (← IO.currentDir))
    let capture ← LeanCompile.captureSource absolute source moduleName true
    let fallback := fun problem => do
      let doc ← snapshot label bytes capture problem
      pure (doc,GidText.writeCompactIds doc)
    let (doc,graph) ← match capture.problem with
      | some problem => fallback (problem.replace absolute label)
      | none =>
        -- Complete graph capture, exact decoded Syntax and bytes before
        -- treating it as authority. The bounded local-alias transport has
        -- a generic exact inverse; parsing once in the receiving process is
        -- sufficient. Do not repeat quadratic human-readable binder work.
        try
          unless capture.commands.back?.any (fun c => c.stx.isOfKind ``Lean.Parser.Command.eoi) do
            throw (IO.userError "Capture does not end at the compiler's end-of-input command")
          let raw ← LeanSyntax.makeDocument absolute moduleName source capture.header capture.commands
          let original ← LeanSyntax.getOK (LeanAuthoritative.toEditor raw capture.refs (some label))
          let editor := (← LeanCompilerStore.detach original).graph
          let decoded ← LeanSyntax.getOK (LeanAuthoritative.decodeEditor editor)
          LeanCompile.assertCommands capture.header capture.commands decoded
          LeanCompile.checkByteExport decoded bytes
          let graph := GidText.writeCompactSelective editor
          unless graph.utf8ByteSize ≤ graphLimit do
            throw (IO.userError "Authoritative graph exceeds the native reader's 64 MiB limit")
          pure (editor,graph)
        catch e => fallback ("Authoritative encoding unavailable: " ++ toString e)
    match LeanData.exportBytes doc with
    | .error message => throw (IO.userError message)
    | .ok exported =>
      unless exported == bytes.data.toList do
        throw (IO.userError "Imported graph did not reproduce exact source bytes")
    unless graph.utf8ByteSize ≤ graphLimit do
      throw (IO.userError "Imported graph exceeds the native reader's 64 MiB limit")
    IO.FS.writeFile output ("ok\n" ++ graph)
  catch e => IO.FS.writeFile output ("error\n" ++ ((toString e).take 1024).toString)

/-- A native import still belongs to the current open action. Bound its
synchronous worker wait; process separation is not a security sandbox. -/
private def waitFor (child : IO.Process.Child cfg) : IO UInt32 := do
  let deadline := (← IO.monoMsNow) + 60 * 1000
  repeat
    if let some code ← child.tryWait then return code
    if ← IO.checkCanceled then
      child.kill
      discard <| child.wait
      throw (IO.userError "Lean source import cancelled")
    if (← IO.monoMsNow) ≥ deadline then
      child.kill
      discard <| child.wait
      throw (IO.userError "Lean source import exceeded 60 seconds")
    IO.sleep 20

private def cancelled : IO Unit := do
  if ← IO.checkCanceled then throw (IO.userError "Source open cancelled")

unsafe def importModule (absolute root : System.FilePath) (label : String) : IO Document := do
  cancelled
  IO.FS.withTempFile fun _ temporary => do
    -- Source commands may write console output. Do not capture arbitrary
    -- stdout/stderr in GUI memory; diagnostics have their own bounded reply.
    let child ← IO.Process.spawn {
      cmd := (← IO.appPath).toString,
      args := #["--trusted-source-worker", absolute.toString, label, temporary.toString],
      cwd := some root,
      stdin := .null, stdout := .null, stderr := .null, setsid := true }
    let exitCode ← waitFor child
    cancelled
    unless exitCode == 0 do throw (IO.userError s!"Native source worker exited with status {exitCode}")
    unless (← temporary.metadata).byteSize.toNat ≤ graphLimit + 16 do
      throw (IO.userError "Native source worker response exceeded the limit")
    let response ← IO.FS.readFile temporary
    if response.startsWith "error\n" then
      throw (IO.userError (response.drop 6).toString)
    unless response.startsWith "ok\n" do
      throw (IO.userError "Native source worker did not return a graph")
    match ← GidText.parse (response.drop 3).toString with
    | .ok doc => cancelled; pure doc
    | .error e => throw (IO.userError e)

/-- Read a chosen source path via the actual Lean frontend in a fresh
worker. The parent verifies that the file and the resulting bytes and
label agree. Neither discovery nor opening a picker reaches this boundary. -/
private unsafe def importExact (absolute root : System.FilePath) (label : String) : IO Document := do
  cancelled
  let actual ← IO.FS.realPath absolute
  unless actual == absolute && (← actual.symlinkMetadata).type == .file do
    throw (IO.userError "Source path no longer names the chosen file")
  unless (← actual.metadata).byteSize.toNat ≤ sourceLimit do
    throw (IO.userError "Source module exceeds the native reader's 1 MiB limit")
  let bytes ← IO.FS.readBinFile absolute
  let doc ← importModule absolute root label
  unless (← IO.FS.realPath absolute) == absolute && (← IO.FS.readBinFile absolute) == bytes do
    throw (IO.userError "Source changed during import; choose it again")
  unless (doc.root.bind (·.field? LeanData.sourceFile)).bind Value.text? == some label do
    throw (IO.userError "Imported graph has the wrong source path")
  unless (LeanData.isAuthoritative doc) || (LeanData.importProblem? doc).isSome do
    throw (IO.userError "Native import did not establish compiler authority or explain the reading fallback")
  match LeanData.exportBytes doc with
  | .ok exported =>
    unless exported == bytes.data.toList do
      throw (IO.userError "Imported graph did not reproduce exact source bytes")
    return doc
  | .error message => throw (IO.userError message)

structure OpenedSource where
  doc : Document
  file : Option String := none
  libraries : Outside.LoadedLibraries := {}

def applyOpened (m : Model) (result : OpenedSource) : Model :=
  match result.file with
  | none => opened m result.doc
  | some path =>
    (Protocol.opened m path (.ok result.doc) result.libraries.cells result.libraries.sources).folding
      (LeanData.initialFolds result.doc)

/-- Saved compiler GIDs are ordinary graph documents, not a request to
elaborate them. The trusted folder catalog names an existing regular file;
retain its file path and identities exactly, without source conversion. -/
private def openSaved (absolute : System.FilePath) : IO OpenedSource := do
  cancelled
  unless (← IO.FS.realPath absolute) == absolute &&
      (← absolute.symlinkMetadata).type == .file do
    throw (IO.userError "Saved graph path no longer names the chosen file")
  unless (← absolute.metadata).byteSize.toNat ≤ graphLimit do
    throw (IO.userError "Saved Lean graph exceeds the native reader's 64 MiB limit")
  let bytes ← IO.FS.readBinFile absolute
  let some text := String.fromUTF8? bytes | throw (IO.userError "Saved graph is not valid UTF-8")
  let doc ← LeanSyntax.getOK (← GidText.parse text)
  cancelled
  unless (← IO.FS.realPath absolute) == absolute && (← IO.FS.readBinFile absolute) == bytes do
    throw (IO.userError "Saved graph changed during open; choose it again")
  let hasCompiler := doc.root.any (fun r => (r.field? LeanData.compilerGraphVersionField).isSome)
  unless LeanData.isAuthoritative doc || (!hasCompiler && (LeanData.sourcePath? doc).isSome) do
    throw (IO.userError "Workspace .lean.gid is not a supported Lean graph or legacy source snapshot")
  let libraries ← LeanSyntax.getOK (← Outside.loadDocumentLibraries Outside.Files.onDisk absolute.toString doc)
  return ⟨doc,some absolute.toString,libraries⟩

private def workspaceRequestValid (ws : Workspace) (m : Model) (b : Browser) (path : String) : Bool :=
  m.nativeSource && b.view == .sourceWorkspace &&
  m.sourceFolder == some ws.root.toString && m.sourceModules.contains path && ws.modules.contains path

private unsafe def loadWorkspace (ws : Workspace) (path : String) : IO OpenedSource := do
  cancelled
  let absolute := ws.root / path
  if path.endsWith ".lean.gid" then return ← openSaved absolute
  return ⟨← importExact absolute ws.root path,none,{}⟩

/-- The compiler is called only after the trusted workspace's chooser
submits a real current catalog module. A failed import keeps the document,
dirty state and history intact. A stale or forged request is inert.
This direct helper shares the async host's actual load/consent boundary. -/
unsafe def respond (ws : Workspace) (m : Model) : IO Model := do
  let some (.source path) := m.openAsked | return m
  let some (.browse b) := m.prompt | return { m with openAsked := none }
  unless workspaceRequestValid ws m b path do
    return failure m b "The module is not in this trusted workspace"
  try return applyOpened m (← loadWorkspace ws path)
  catch e => return failure m b (toString e)

/-- Folder trust is explicit and limited to the session. Cancel and failed
discovery preserve the old trusted catalog as well as the current document. -/
unsafe def respondRoot (held : IO.Ref (Option Workspace)) (m : Model) : IO Model := do
  let some (.sourceRoot path) := m.openAsked | return m
  let some (.browse b) := m.prompt | return { m with openAsked := none }
  unless m.nativeSource && b.view == .sourceWorkspacePath && b.query.text == path do
    return { m with openAsked := none }
  try
    let ws ← discover path
    held.set (some ws)
    return { m with
      sourceFolder := some ws.root.toString, sourceModules := ws.modules,
      openAsked := none, prompt := some (.browse { view := .sourceWorkspace }), drag := none }
  catch e => return failure m b (toString e)

private def fileRequestValid (m : Model) (b : Browser) (path : String) : Bool :=
  m.nativeSource && b.view == .sourceFile path && path.endsWith ".lean"

private unsafe def loadFile (path : String) : IO OpenedSource := do
  cancelled
  unless (← (System.FilePath.mk path).symlinkMetadata).type == .file do
    throw (IO.userError "Choose an ordinary Lean source file, not a symbolic link")
  let absolute ← IO.FS.realPath ⟨path⟩
  unless absolute.toString.endsWith ".lean" do throw (IO.userError "Choose a Lean source file")
  let here ← IO.FS.realPath (← IO.currentDir)
  -- File Import within the launched checkout keeps its logical
  -- project module identity. Otherwise its parent is the standalone root.
  let root ← if (← Lean.searchModuleNameOfFileName absolute [here]).isSome then
    pure here
  else match absolute.parent with
    | some parent => pure parent
    | none => throw (IO.userError "Source file has no containing folder")
  return ⟨← importExact absolute root absolute.toString,none,{}⟩

/-- Explicit File > Import imports one Lean file, independent of workspace
trust, as a new untitled graph. The existing trust card must match. -/
unsafe def respondFile (m : Model) : IO Model := do
  let some (.sourceFile path) := m.openAsked | return m
  let some (.browse b) := m.prompt | return { m with openAsked := none }
  unless fileRequestValid m b path do return { m with openAsked := none }
  try return applyOpened m (← loadFile path)
  catch e => return failure m b (toString e)

/-- One explicitly authorized current source open, never a document
    mutation until its native worker has produced an exact graph. -/
structure SourceJob where
  intent : FileIntent
  label : String
  generation : Nat
  prior : Browser
  load : IO OpenedSource

def SourceJob.view (job : SourceJob) : BrowseView := .sourceLoading job.intent job.label job.generation

def SourceJob.current (job : SourceJob) (m : Model) : Bool :=
  match m.prompt with
  | some (.browse b) => b.view == job.view
  | _ => false

structure SourceRunning where
  job : SourceJob
  task : Task (Except IO.Error OpenedSource)
  current : Bool := true

/-- The native host owns one running worker and, after cancellation, at
    most one queued latest request. Keeping this outside the graph avoids
    another saved projection/editor mode or an undo effect. -/
structure SourceWork where
  next : IO.Ref Nat
  running : IO.Ref (Option SourceRunning)
  queued : IO.Ref (Option SourceJob)
  wake : AsyncWake.Callback

def SourceWork.new (wake : AsyncWake.Callback := none) : IO SourceWork := do
  return ⟨← IO.mkRef 0, ← IO.mkRef none, ← IO.mkRef none,wake⟩

def SourceWork.busy (work : SourceWork) : IO Bool := do
  return (← work.running.get).isSome || (← work.queued.get).isSome

def SourceWork.begin (work : SourceWork) (m : Model) (prior : Browser)
    (intent : FileIntent) (label : String) (load : IO OpenedSource) : IO Model := do
  let generation ← work.next.modifyGet (fun n => (n,n+1))
  let job : SourceJob := ⟨intent,label,generation,prior,load⟩
  work.queued.set (some job)
  return { m with
    openAsked := none
    prompt := some (.browse { view := job.view })
    drag := none }

-- Poll only the latest matching visible loading card. Cancel kills the
-- child at its bounded wait point, or discards a finished pure decode.
-- Neither the preceding dirty graph nor its history is changed on cancel.
def SourceWork.poll (work : SourceWork) (m : Model) : IO (Model × Bool) := do
  let mut changed := false
  let mut current := m
  if let some running ← work.running.get then
    if ← IO.hasFinished running.task then
      work.running.set none
      if running.current && running.job.current current then
        current := match running.task.get with
          | .ok answer => applyOpened current answer
          | .error e => failure current running.job.prior (toString e)
        changed := true
    else if running.current && !running.job.current current then
      IO.cancel running.task
      work.running.set (some { running with current := false })
  if let some job ← work.queued.get then
    if !job.current current then work.queued.set none
    else if (← work.running.get).isNone then
      let task ← IO.asTask job.load
      AsyncWake.after work.wake (.source job.generation) task
      work.running.set (some ⟨job,task,true⟩)
      work.queued.set none
  return (current,changed)

/-- On native quit cancel a pending child. Its process wait checks
    cancellation every 20ms. A finished child may still be decoding; do
    not block shutdown indefinitely on that pure work. -/
def SourceWork.stop (work : SourceWork) : IO Unit := do
  work.queued.set none
  if let some running ← work.running.get then
    IO.cancel running.task
    for _ in [:10] do
      if ← IO.hasFinished running.task then break
      IO.sleep 20

/-- Native Main and physical acceptance install this same asynchronous
    bridge. The normal editor starts without a trusted workspace. The
    temporary loading card can be cancelled and never carries into a
    later graph; file, clipboard and projection effects share the host. -/
unsafe def withWorkspace (held : IO.Ref (Option Workspace)) (work : SourceWork)
    (give : Outside.Effects) : Outside.Effects :=
  ⟨give.copy, fun m => do
    let (current,polled) ← work.poll m.taken
    let changed ← match current.openAsked with
      | some (.sourceRoot _) => respondRoot held current
      | some (.sourceFile path) =>
        match current.prompt with
        | some (.browse b) =>
          if fileRequestValid current b path then work.begin current b .import_ path (loadFile path)
          else pure { current with openAsked := none }
        | _ => pure { current with openAsked := none }
      | some (.source path) =>
        match (← held.get),current.prompt with
        | some ws,some (.browse b) =>
          if workspaceRequestValid ws current b path then work.begin current b (if path.endsWith ".lean.gid" then .open_ else .import_) path (loadWorkspace ws path)
          else pure (failure current b "The module is not in this trusted workspace")
        | _,_ => pure { current with openAsked := none }
      | _ => if polled then pure current else return ← give.respond m
    let ordinary ← give.respond changed.taken
    return changed.emitted ++ ordinary⟩

/-- info: 'Progred.NativeSourceWorkspace.opened_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.NativeSourceWorkspace.opened_clean

end Progred.NativeSourceWorkspace
