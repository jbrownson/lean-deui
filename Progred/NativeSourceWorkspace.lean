import Progred.Outside
import Progred.LeanImport

/-!
Native implementation reading. The opt-in workspace supplies the actual
source paths; choosing one imports that file via the normal trusted Lean
frontend, checks exact byte export, and opens an untitled GID snapshot.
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

/-- Discover ordinary Lean source files recursively, without reading or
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
        if name.endsWith ".lean" then
          modules := modules.push rel
          if modules.size > 2048 then
            throw (IO.userError "Workspace has too many modules; choose a smaller source folder")
      | _ => pure ()
  unless pending.isEmpty do
    throw (IO.userError "Workspace has too many directories; choose a smaller source folder")
  if modules.isEmpty then
    throw (IO.userError "No Lean source modules in this folder")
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
a previously opened module. No path is assigned to the snapshot. -/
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

/-- A fresh process owns each trusted import. Lean's importing and
initializer flags are global and not safe to toggle concurrently with
the editor's ordinary evaluation worker. The same native executable
enters this explicitly named worker mode before loading its GUI runtime.
Only a bounded compact GID response or diagnostic crosses back. -/
unsafe def worker (absolute label output : String) : IO Unit := do
  try
    Lean.enableInitializersExecution
    let beside := (← IO.appPath).parent.bind (·.parent) |>.map (· / "lib" / "lean")
    Lean.initSearchPath (← Lean.findSysroot) beside.toList
    unless (← (System.FilePath.mk absolute).metadata).byteSize.toNat ≤ sourceLimit do
      throw (IO.userError "Source module exceeds the native reader's 1 MiB limit")
    let bytes ← IO.FS.readBinFile absolute
    let result ← LeanImport.importSource absolute bytes true
    if result.hasErrors then
      let diagnostic := (result.diagnostics.find? (·.contains ": error")).getD
        (result.diagnostics.headD "Lean rejected this source module")
      throw (IO.userError (diagnostic.replace absolute label))
    let doc ← LeanImport.asDocument label result
    match LeanData.exportBytes doc with
    | .error message => throw (IO.userError message)
    | .ok exported =>
      unless exported == bytes.data.toList do
        throw (IO.userError "Imported graph did not reproduce exact source bytes")
    let graph := GidText.writeCompact doc Builtin.library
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
    if (← IO.monoMsNow) ≥ deadline then
      child.kill
      discard <| child.wait
      throw (IO.userError "Lean source import exceeded 60 seconds")
    IO.sleep 20

unsafe def importModule (absolute : System.FilePath) (label : String) : IO Document := do
  IO.FS.withTempFile fun _ temporary => do
    -- Source commands may write console output. Do not capture arbitrary
    -- stdout/stderr in GUI memory; diagnostics have their own bounded reply.
    let child ← IO.Process.spawn {
      cmd := (← IO.appPath).toString,
      args := #["--trusted-source-worker", absolute.toString, label, temporary.toString],
      stdin := .null, stdout := .null, stderr := .null, setsid := true }
    let exitCode ← waitFor child
    unless exitCode == 0 do throw (IO.userError s!"Native source worker exited with status {exitCode}")
    unless (← temporary.metadata).byteSize.toNat ≤ graphLimit + 16 do
      throw (IO.userError "Native source worker response exceeded the limit")
    let response ← IO.FS.readFile temporary
    if response.startsWith "error\n" then
      throw (IO.userError (response.drop 6).toString)
    unless response.startsWith "ok\n" do
      throw (IO.userError "Native source worker did not return a graph")
    match ← GidText.parse (response.drop 3).toString with
    | .ok doc => pure doc
    | .error e => throw (IO.userError e)

/-- Read a chosen source path via the actual Lean frontend in a fresh
worker. The parent verifies that the file and the resulting bytes and
label agree. Neither discovery nor opening a picker reaches this boundary. -/
private unsafe def importExact (absolute : System.FilePath) (label : String) : IO Document := do
  let actual ← IO.FS.realPath absolute
  unless actual == absolute && (← actual.symlinkMetadata).type == .file do
    throw (IO.userError "Source path no longer names the chosen file")
  unless (← actual.metadata).byteSize.toNat ≤ sourceLimit do
    throw (IO.userError "Source module exceeds the native reader's 1 MiB limit")
  let bytes ← IO.FS.readBinFile absolute
  let doc ← importModule absolute label
  unless (← IO.FS.realPath absolute) == absolute && (← IO.FS.readBinFile absolute) == bytes do
    throw (IO.userError "Source changed during import; choose it again")
  unless (doc.root.bind (·.field? LeanData.sourceFile)).bind Value.text? == some label do
    throw (IO.userError "Imported graph has the wrong source path")
  match LeanData.exportBytes doc with
  | .ok exported =>
    unless exported == bytes.data.toList do
      throw (IO.userError "Imported graph did not reproduce exact source bytes")
    return doc
  | .error message => throw (IO.userError message)

/-- The compiler is called only after the trusted workspace's chooser
submits a real current catalog module. A failed import keeps the document,
dirty state and history intact. A stale or forged request is inert. -/
unsafe def respond (ws : Workspace) (m : Model) : IO Model := do
  let some (.source path) := m.openAsked | return m
  let some (.browse b) := m.prompt | return { m with openAsked := none }
  unless m.nativeSource && b.view == .sourceWorkspace &&
      m.sourceFolder == some ws.root.toString &&
      m.sourceModules.contains path && ws.modules.contains path do
    return failure m b "The module is not in this trusted workspace"
  try
    return opened m (← importExact (ws.root / path) path)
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

/-- Ordinary File > Open can import one Lean file, independent of the
workspace catalog. Choosing its final path does not grant the workspace
trust; the still-current file card must explicitly authorize elaboration.
The selected file is imported as a new untitled GID snapshot, never saved
back to the .lean path. -/
unsafe def respondFile (m : Model) : IO Model := do
  let some (.sourceFile path) := m.openAsked | return m
  let some (.browse b) := m.prompt | return { m with openAsked := none }
  unless m.nativeSource && b.view == .sourceFile path && path.endsWith ".lean" do
    return { m with openAsked := none }
  try
    unless (← (System.FilePath.mk path).symlinkMetadata).type == .file do
      throw (IO.userError "Choose an ordinary Lean source file, not a symbolic link")
    let absolute ← IO.FS.realPath ⟨path⟩
    unless absolute.toString.endsWith ".lean" do
      throw (IO.userError "Choose a Lean source file")
    return opened m (← importExact absolute absolute.toString)
  catch e => return failure m b (toString e)

/-- Native Main and physical acceptance use the same bridge. Session
workspace trust is held outside the graph; the ordinary editor starts
without it and can establish or replace it after launch. File, clipboard
and projection effects continue through the same host path. -/
unsafe def withWorkspace (held : IO.Ref (Option Workspace)) (give : Outside.Effects) : Outside.Effects :=
  ⟨give.copy, fun m => do
    let changed ← match m.openAsked with
      | some (.sourceRoot _) => respondRoot held m.taken
      | some (.sourceFile _) => respondFile m.taken
      | some (.source _) =>
        match ← held.get with
        | some ws => respond ws m.taken
        | none => pure { m.taken with openAsked := none }
      | _ => return ← give.respond m
    let ordinary ← give.respond changed.taken
    return changed.emitted ++ ordinary⟩

/-- info: 'Progred.NativeSourceWorkspace.opened_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.NativeSourceWorkspace.opened_clean

end Progred.NativeSourceWorkspace
