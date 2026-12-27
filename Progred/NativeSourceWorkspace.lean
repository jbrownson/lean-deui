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

/-- The command is intentionally unavailable without explicit opt-in to
a trusted local codebase. Source elaboration can execute compile-time IO. -/
def rootArg : List String → Except String (Option String)
  | ["--source-root"] => .error "--source-root requires a trusted checkout directory"
  | "--source-root" :: root :: rest => do
    if root.isEmpty || root.startsWith "--" then
      throw "--source-root requires a trusted checkout directory"
    let later ← rootArg rest
    if later.isSome then throw "Specify only one trusted source workspace"
    return some root
  | "--lib" :: _ :: rest => rootArg rest
  | _ :: rest => rootArg rest
  | [] => .ok none

/-- Enumerate actual implementation modules, not separately curated
snapshots. Skip symbolic directories and files; the root itself is
resolved once. No source is read or elaborated during discovery. -/
def discover (root : String) : IO Workspace := do
  let root ← IO.FS.realPath ⟨root⟩
  let mut modules := #[]
  for dir in ["Deui","Progred"] do
    let base := root / dir
    if (← base.symlinkMetadata.toBaseIO).toOption.any (·.type == .dir) then
      let paths ← base.walkDir fun p => do
        return (← p.symlinkMetadata.toBaseIO).toOption.any (·.type == .dir)
      for path in paths do
        if path.toString.endsWith ".lean" &&
          (← path.symlinkMetadata.toBaseIO).toOption.any (·.type == .file) then
          modules := modules.push ((path.toString.drop (root.toString.length + 1)).toString)
  for top in ["Deui.lean","Progred.lean"] do
    if (← (root / top).symlinkMetadata.toBaseIO).toOption.any (·.type == .file) then
      modules := modules.push top
  if modules.isEmpty then
    throw (IO.userError "No Progred/Deui source modules in the trusted workspace")
  return ⟨root, modules.toList.mergeSort (· ≤ ·)⟩

private def failure (m : Model) (browser : Browser) (message : String) : Model :=
  { m with openAsked := none, prompt := some (.browse { browser with problem := some message }) }

/-- All module switching crosses the existing document-open boundary.
No stored graph, edit history or Back trail can carry across the switch. -/
def opened (m : Model) (doc : Document) : Model :=
  let m := Protocol.exampleOpened m (.ok doc)
  (m.change (.preset .slim)).folding (LeanData.initialFolds doc)

/-- Opening a module establishes a new isolated reading document.
Neither editing history nor either pane's navigation history leaks from
a previously opened module. No path is assigned to the snapshot. -/
theorem opened_clean (m : Model) (doc : Document) :
    let next := opened m doc
    next.doc = doc ∧ next.undo = [] ∧ next.redo = [] ∧ next.trail = [] ∧
      next.otherTrail = [] ∧ next.focus = none ∧ next.otherFocus = none ∧
      next.file = none ∧ next.dirty = false ∧ next.preset = .slim :=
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

unsafe def importModule (absolute : System.FilePath) (label : String) : IO Document := do
  IO.FS.withTempFile fun _ temporary => do
    -- Source commands may write console output. Do not capture arbitrary
    -- stdout/stderr in GUI memory; diagnostics have their own bounded reply.
    let child ← IO.Process.spawn {
      cmd := (← IO.appPath).toString,
      args := #["--trusted-source-worker", absolute.toString, label, temporary.toString],
      stdin := .null, stdout := .null, stderr := .null }
    let exitCode ← child.wait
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

/-- The compiler is called only after the opted-in workspace's chooser
submits a path from its real catalog. An import failure leaves the old
document and dirty/history state intact. -/
unsafe def respond (ws : Workspace) (m : Model) : IO Model := do
  let some (.source path) := m.openAsked | return m
  let some (.browse b) := m.prompt | return { m with openAsked := none }
  unless b.view == .sourceWorkspace && m.sourceModules.contains path && ws.modules.contains path do
    return failure m b "The module is not in this trusted workspace"
  try
    let absolute := ws.root / path
    let actual ← IO.FS.realPath absolute
    unless actual == absolute && (← actual.symlinkMetadata).type == .file do
      return failure m b "Source path no longer names the original workspace file"
    unless (← actual.metadata).byteSize.toNat ≤ sourceLimit do
      return failure m b "Source module exceeds the native reader's 1 MiB limit"
    let bytes ← IO.FS.readBinFile absolute
    let doc ← importModule absolute path
    unless (← IO.FS.readBinFile absolute) == bytes do
      return failure m b "Source changed during import; choose the module again"
    unless (doc.root.bind (·.field? LeanData.sourceFile)).bind Value.text? == some path do
      return failure m b "Imported graph has the wrong source path"
    match LeanData.exportBytes doc with
    | .ok exported =>
      if exported == bytes.data.toList then return opened m doc
      else return failure m b "Imported graph did not reproduce exact source bytes"
    | .error message => return failure m b message
  catch e => return failure m b (toString e)

/-- Native Main and physical acceptance use the same bridge; normal
clipboard, file, and projection effects continue through the usual path. -/
unsafe def withWorkspace (ws : Workspace) (give : Outside.Effects) : Outside.Effects :=
  ⟨give.copy, fun m => do
    if !(m.openAsked matches some (.source _)) then return ← give.respond m
    let changed ← respond ws m.taken
    let ordinary ← give.respond changed.taken
    return changed.emitted ++ ordinary⟩

/-- info: 'Progred.NativeSourceWorkspace.opened_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.NativeSourceWorkspace.opened_clean

end Progred.NativeSourceWorkspace
