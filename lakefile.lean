import Lake
import Lean.Elab.ParseImportsFast
open Lake DSL

/-- Darwin exposes dlopen/dlsym via libSystem; ELF needs libdl. -/
private def nativeDlLinkArgs : Array String :=
  if System.Platform.isOSX then #[] else #["-ldl"]

/-- Cocoa requires the process's original OS thread. The Darwin screen
entry calls Lean's generated main after selecting its same-thread mode.
Only executables that can actually open native windows use this entry. -/
private def nativeGuiLinkArgs : Array String :=
  if System.Platform.isOSX then #["-Wl,-e,_deui_macos_main"] else nativeDlLinkArgs

/-- Native graphics/text headers are selected by each developer launcher.
Keep direct Lake/headless targets unchanged, but rebuild the C object
when the sourced native SDK configuration changes. -/
private def nativeSdkTrace : JobM BuildTrace := do
  if System.Platform.isOSX then
    if let some signature ← IO.getEnv "PROGRED_MACOS_NATIVE_TRACE" then
      return .ofHash (pureHash signature) "macOS native dependencies"
  else if let some signature ← IO.getEnv "PROGRED_LINUX_NATIVE_TRACE" then
    return .ofHash (pureHash signature) "Linux native dependencies"
  return .nil

package «lean-deui» where
  testDriver := "progred_play"
  testDriverArgs := #["smoke"]
  -- The text's native side opens HarfBuzz with `dlopen`.
  moreLinkArgs := nativeDlLinkArgs

/-- The library: edits, incremental functions, scenes, the column. -/
@[default_target]
lean_lib Deui

/-- The text's native side (native/text.c): how wide text is, and the
outlines it's drawn by, through HarfBuzz, which is opened with `dlopen` when
text is first measured; only its header is needed to build. The three fonts
(assets/) are assembled into it, so they're part of every program. -/
target text.o pkg : System.FilePath := do
  let src ← inputTextFile (pkg.dir / "native" / "text.c")
  let header ← inputTextFile (pkg.dir / "native" / "text.h")
  -- .incbin reads the raw font bytes, not merely these filenames.
  let sans ← inputFile (pkg.dir / "assets" / "NotoSans-Regular.ttf") false
  let mono ← inputFile (pkg.dir / "assets" / "NotoSansMono-Regular.ttf") false
  let strong ← inputFile (pkg.dir / "assets" / "NotoSans-SemiBold.ttf") false
  let src := src.zipWith (fun path _ => path) (Job.mixArray #[header, sans, mono, strong])
  let font (name : String) : String := "\"" ++ (pkg.dir / "assets" / name).toString ++ "\""
  buildO (pkg.buildDir / "native" / "text.o") src
    #["-I", (← getLeanIncludeDir).toString,
      s!"-DDEUI_FONT_SANS={font "NotoSans-Regular.ttf"}", s!"-DDEUI_FONT_MONO={font "NotoSansMono-Regular.ttf"}",
      s!"-DDEUI_FONT_STRONG={font "NotoSans-SemiBold.ttf"}"]
    #["-fPIC", "-O2"] "cc" (extraDepTrace := nativeSdkTrace)

target save.o pkg : System.FilePath := do
  let src ← inputTextFile (pkg.dir / "native" / "save.c")
  buildO (pkg.buildDir / "native" / "save.o") src
    #["-I", (← getLeanIncludeDir).toString] #["-fPIC", "-O2"] "cc"

extern_lib libsave pkg := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "save") #[← save.o.fetch]

target field.o pkg : System.FilePath := do
  let src ← inputTextFile (pkg.dir / "native" / "field.c")
  buildO (pkg.buildDir / "native" / "field.o") src
    #["-I", (← getLeanIncludeDir).toString] #["-fPIC", "-O2", "-fno-fast-math", "-ffp-contract=off"] "cc"

extern_lib libfield pkg := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "field") #[← field.o.fetch]


extern_lib libtext pkg := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "text") #[← text.o.fetch]

/-- The examples: the to-do list. -/
lean_lib Examples

/-- Plays events through the to-do list. -/
lean_exe todo where
  root := `Examples.TodoPlay

/-- The screen's native side (native/screen.c). SDL3, wgpu-native and ThorVG
are opened with `dlopen` when a window opens; only their headers are needed
to build. -/
target screen.o pkg : System.FilePath := do
  let src ← inputTextFile (pkg.dir / "native" / "screen.c")
  let textHeader ← inputTextFile (pkg.dir / "native" / "text.h")
  let delimHeader ← inputTextFile (pkg.dir / "native" / "delim.h")
  let wakeHeader ← inputTextFile (pkg.dir / "native" / "wake_gate.h")
  let src := src.zipWith (fun path _ => path) (Job.mixArray #[textHeader, delimHeader, wakeHeader])
  buildO (pkg.buildDir / "native" / "screen.o") src
    #["-I", (← getLeanIncludeDir).toString] #["-fPIC", "-O2"] "cc"
    (extraDepTrace := nativeSdkTrace)

/-- The delimiters the screen draws (native/delim.c). -/
target delim.o pkg : System.FilePath := do
  let src ← inputTextFile (pkg.dir / "native" / "delim.c")
  let textHeader ← inputTextFile (pkg.dir / "native" / "text.h")
  let delimHeader ← inputTextFile (pkg.dir / "native" / "delim.h")
  let src := src.zipWith (fun path _ => path) (Job.mixArray #[textHeader, delimHeader])
  buildO (pkg.buildDir / "native" / "delim.o") src #[] #["-fPIC", "-O2"] "cc"

target libscreen pkg : System.FilePath := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "screen") #[← screen.o.fetch, ← delim.o.fetch]

/-- The to-do list in a window. -/
lean_exe todo_window where
  root := `Examples.TodoWindow
  moreLinkObjs := #[libscreen]
  moreLinkArgs := nativeGuiLinkArgs

/-- The to-do list with 10,000 items, in a window. -/
lean_exe todo_long where
  root := `Examples.TodoLong
  moreLinkObjs := #[libscreen]
  moreLinkArgs := nativeGuiLinkArgs

/-- Boxes in a window: forms chosen for its width. -/
lean_exe boxes_window where
  root := `Examples.Boxes
  moreLinkObjs := #[libscreen]
  moreLinkArgs := nativeGuiLinkArgs

/-- Embedded inputs belong only to the leaf modules that read them with
`include_str`. Trace the actual bytes, including line endings, because
the embedded string is the document's exact source. -/
input_dir menuExampleFiles where
  path := "examples"
  text := false
  filter := .fileName #[
    "tour.gid", "projections.gid", "iop-tree.gid", "fidget-cube.gid",
    "nonogram.gid", "evidence.gid", "editor-source.gid",
    "programmable-slice.gid", "adaptive-slice.gid", "layer-strategy.gid", "region-strategy.gid", "clearance-study.gid", "woven-orb.gid", "fidget-cube-ideal-timeline.gid", "material-review.gid"]

input_file oddSquaresFile where
  path := "examples/odd-squares.gid"
  text := false

input_dir playFixtureFiles where
  path := "examples"
  text := false
  filter := .fileName #["observatory.gid", "print-shop.gid"]

/-- Separate roots avoid assigning the rest of Progred's modules the
embedded input's dependency trace. -/
lean_lib EmbeddedExamples where
  roots := #[`Embedded.Examples]
  needs := #[menuExampleFiles]

lean_lib EmbeddedOddSquares where
  roots := #[`Embedded.OddSquares]
  needs := #[oddSquaresFile]

lean_lib EmbeddedPlayFixtures where
  roots := #[`Embedded.PlayFixtures]
  needs := #[playFixtureFiles]

/-- Progred: a projectional editor, on deui. -/
@[default_target]
lean_lib Progred

/-- A spike: Lean built as data and run at run time. -/
lean_exe spike where
  root := `Spike.Runtime
  supportInterpreter := true

/-- Reads GID text files and writes them back, to check the two agree. -/
lean_exe selective_gid_check where
  root := `Spike.SelectiveGidCheck

lean_exe gid_round_trip where
  root := `Spike.RoundTrip

/-- Prints GID text files as the editor draws them, as plain text. -/
lean_exe gid_show where
  root := `Spike.ShowGid

/-- Plays keys through Progred with no window. -/
lean_exe progred_play where
  root := `Spike.Play
  supportInterpreter := true

/-- The native editor also reads the shipped source workspace through
Lean's compiler. Ensure the proof libraries and the remaining direct
source imports have their Lean artifacts, without linking auxiliary
executables. These are runtime files, not static inputs to Main, so
changing an unrelated proof must not by itself recompile or relink Main.
Every job must succeed before we supply the order-only trace.
Resolve and fetch the typed facets in the calling FetchM, so Lake's
memoization of recursive module jobs is single-threaded. In Lake 4.34,
PartialBuildKey.fetchIn of an explicit facet uses an asynchronous
Job.bindM; overlapping import graphs can schedule the same module
twice. This only changes discovery: the compiler jobs remain parallel. -/
target sourceWorkspaceOleans pkg : Unit := do
  let mut job := Job.nil
  for name in #[`Deui, `Progred] do
    let some lib := pkg.findLeanLib? name
      | error s!"source workspace library not found: {name}"
    job := job.mix (← lib.leanArts.fetch)
  for name in #[`Deui.WebWire, `Progred.CamExport, `Progred.LeanMixedPlan, `Progred.LeanSidecar] do
    let some mod := pkg.findModule? name
      | error s!"source workspace module not found: {name}"
    job := job.mix (← mod.leanArts.fetch)
  job.mapM fun _ => do
    newTrace "source workspace available"
    pure ()

/-- Progred, in a window. -/
lean_exe progred where
  root := `Progred.Main
  needs := #[sourceWorkspaceOleans]
  supportInterpreter := true
  moreLinkObjs := #[libscreen]
  moreLinkArgs := nativeGuiLinkArgs

/-- Times the editor on files, with no window. -/
lean_exe progred_measure where
  root := `Spike.Measure
  moreLinkObjs := #[libscreen]
  moreLinkArgs := nativeDlLinkArgs

/-- What the tools that run the editor with no window share, and the
candidate laws (`Spike/Candidates.lean`): statements with no proofs, built
so that each still means something of the code as it is. -/
lean_lib Spike where
  roots := #[`Spike.Walk, `Spike.Script, `Spike.Notebook, `Spike.Shown, `Spike.Candidates,
    `Spike.StockMemoChecks, `Spike.ProgressiveScheduleCheck]

/-- Prints how wide some texts are in each font. -/
lean_exe text_widths where
  root := `Spike.Widths

/-- File replacement and clipboard checks at the native boundary. -/
lean_exe progred_integrity where
  root := `Spike.Integrity
  moreLinkObjs := #[libscreen]
  moreLinkArgs := if System.Platform.isOSX then #["-Wl,-e,_deui_macos_integrity_main"] else nativeDlLinkArgs

/-- Headless validation of the real desktop dylib loader, and an optional window probe. -/
lean_exe native_deps_check where
  root := `Spike.NativeDependencies
  moreLinkObjs := #[libscreen]
  moreLinkArgs := nativeGuiLinkArgs

/-- An isolated experiment in compiler-assisted completion. -/
lean_exe completion_probe where
  root := `Spike.Completion
  supportInterpreter := true

/-- Export offline sampled CAM from the document's own Skinny function. -/
lean_exe progred_cam where
  root := `Progred.CamMain
  supportInterpreter := true

/-- Tests run actual structured CAD and CAM functions, not a duplicate model. -/
lean_exe cad_check where
  root := `Spike.CADCheck
  supportInterpreter := true

/-- Exact semantic base-preview memo regression through the real document. -/
lean_exe cam_memo_check where
  root := `Spike.CAMMemoCheck
  supportInterpreter := true

/-- Exact native per-column grid, reference plan and G-code parity. -/
lean_exe column_check where
  root := `Spike.ColumnCheck
  supportInterpreter := true

/-- Exact authored stock preview base memo, shared native and Wasm. -/
lean_exe stock_memo_check where
  root := `Spike.StockMemoCheck
  supportInterpreter := true

/-- Exact ideal volumetric rendering of the separate native fixture. -/
lean_exe ideal_sweep_check where
  root := `Spike.IdealSweepChecks
  supportInterpreter := true

lean_exe progressive_input_check where
  root := `Spike.ProgressiveInputCheck
  supportInterpreter := true

/-- Exact native scalar-field and actual typed preview/reference regression. -/
lean_exe native_exact_field_check where
  root := `Spike.NativeExactFieldCheck
  supportInterpreter := true

/-- Optional real native editor latency and byte-parity measurement. -/
lean_exe native_cad_latency where
  root := `Spike.NativeCadLatency
  supportInterpreter := true

/-- Exact native temporal stock and editor interaction regression. -/
lean_exe stock_timeline_check where
  root := `Spike.StockTimelineChecks
  supportInterpreter := true

/-- Native editor process with JSON/Canvas screen transport. -/
lean_exe progred_web where
  root := `Progred.WebMain
  supportInterpreter := true

lean_exe raster_window where
  root := `Spike.RasterWindow
  moreLinkObjs := #[libscreen]
  moreLinkArgs := nativeGuiLinkArgs

/-- Import actual Lean syntax trees as editable, lossless GID source blocks. -/
lean_exe progred_lean where
  root := `Progred.LeanImportMain
  supportInterpreter := true

/-- Scoped first stage: previously approved textual validation closure,
without the now graph-authoritative real exporter root. -/
lean_exe gid_seed_export where
  root := `Bootstrap.SeedMain
  supportInterpreter := true

/-- Trusted direct native artifact compiler, shared by GID module facets. -/
lean_exe gid_direct_compile where
  root := `Bootstrap.DirectCompile
  supportInterpreter := true

/-- Stage1: lossless full graph decoding/export, compiled from its own
authoritative graph via the restricted stage0. -/
lean_exe gid_build_export where
  root := `Progred.LeanBuildMain

/-- An integrity receipt binds the ignored compiler input to exactly the
graph/exporter dependency trace and produced bytes. A stale or manually
edited intermediate can never become source authority. -/
private def gidExportSeal (inputHash : Hash) (source : System.FilePath) : IO String := do
  return s!"{inputHash.hex}:{(Hash.ofByteArray (← IO.FS.readBinFile source)).hex}"

private def gidReceiptValid (inputHash : Hash) (source receipt : System.FilePath) : IO Bool := do
  try
    return (← IO.FS.readFile receipt) == (← gidExportSeal inputHash source)
  catch _ => return false

/-- Stage1 must independently validate and reproduce the exact source
used to compile its own real sole-authority GID root. The normal downstream
graph-input facet depends on this checked receipt, never on a cached
unverified Stage1 binary. No new tracked generated source. -/
target gidStage1Verified pkg : System.FilePath := do
  let gid := pkg.dir / "Progred" / "LeanBuildMain.lean.gid"
  let seedSource := pkg.buildDir / "gid-source" / "Progred" / "LeanBuildMain.lean"
  let verified := pkg.buildDir / "gid-stage1-verified" / "Progred" / "LeanBuildMain.lean"
  let dep ← inputBinFile gid
  let some exporter := pkg.findLeanExe? `gid_build_export
    | error "Stage1 exporter missing"
  let some seedChecker := pkg.findLeanExe? `gid_seed_export
    | error "Stage0 direct checker missing"
  let tool ← exporter.exe.fetch
  let checker ← seedChecker.exe.fetch
  ((dep.zipWith (·, ·) tool).zipWith (·, ·) checker).mapM fun ((graph,exe),checkExe) => do
    unless (← seedSource.pathExists) do error "Missing actual stage0 compiler input"
    addTrace (← (computeTrace seedSource : IO BuildTrace))
    let trace ← getTrace
    let receipt := verified.addExtension "seal"
    let valid ← gidReceiptValid trace.hash verified receipt
    let build := do
      createParentDirs verified
      removeFileIfExists receipt
      removeFileIfExists verified
      try
        -- Before executing the newly built Stage1 binary, directly
        -- elaborate the stored root Syntax through the independently
        -- built trusted seed, with the real active command token table.
        proc {cmd := checkExe.toString, args := #["--check-stage1-root",graph.toString]}
        proc {cmd := exe.toString, args := #[graph.toString,verified.toString,"Progred.LeanBuildMain"]}
        unless (← IO.FS.readBinFile verified) == (← IO.FS.readBinFile seedSource) do
          removeFileIfExists verified
          error "Stage1 source differs from the actual stage0 compiler input"
        unless (← (computeTrace gid : IO BuildTrace)).hash == dep.getTrace.hash do
          removeFileIfExists verified
          error "Exporter graph changed during stage1 verification"
        IO.FS.writeFile receipt (← gidExportSeal trace.hash verified)
      catch e =>
        removeFileIfExists verified
        removeFileIfExists receipt
        throw e
    if valid then
      buildFileUnlessUpToDate' verified build
    else
      buildAction trace (verified.addExtension "trace") do
        build
        clearFileHash verified
      setTrace (← fetchFileTrace verified)
    unless (← IO.FS.readBinFile verified) == (← IO.FS.readBinFile seedSource) do
      error "Stale stage1 source verification"
    return verified

-- Path.exists follows symlinks and can miss a dangling competing source.
private def directEntry (path : System.FilePath) : BaseIO Bool := do
  return (← path.symlinkMetadata.toBaseIO).isOk

/-- Check the actual transitive package-local text imports of the seed and
direct driver BEFORE fetching their executable facets. Otherwise a newly
converted dependency could recursively try to fetch its own compiler.
This is a discovery guard only; Lake still fetches normal artifact jobs. -/
private partial def checkBootstrapText (pkg : Package) (pending seen : List System.FilePath) : IO Unit := do
  match pending with
  | [] => pure ()
  | file :: rest =>
    if seen.contains file then
      checkBootstrapText pkg rest seen
    else
      if ← directEntry (file.addExtension "gid") then
        throw (IO.userError s!"Direct GID bootstrap dependency must remain ordinary text: {file}")
      let root ← IO.FS.realPath pkg.dir
      let actual ← IO.FS.realPath file
      -- Allow a canonical package-root alias (notably macOS /var), but
      -- reject any symlink introduced below the package root.
      unless file.toString.startsWith (pkg.dir.toString ++ "/") &&
          actual == root / relPathFrom pkg.dir file && (← file.symlinkMetadata).type == .file do
        throw (IO.userError s!"Noncanonical textual bootstrap dependency: {file}")
      let header ← Lean.parseImports' (← IO.FS.readFile file) file.toString
      let localImports := header.imports.toList.filterMap fun imp =>
        (pkg.findModule? imp.module).map (·.leanFile)
      checkBootstrapText pkg (localImports ++ rest) (file :: seen)

private def verifyBootstrapText (pkg : Package) : IO Unit :=
  checkBootstrapText pkg [pkg.dir / "Bootstrap/SeedMain.lean", pkg.dir / "Bootstrap/DirectCompile.lean"] []

/-- The actual Stage1 GID root alone still needs Stage0 text interchange.
Every other GID uses direct artifacts, never silent text fallback. -/
private def gidExport (mod : Module) (gid source : System.FilePath) :
    FetchM (Job System.FilePath) := withRegisterJob s!"{mod.name}:gid-source" do
  unless mod.name == `Progred.LeanBuildMain do error "Stage0 source interchange is restricted to the exporter root"
  verifyBootstrapText mod.pkg
  let some exporter := mod.pkg.findLeanExe? `gid_seed_export
    | error "Stage0 exporter missing"
  let dep ← inputBinFile gid
  let tool ← exporter.exe.fetch
  (dep.zipWith (·, ·) tool).mapM fun (input, exe) => do
    let trace ← getTrace
    let receipt := source.addExtension "seal"
    let valid ← gidReceiptValid trace.hash source receipt
    let build := do
      createParentDirs source
      removeFileIfExists receipt
      removeFileIfExists source
      proc {cmd := exe.toString, args := #[input.toString, source.toString, mod.name.toString]}
        (quiet := true)
      -- An edit during generation must not publish a source under an old trace.
      unless (← (computeTrace gid : IO BuildTrace)).hash == dep.getTrace.hash do
        error s!"GID changed during build: {gid}; retry"
      IO.FS.writeFile receipt (← gidExportSeal trace.hash source)
    if valid then
      buildFileUnlessUpToDate' source build
    else
      buildAction trace (source.addExtension "trace") do
        build
        clearFileHash source
      setTrace (← fetchFileTrace source)
    return source

private inductive GidRoute where
  | stock | seed | direct

/-- All GID authorities use one choice across input and native artifacts.
The explicit seed root exception breaks its actual dependency cycle. -/
private def gidRoute (mod : Module) : IO GidRoute := do
  let gid := mod.leanFile.addExtension "gid"
  unless ← directEntry gid do return .stock
  if ← directEntry mod.leanFile then
    throw (IO.userError s!"Competing .lean and .lean.gid module authorities: {mod.leanFile}")
  let root ← IO.FS.realPath mod.pkg.dir
  let actual ← IO.FS.realPath gid
  unless actual == mod.filePath root "lean.gid" && (← gid.symlinkMetadata).type == .file do
    throw (IO.userError s!"Wrong canonical GID module authority: {gid}")
  if mod.name == `Progred.LeanBuildMain then return .seed
  return .direct

private def directGraph (mod : Module) : System.FilePath :=
  mod.filePath (mod.pkg.buildDir / "gid-direct-input") "lean.gid"

private def directHeaderPath (mod : Module) : System.FilePath :=
  (directGraph mod).addExtension "header.json"

private def directCanonicalPath (mod : Module) : System.FilePath :=
  (directGraph mod).addExtension "canonical"

private def rawHash (path : System.FilePath) : IO Hash := do
  return Hash.ofByteArray (← IO.FS.readBinFile path)

private def directSnapshotMatches (mod : Module) (gid snapshot : System.FilePath) (bytes : ByteArray) : IO Bool := do
  try
    let root ← IO.FS.realPath mod.pkg.dir
    let build ← IO.FS.realPath mod.pkg.buildDir
    return (← IO.FS.realPath gid) == mod.filePath root "lean.gid" &&
      (← IO.FS.realPath snapshot) == mod.filePath (build / "gid-direct-input") "lean.gid" &&
      (← gid.symlinkMetadata).type == .file && (← snapshot.symlinkMetadata).type == .file &&
      (← IO.FS.readBinFile gid) == bytes && (← IO.FS.readBinFile snapshot) == bytes &&
      !(← directEntry mod.leanFile)
  catch _ => return false

private def directHeaderSeal (trace : Hash) (graph header canonical : System.FilePath) : IO String := do
  return s!"{trace.hex}:{(← rawHash graph).hex}:{(← rawHash header).hex}:{(← rawHash canonical).hex}"

-- Cache absence is normal, not an error in the enclosing Lake job log.
-- Keep all potentially failing validity reads together in IO, before lifting
-- the resulting Bool into JobM. The catch also covers concurrent deletion.
private def directIsFile (path : System.FilePath) : BaseIO Bool := do
  match (← path.symlinkMetadata.toBaseIO) with
  | .ok fileInfo => return fileInfo.type == IO.FS.FileType.file
  | .error _ => return false

private def directHeaderValid (trace : Hash) (snapshot header canonical receipt : System.FilePath)
    (bytes : ByteArray) : IO Bool := do
  try
    unless (← directIsFile snapshot) && (← directIsFile header) &&
      (← directIsFile canonical) && (← directIsFile receipt) do return false
    return (← IO.FS.readBinFile snapshot) == bytes &&
      (← IO.FS.readFile receipt) == (← directHeaderSeal trace snapshot header canonical)
  catch _ => return false

/-- Header discovery directly consumes validated stored pre-expansion Syntax,
not a generated text file. The ignored GID snapshot is byte-identical to its
single tracked input; both header and code compiler read that same snapshot. -/
private def directInputJob (mod : Module) (gid : System.FilePath) : FetchM (Job ModuleInput) :=
    withRegisterJob s!"{mod.name}:gid-direct-header" do
  unless (mod.weakLeanArgs ++ mod.leanArgs).isEmpty && !Lean.Internal.hasLLVMBackend () do
    error "Direct GID does not support extra Lean CLI arguments or LLVM output"
  verifyBootstrapText mod.pkg
  let some driver := mod.pkg.findLeanExe? `gid_direct_compile
    | error "Direct GID artifact driver missing"
  let dep ← inputBinFile gid
  let tool ← driver.exe.fetch
  let checked : Job System.FilePath ← gidStage1Verified.fetch
  let jobs := (dep.zipWith (·, ·) tool).zipWith (fun pair _ => pair) checked
  -- Header capture can block on a process task. Use an asynchronous
  -- callback as stock Module.recFetchInput does; all typed prerequisites
  -- were resolved in the original FetchM, not inside a dynamic Job bind.
  jobs.mapM fun (input, exe) => do
    -- The joined Stage1 verification must succeed before this callback,
    -- including on a warm cache. Its exporter output is not an input to
    -- direct stored-Syntax compilation, so a verified equivalent exporter
    -- edit must not change the semantic input trace of this module.
    setTrace (dep.getTrace.mix tool.getTrace)
    addTrace (.ofHash (pureHash "direct-gid-raw-v3") "direct GID raw input schema")
    addTrace (.ofHash (pureHash mod.name.toString) "logical GID module")
    let trace ← getTrace
    let snapshot := directGraph mod
    let headerFile := directHeaderPath mod
    let canonical := directCanonicalPath mod
    let candidate := canonical.addExtension "partial"
    let receipt := headerFile.addExtension "seal"
    let bytes ← IO.FS.readBinFile input
    unless Hash.ofByteArray bytes == dep.getTrace.hash do
      error "Direct GID changed before header discovery; retry"
    -- Remove only ignored text artifacts from any prior stock build of this
    -- pilot module. A virtual filename remains a diagnostic label, not input.
    let oldSource := mod.filePath (mod.pkg.buildDir / "gid-source") "lean"
    removeFileIfExists oldSource
    removeFileIfExists (oldSource.addExtension "seal")
    let valid ← directHeaderValid trace.hash snapshot headerFile canonical receipt bytes
    unless valid do
      buildAction trace (headerFile.addExtension "trace") do
        createParentDirs snapshot
        removeFileIfExists receipt
        removeFileIfExists headerFile
        removeFileIfExists snapshot
        removeFileIfExists candidate
        try
          IO.FS.writeBinFile snapshot bytes
          IO.FS.withFile (headerFile.addExtension "attempts") .append fun h =>
            h.putStrLn trace.hash.hex
          let result ← captureProc {cmd := exe.toString, args := #["--header", snapshot.toString,
            mod.name.toString, mod.pkg.dir.toString, mod.pkg.buildDir.toString, input.toString, candidate.toString]}
          let parsed : Except String Lean.ModuleHeader := Lean.Json.parse result >>= Lean.fromJson?
          let .ok _ := parsed | error "Direct GID compiler did not return a ModuleHeader"
          unless ← directSnapshotMatches mod input snapshot bytes do
            error "Direct GID changed during header discovery; retry"
          unless ← directIsFile candidate do error "Direct GID compiler did not return canonical graph identity"
          let same ← if ← directIsFile canonical then
            pure ((← IO.FS.readBinFile canonical) == (← IO.FS.readBinFile candidate))
            else pure false
          if same then
            removeFileIfExists candidate
          else
            removeFileIfExists canonical
            IO.FS.rename candidate canonical
          IO.FS.writeFile headerFile result
          IO.FS.writeFile receipt (← directHeaderSeal trace.hash snapshot headerFile canonical)
        catch e =>
          removeFileIfExists snapshot
          removeFileIfExists headerFile
          removeFileIfExists canonical
          removeFileIfExists candidate
          removeFileIfExists receipt
          throw e
    let parsed : Except String Lean.ModuleHeader := Lean.Json.parse (← IO.FS.readFile headerFile) >>= Lean.fromJson?
    let .ok header := parsed | error "Invalid direct GID header receipt"
    unless ← directSnapshotMatches mod input snapshot bytes do
      removeFileIfExists receipt
      error "Direct GID changed while accepting header; retry"
    let imports ← header.imports.mapM fun imp => do
      return ⟨imp, (← findModule? imp.module)⟩
    -- The raw receipt was verified above, including canonical bytes. Use
    -- the exact whole canonical graph (not text alone) as the semantic
    -- dependency trace; formatting or alias spelling need not elaborate.
    let canonicalMTime ← getMTime canonical
    let canonicalHash ← rawHash canonical
    let graphTrace : BuildTrace := {caption := canonical.toString, mtime := canonicalMTime, hash := canonicalHash}
    setTrace (graphTrace.mix tool.getTrace)
    addTrace (.ofHash (pureHash "direct-gid-canonical-v3") "direct GID graph identity")
    addTrace (.ofHash (pureHash mod.name.toString) "logical GID module")
    let semantic ← getTrace
    return {path := snapshot, header, imports, trace := semantic}

/-- Local conservative cache for direct legacy modules. The
stock Lake presetup/setup and downstream artifact facets remain in charge.
No remote/cache-archive behavior is promised by this experiment. -/
private def directOutputSeal (mod : Module) (trace : Hash) : IO String := do
  return s!"{trace.hex}:{(← rawHash mod.setupFile).hex}:{(← rawHash mod.oleanFile).hex}:{(← rawHash mod.ileanFile).hex}:{(← rawHash mod.cFile).hex}"

private def directOutputValid (mod : Module) (trace : Hash) (receipt : System.FilePath)
    (expectedSetup : String) : IO Bool := do
  try
    unless (← directIsFile mod.setupFile) && (← directIsFile receipt) &&
        (← directIsFile mod.oleanFile) && (← directIsFile mod.ileanFile) &&
        (← directIsFile mod.cFile) do
      return false
    return (← IO.FS.readFile mod.setupFile) == expectedSetup &&
      (← IO.FS.readFile receipt) == (← directOutputSeal mod trace)
  catch _ => return false

private def directArtifact (path : System.FilePath) (ext : String) (mtime : MTime) : IO Artifact := do
  return {descr := artifactWithExt (← rawHash path) ext, path, mtime}

private def directOutputs (mod : Module) : JobM ModuleOutputArtifacts := do
  -- Like stock Lake, expose the trace modification time and exact output
  -- byte hash. Avoid trusting a stale .hash sidecar for direct GID.
  let mtime ← getMTime mod.traceFile
  return {
    isModule := false
    olean := ← directArtifact mod.oleanFile "olean" mtime
    ilean := ← directArtifact mod.ileanFile "ilean" mtime
    c := ← directArtifact mod.cFile "c" mtime
  }

private def directArtifactsJob (mod : Module) : FetchM (Job ModuleOutputArtifacts) :=
    withRegisterJob mod.name.toString do
  verifyBootstrapText mod.pkg
  let some driver := mod.pkg.findLeanExe? `gid_direct_compile
    | error "Direct GID artifact driver missing"
  -- Resolve all typed facets while in the calling FetchM. In particular no
  -- asynchronous dynamic facet-key lookup from a Job.bindM continuation.
  let pre ← mod.presetup.fetch
  let setup ← mod.setup.fetch
  let tool ← driver.exe.fetch
  let jobs := (pre.zipWith (·, ·) setup).zipWith (fun pair exe => (pair.1,pair.2,exe)) tool
  jobs.mapM fun (presetup, setup, exe) => do
    setTrace presetup.trace
    addTrace (.ofHash (pureHash "direct-gid-artifacts-v2") "direct artifact schema")
    let trace ← getTrace
    let snapshot := directGraph mod
    let gid := mod.leanFile.addExtension "gid"
    let virtualFile := mod.filePath (mod.pkg.buildDir / "gid-source") "lean"
    unless presetup.srcFile == snapshot && setup.name == mod.name && !setup.isModule &&
        !presetup.isModule && !Lean.Internal.hasLLVMBackend () do
      error "Direct GID supports legacy non-LLVM modules"
    unless (mod.weakLeanArgs ++ mod.leanArgs).isEmpty do
      error "Direct GID does not silently ignore extra Lean CLI arguments"
    let expectedSetup := (Lean.toJson setup).pretty
    let before ← IO.FS.readBinFile snapshot
    unless (← directSnapshotMatches mod gid snapshot before) && !(← directEntry virtualFile) do
      error "Direct GID snapshot or authority changed before compilation; retry"
    let receipt := mod.traceFile.addExtension "direct-seal"
    let valid ← directOutputValid mod trace.hash receipt expectedSetup
    -- Lake's readTraceFile itself handles a missing file as .missing without
    -- logging an error; malformed existing metadata keeps its stock warning.
    let saved ← readTraceFile mod.traceFile
    let reused ← if valid then saved.replayCachedIfUpToDate trace.hash else pure false
    unless reused do
      buildAction trace mod.traceFile do
        let staged := mod.filePath (mod.pkg.buildDir / "gid-direct-artifacts") "artifacts"
        let partialDir := staged.addExtension "partial"
        removeFileIfExists receipt
        mod.clearOutputArtifacts
        mod.clearOutputHashes
        if ← staged.pathExists then IO.FS.removeDirAll staged
        if ← partialDir.pathExists then IO.FS.removeDirAll partialDir
        createParentDirs staged
        createParentDirs mod.setupFile
        IO.FS.writeFile mod.setupFile expectedSetup
        try
          -- Actual ordinary invocation: setup/importArts/dynlibs/options from
          -- Lake, no file-mode text fallback, no independently chosen CLI.
          IO.FS.withFile (receipt.addExtension "attempts") .append fun h =>
            h.putStrLn trace.hash.hex
          proc {
            cmd := exe.toString
            args := #["--compile", snapshot.toString, mod.setupFile.toString, virtualFile.toString, staged.toString,
               mod.name.toString, mod.pkg.dir.toString, mod.pkg.buildDir.toString, gid.toString]
            env := #[("LEAN_PATH", (← getLeanPath).toString)]
          }
          unless (← directSnapshotMatches mod gid snapshot before) &&
              (← IO.FS.readFile mod.setupFile) == expectedSetup do
            error "Direct GID snapshot or setup changed during compilation; retry"
          createParentDirs mod.oleanFile
          createParentDirs mod.ileanFile
          createParentDirs mod.cFile
          IO.FS.rename (mod.filePath staged "olean") mod.oleanFile
          IO.FS.rename (mod.filePath staged "ilean") mod.ileanFile
          IO.FS.rename (mod.filePath staged "c") mod.cFile
          IO.FS.removeDirAll staged
          mod.clearOutputHashes
          IO.FS.writeFile receipt (← directOutputSeal mod trace.hash)
        catch e =>
          removeFileIfExists receipt
          mod.clearOutputArtifacts
          if ← staged.pathExists then IO.FS.removeDirAll staged
          if ← partialDir.pathExists then IO.FS.removeDirAll partialDir
          throw e
    unless (← directSnapshotMatches mod gid snapshot before) && !(← directEntry virtualFile) do
      removeFileIfExists receipt
      mod.clearOutputArtifacts
      error "Direct GID changed while accepting artifacts; retry"
    return ← directOutputs mod

@[«module_facet»] def directGidLeanArts : ModuleFacetDecl :=
  ⟨Module.facetKind ++ `leanArts, mkFacetJobConfig fun mod => do
    match ← gidRoute mod with
    | .direct => directArtifactsJob mod
    | .stock | .seed => Module.leanArtsFacetConfig.run mod⟩

/-- Read exactly one authority. Only the checked Stage1 bootstrap root
uses Stage0 source interchange; all other graph modules directly discover
stored header syntax and compile stored commands. -/
private def gidModuleInputJob (mod : Module) : FetchM (Job ModuleInput) := do
  let gid := mod.leanFile.addExtension "gid"
  match ← gidRoute mod with
  | .stock => return ← Module.inputFacetConfig.run mod
  | .direct => return ← directInputJob mod gid
  | .seed => pure ()
  let source := mod.filePath (mod.pkg.buildDir / "gid-source") "lean"
  let generated ← gidExport mod gid source
  generated.mapM (sync := true) fun path => do
    let contents ← IO.FS.readFile path
    -- Match Lake's regular input trace, so graph-only metadata edits need
    -- not re-elaborate the module when the actual source bytes agree.
    let trace := {caption := path.toString, mtime := ← getMTime path, hash := .ofText contents}
    setTrace trace
    let header ← Lean.parseImports' contents path.toString
    let imports ← header.imports.mapM fun imp => do
      return ⟨imp, (← findModule? imp.module)⟩
    return {path, header, imports, trace}

/-- Lake 4.34's registered module-input facet is the dependency-discovery
extension point. Unconverted modules use the stock implementation exactly. -/
@[«module_facet»] def gidModuleInput : ModuleFacetDecl :=
  ⟨Module.facetKind ++ `input, mkFacetJobConfig gidModuleInputJob (buildable := false)⟩

/-- Real source graph authoring through the native editor and compiler. -/
lean_exe lean_authoritative_check where
  root := `Spike.LeanAuthoritativeCheck
  supportInterpreter := true
/-- Negative tests for the typed offline CAM review boundary. -/
lean_exe review_check where
  root := `Spike.ReviewCheck

/-- Geometry of general path groups and indexed or tilted ball sweeps. -/
lean_exe toolpath_check where
  root := `Spike.ToolpathCheck

/-- Analytic samples and disconnected path invariants for the additive study. -/
lean_exe slicing_check where
  root := `Spike.SlicingCheck

/-- Evaluate the editable additive GID strategy through the real runtime. -/
lean_exe slicing_graph_check where
  root := `Spike.SlicingGraphCheck
  supportInterpreter := true

/-- Actual native graph input, ordered slice review and exact preview. -/
lean_exe slicing_editor_check where
  root := `Spike.SlicingEditorCheck
  supportInterpreter := true

/-- Evaluate the authored textured implicit model and its parameter edits. -/
lean_exe orb_check where
  root := `Spike.OrbCheck
  supportInterpreter := true

/-- Check the native raster effect and its pure fallback with injected bytes. -/
lean_exe raster_effect where
  root := `Spike.RasterEffect

/-- Compare list conversion with packed immutable raster equality. -/
lean_exe raster_bench where
  root := `Spike.RasterBench

/-- Verify the intentionally chosen dynamic notebook imports. -/
lean_exe runtime_imports_check where
  root := `Spike.RuntimeImportsCheck
  supportInterpreter := true

/-- Native runtime completeness and actual relocated worker self-spawn.
No SDL or renderer objects are linked into this headless regression. -/
lean_exe runtime_layout_check where
  root := `Spike.RuntimeLayoutCheck
  needs := #[sourceWorkspaceOleans]
  supportInterpreter := true

lean_exe source_library_probe where
  root := `Spike.SourceLibraryProbe
  supportInterpreter := true

lean_exe nat_append_ui_check where
  root := `Spike.NatAppendUICheck
  supportInterpreter := true

/-- Actual native trusted workspace and generic outline controls. -/
lean_exe native_source_workspace_check where
  root := `Spike.NativeSourceWorkspaceCheck
  supportInterpreter := true

/-- Actual native explicit authoritative check, dirty graph and diagnostics. -/
lean_exe native_check_ui_check where
  root := `Spike.NativeCheckUICheck
  supportInterpreter := true

/-- Actual source and generic nested-list addressed projection links. -/
lean_exe linked_text_check where
  root := `Spike.LinkedTextCheck
  supportInterpreter := true

/-- Renders actual native editor Scenes for visual regression at common viewport sizes. -/
lean_exe visual_design_probe where
  root := `Spike.VisualDesignProbe
  supportInterpreter := true

lean_exe ideal_timeline_core_check where
  root := `Spike.IdealTimelineCoreCheck
  supportInterpreter := true

lean_exe ideal_timeline_editor_check where
  root := `Spike.IdealTimelineEditorCheck
  supportInterpreter := true

/-- Native editor orbit, retained proxy and exact released-camera regression. -/
lean_exe orbit_interaction_check where
  root := `Spike.OrbitInteractionCheck
  supportInterpreter := true

/-- Edit the real sole-authority source through the headless native editor. -/
lean_exe repository_bootstrap_check where
  root := `Spike.RepositoryBootstrapCheck
  supportInterpreter := true

lean_exe repository_scrub_probe where
  root := `Spike.RepositoryScrubProbe

/-- Actual native linked editor palette and its screen background wire value. -/
lean_exe repository_colors_probe where
  root := `Spike.RepositoryColorsProbe

/-- Actual linked camera and pure path geometry consumers. -/
lean_exe repository_geometry_probe where
  root := `Spike.RepositoryGeometryProbe

/-- Exact source-compiler sharing and storage verification. Native only. -/
lean_exe compiler_store_check where
  root := `Spike.CompilerStoreCheck
  supportInterpreter := true

/-- Verified optional canonical-position transport; native acceptance. -/
lean_exe compact_positions_check where
  root := `Spike.CompactPositionsCheck
  supportInterpreter := true

lean_exe stock_angular_study where
  root := `Spike.StockAngularStudy
  supportInterpreter := true

lean_exe ideal_angular_study where
  root := `Spike.IdealAngularStudy
  supportInterpreter := true

lean_exe stock_orbit_editor_check where
  root := `Spike.StockOrbitEditorCheck
  supportInterpreter := true

lean_exe ideal_locality_check where
  root := `Spike.IdealLocalityCheck
  supportInterpreter := true

/-- Exact pinned Lean number lexer oracle and bounded syntax validation. -/
lean_exe lean_numeric_check where
  root := `Spike.LeanNumericCheck
  supportInterpreter := true

target wakeLatencyHost.o pkg : System.FilePath := do
  let src ← inputTextFile (pkg.dir / "native" / "wake_latency_host.c")
  buildO (pkg.buildDir / "native" / "wake_latency_host.o") src
    #["-I", (← getLeanIncludeDir).toString] #["-fPIC", "-O2", "-pthread"] "cc"

lean_exe native_wake_latency_check where
  root := `Spike.NativeWakeLatencyCheck
  supportInterpreter := true
  moreLinkObjs := #[wakeLatencyHost.o]

lean_exe native_saved_open_check where
  root := `Spike.NativeSavedOpenCheck
  supportInterpreter := true

lean_exe native_layout_prepare_check where
  root := `Spike.NativeLayoutPrepareCheck
  supportInterpreter := true

/-- Independent sampled geometric raster level/reference and actual authored
top-setup graph composition verification. -/
lean_exe raster_review_check where
  root := `Spike.RasterReviewCheck
  supportInterpreter := true

lean_exe grouped_cam_kernel_check where
  root := `Spike.GroupedCamKernelCheck

/-- Independent material witness oracle and authored graph/native replay. -/
lean_exe material_review_check where
  root := `Spike.MaterialReviewCheck

lean_exe material_review_graph_check where
  root := `Spike.MaterialReviewGraphCheck
  supportInterpreter := true

lean_exe material_review_editor_check where
  root := `Spike.MaterialReviewEditorCheck
  supportInterpreter := true
