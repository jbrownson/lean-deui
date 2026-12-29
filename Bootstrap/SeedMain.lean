import Progred.LeanAuthoritative

/-! A deliberately restricted trusted stage-0 export wrapper for the one
actual GID-authoritative exporter-root module. It uses the previously
approved textual validator closure, not a weaker source-only reader.
This is an independent build-tool seed, not the source of LeanBuildMain.
It is never used to open user documents or compile arbitrary graph code. -/

open Lean Progred Progred.LeanSyntax Progred.LeanCompile Progred.LeanAuthoritative

namespace Bootstrap.SeedMain

/-- The current Stage1 root imports only the approved textual validator.
Reject a new import edge before stock header discovery can recursively try
to build the very downstream direct compiler this root must authorize. -/
private def checkStage1Header (m : DecodedModule) (allowFixtureImports : Bool := false) : IO Unit := do
  check (m.header.isOfKind ``Parser.Module.header) "Malformed Stage1 header"
  let header : Elab.HeaderSyntax := ⟨m.header⟩
  check (!header.isModule && header.imports.all (fun i =>
    let n := i.module.toString
    i.module == `Progred.LeanAuthoritative || i.module == `Init ||
      (allowFixtureImports && ["Init", "Lean", "Std"].any (fun rootName => n == rootName || n.startsWith (rootName ++ ".")))))
    "Stage1 root imports outside the approved textual validator closure"

/-- Shared validation path is available to negative controls. It emits no
source if identity, sealed compiler Syntax or contextual number checks fail. -/
def validatedSource (input output expectedModule : String) : IO Unit := do
  unless input.endsWith ".lean.gid" && output.endsWith ".lean" do
    throw (IO.userError "Seed requires INPUT.lean.gid OUTPUT.lean")
  if ← ((System.FilePath.mk input).withExtension "").pathExists then
    throw (IO.userError "Competing .lean and .lean.gid seed input")
  if ← (System.FilePath.mk output).pathExists then
    throw (IO.userError "Seed output already exists")
  let doc ← loadGid input
  check (LeanData.isAuthoritative doc) "Unsupported seed compiler graph"
  let m ← getOK (decodeEditor doc)
  check (m.moduleName.toString == expectedModule) "Wrong logical seed module"
  if expectedModule == "Progred.LeanBuildMain" then checkStage1Header m
  validateNumericTokens m
  IO.FS.writeBinFile output m.decoded.source.toUTF8

/-- Independent actual stored-Syntax elaboration, using the same pinned
Lean compiler and already-built approved textual dependencies. This is
a trusted repository build check, never arbitrary document Open.
Run before the newly built Stage1 executable is allowed to execute. -/
unsafe def checkStage1Root (input : String) : IO Unit := do
  unless input.endsWith ".lean.gid" do throw (IO.userError "Expected Stage1 compiler GID")
  if ← ((System.FilePath.mk input).withExtension "").pathExists then
    throw (IO.userError "Competing .lean and .lean.gid Stage1 input")
  let beside := (← IO.appPath).parent.bind (·.parent) |>.map (· / "lib" / "lean")
  initSearchPath (← findSysroot) beside.toList
  let doc ← loadGid input
  check (LeanData.isAuthoritative doc) "Unsupported Stage1 compiler graph"
  let m ← getOK (decodeEditor doc)
  check (m.moduleName == `Progred.LeanBuildMain) "Direct seed validation restricted to Stage1 root"
  checkStage1Header m true
  let compiled ← compileDecoded m
  requireNoErrors compiled.messages "Stage1 stored Syntax did not elaborate"
  IO.println s!"Stage0 direct-checked actual Stage1 root: {m.commands.size} commands; token, AST and kernel elaboration validated; no source reparse."

end Bootstrap.SeedMain

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | ["--check-stage1-root",input] =>
    Bootstrap.SeedMain.checkStage1Root input
    return 0
  | [input,output,expected] =>
    unless expected == "Progred.LeanBuildMain" do
      throw (IO.userError "Stage0 is restricted to the actual exporter root")
    Bootstrap.SeedMain.validatedSource input output expected
    return 0
  | _ => throw (IO.userError "Seed expects INPUT.lean.gid OUTPUT.lean MODULE or --check-stage1-root GID")
