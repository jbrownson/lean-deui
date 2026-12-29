import Progred.LeanAuthoritative
import Lean.Elab.Frontend
import Lean.Compiler.LCNF.EmitC
import Lean.Linter.PersistentLintLog

/-! Isolated native artifact pilot for the already graph-authoritative
Colors module. This is not the native editor's Open action, and it does
not replace Lake's stock compilation facet yet. -/
open Lean Progred Progred.LeanSyntax Progred.LeanCompile Progred.LeanAuthoritative

namespace Bootstrap.DirectCompile

private def colors (input : System.FilePath) : IO DecodedModule := do
  check (input.toString.endsWith ".lean.gid") "Expected a compiler GID"
  check (!(← (input.withExtension "").pathExists)) "Competing textual source authority"
  let doc ← loadGid input
  check (LeanData.isAuthoritative doc) "Unsupported compiler graph"
  let m ← getOK (decodeEditor doc)
  check (m.moduleName == `Progred.Colors) "Direct artifact pilot restricted to Progred.Colors"
  validateNumericTokens m
  return m

private def emitHeader (input : System.FilePath) : IO Unit := do
  let m ← colors input
  check (m.header.isOfKind ``Parser.Module.header) "Malformed stored header"
  let header : Elab.HeaderSyntax := ⟨m.header⟩
  IO.println (toJson header.toModuleHeader).compress

private unsafe def emitArtifacts (input setupPath : System.FilePath)
    (virtualFile : String) (out : System.FilePath) : IO Unit := do
  check (!(← out.pathExists)) "Output already exists; use a fresh build directory"
  let staged := out.addExtension "partial"
  check (!(← staged.pathExists)) "Partial output already exists"
  let graphBytes ← IO.FS.readBinFile input
  let setupBytes ← IO.FS.readBinFile setupPath
  let m ← colors input
  let setup ← ModuleSetup.load setupPath
  check (setup.name == m.moduleName) "Lake setup has wrong module"
  initSearchPath (← findSysroot)
  let compiled ← compileBuildDecoded m {setup, virtualFile}
  requireNoErrors compiled.messages "Stored Syntax did not elaborate"
  for msg in compiled.messages.toList do
    let description ← msg.toString
    check ((description.splitOn "declaration uses 'sorry'").length == 1)
      "Direct build must not emit a sorry"
    if msg.severity == .warning then IO.eprintln description
  check (!Compiler.compiler.postponeCompile.get compiled.finalOptions)
    "Postponed native code generation not supported by this pilot"
  let fileMap := (Parser.mkInputContext m.decoded.source virtualFile).fileMap
  let header : Elab.HeaderSyntax := ⟨m.header⟩
  -- Same persistent lint information, module serializer and reference format
  -- as Lean.Elab.runFrontend, with synchronous command elaboration.
  let env ← Linter.recordLints fileMap compiled.env compiled.commandLints
  let refs := Server.findModuleRefs fileMap compiled.trees (localVars := false)
  let (moduleRefs,decls) ← refs.toLspModuleRefs
  let ilean : Server.Ilean := {
    module := m.moduleName
    directImports := Server.collectImports header
    references := moduleRefs
    decls := decls
  }
  -- C emission is exactly the pinned Lean shell's compiler backend.
  let c ← Compiler.LCNF.emitC m.moduleName
    |>.toIO' {fileName := virtualFile, fileMap := default} {env := compiled.env}
  -- No outputs were written before elaboration and code generation succeeded.
  IO.FS.createDir staged
  try
    IO.FS.createDir (staged / "Progred")
    Lean.writeModule env (staged / "Progred" / "Colors.olean")
    IO.FS.writeFile (staged / "Progred" / "Colors.ilean") (Json.compress (toJson ilean))
    IO.FS.writeBinFile (staged / "Colors.c") c.toUTF8
    check ((← IO.FS.readBinFile input) == graphBytes) "Graph changed during compilation"
    check ((← IO.FS.readBinFile setupPath) == setupBytes) "Lake setup changed during compilation"
    check (!(← (input.withExtension "").pathExists)) "Text authority appeared during compilation"
    check (!(← out.pathExists)) "Output appeared during compilation"
    IO.FS.rename staged out
  catch e =>
    IO.FS.removeDirAll staged
    throw e
  IO.println s!"Direct Colors compiler emitted olean, ilean and C from {m.commands.size} stored commands"

end Bootstrap.DirectCompile

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | ["--header",input] => Bootstrap.DirectCompile.emitHeader input; return 0
  | ["--compile",input,setup,virtualFile,out] =>
    Bootstrap.DirectCompile.emitArtifacts input setup virtualFile out
    return 0
  | _ => throw (IO.userError "Direct pilot: --header GID | --compile GID SETUP VIRTUAL_SOURCE_NAME FRESH_OUT")
