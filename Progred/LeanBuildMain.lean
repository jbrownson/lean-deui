import Progred.LeanAuthoritative

/-! The small bootstrap executable used only by Lake's GID source facet.
Decode the same compiler graph as the native editor. Do not run a Lean
module's commands merely to produce the exact build interchange source. -/

open Progred Progred.LeanSyntax Progred.LeanCompile Progred.LeanAuthoritative

def main (args : List String) : IO UInt32 := do
  let [input, output, expectedModule] := args
    | throw (IO.userError "Expected INPUT.lean.gid OUTPUT.lean MODULE")
  unless input.endsWith ".lean.gid" && output.endsWith ".lean" do
    throw (IO.userError "Build export requires INPUT.lean.gid OUTPUT.lean")
  if ← ((System.FilePath.mk input).withExtension "").pathExists then
    throw (IO.userError "Ambiguous authoritative module: both .lean and .lean.gid")
  if ← (System.FilePath.mk output).pathExists then
    throw (IO.userError "Output already exists")
  let doc ← loadGid input
  unless LeanData.isAuthoritative doc do
    throw (IO.userError "Repository build requires a supported compiler-authoritative graph")
  let m ← getOK (decodeEditor doc)
  check (m.moduleName.toString == expectedModule) "Compiler GID logical module does not match Lake target"
  validateNumericTokens m
  IO.FS.writeBinFile output m.decoded.source.toUTF8
  return 0
