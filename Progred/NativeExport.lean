import Progred.Outside
import Progred.LeanAuthoritative
import Progred.StaticLibrary

/-! Native ordinary Lean source export. Same direct graph decoder and
pinned numeral lexical extent validator as the command-line exporter.
This is not trusted elaboration or a source parser. Save stays GID. -/
namespace Progred.NativeExport

open Progred Progred.LeanSyntax Progred.LeanCompile Progred.LeanAuthoritative

def leanPayload (m : Model) : IO (Except String String) := do
  unless m.nativeExport && LeanData.isAuthoritative m.doc do
    return .error "Export Lean Source requires a compiler-authoritative GID"
  try
    let decoded ← getOK (decodeEditor m.doc)
    validateNumericTokens decoded
    return .ok decoded.decoded.source
  catch e => return .error (toString e)

def payload : Outside.ExportPayload
  | m, .leanSource => leanPayload m
  | m, .staticLibrary cell => pure (StaticLibrary.exportPayload m cell)

end Progred.NativeExport
