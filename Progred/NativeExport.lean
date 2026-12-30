import Progred.Outside
import Progred.LeanAuthoritative
import Progred.StaticLibrary
import Progred.PortableLibrary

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
  | m, .leanSource =>
    if m.sourceOnly then pure (.error "Portable source drafts are not Lean modules") else leanPayload m
  | m, .staticLibrary cell =>
    if m.sourceOnly then pure (.error "Portable source drafts cannot be exported as static libraries")
    else pure (StaticLibrary.exportPayload m cell)
  | m, .portableLibrary cell =>
    if m.nativeLibraries && m.nativeExport && (m.doc.definition? cell).isSome then
      pure (PortableLibrary.exportPayload m.doc m.library cell)
    else pure (.error "Portable export requires a writable local definition in the native editor")

end Progred.NativeExport
