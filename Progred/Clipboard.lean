import Progred.Outside
import Deui.Screen

namespace Progred
open Deui

private def gidMime := "application/x-progred-gid"
private def literalMime := "application/x-progred-utf8"

private def reportClipboard (error : IO.Error) : IO Unit := do
  let message := s!"Clipboard operation failed. {error}"
  IO.eprintln message
  discard <| Screen.ask "Progred" message "OK" "Close"

def systemClipboard : Outside.Clipboard where
  set clip := do
    try
      match clip with
      | .gid text => Screen.clipboardOffer gidMime text
      | .plain text =>
        if text.contains '\x00' then Screen.clipboardOffer literalMime text
        else Screen.clipboardSet text
      return true
    catch e =>
      reportClipboard e
      return false
  get := do
    try
      for (mime, make) in [(gidMime, Clip.gid), (literalMime, Clip.plain)] do
        if let some bytes ← Screen.clipboardData mime then
          let some text := String.fromUTF8? bytes | throw (IO.userError "Invalid clipboard encoding")
          return make text
      return .plain (← Screen.clipboardGet)
    catch e =>
      reportClipboard e
      return .plain ""

end Progred
