import Progred.Colors
import Deui.WebWire

/-! Native linked palette probe. The compiler imports the actual editor
palette module; the scene packet uses the same paper argument as the
editor's actual headless visual capture and preview boundary. -/
open Progred Deui

def main (args : List String) : IO Unit := do
  let expected : UInt32 ← match args with
    | ["original"] => pure 0xFCFBF8
    | ["edited"] => pure 0x00A0B0
    | _ => throw (IO.userError "Expected original or edited")
  unless Editor.paper == expected && Editor.color .ink == 0x252F2C do
    throw (IO.userError s!"Linked editor palette does not match: {Editor.paper}")
  IO.println (WebWire.resetPacket (.group ⟨0,0⟩ []) Editor.paper).compress
