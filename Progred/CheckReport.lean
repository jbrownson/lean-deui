import Progred.Gid

/-! Transient, compiler-free diagnostic data for the native editor.
No location is inferred from formatted message text, and this is not
persistent document state or an edit. -/
namespace Progred

inductive CheckSeverity where
  | information | warning | error
  deriving DecidableEq, Inhabited

structure CheckPosition where
  line : Nat
  column : Nat
  deriving DecidableEq, Inhabited

structure CheckRange where
  file : String
  start : CheckPosition
  end_ : Option CheckPosition := none
  deriving DecidableEq, Inhabited

structure CheckDiagnostic where
  severity : CheckSeverity
  message : String
  range : Option CheckRange := none
  anchor : Option CellId := none
  command : Option CellId := none
  truncated : Bool := false
  deriving DecidableEq, Inhabited

structure CheckReport where
  checked : Bool
  moduleName : Option String := none
  errors : Nat := 0
  warnings : Nat := 0
  information : Nat := 0
  diagnostics : List CheckDiagnostic := []
  truncated : Bool := false
  deriving DecidableEq, Inhabited

namespace CheckReport

def maxDiagnostics : Nat := 128
def maxText : Nat := 4096

/-- A rejected request without a reliable source occurrence. -/
def rejected (message : String) (moduleName : Option String := none) : CheckReport :=
  let short := (message.take maxText).toString
  { checked := false, moduleName, errors := 1,
    diagnostics := [{ severity := .error, message := short, truncated := short != message }],
    truncated := short != message }

end CheckReport
end Progred
