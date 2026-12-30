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

/-- One selected declaration, one exact editor document revision and one
fresh native checker request. Never a persisted proof or graph property. -/
structure ProofRequest where
  owner : CellId
  revision : Nat
  nonce : CellId
  deriving DecidableEq, Inhabited

/-- The actual list of goals at one instant in Lean's tactic execution.
The count remains truthful even when formatted output is bounded. -/
structure GoalState where
  total : Nat
  goals : List String
  truncated : Bool := false
  deriving DecidableEq, Inhabited

structure TacticState where
  anchor : CellId
  range : CheckRange
  spelling : String
  before : GoalState
  after : GoalState
  truncated : Bool := false
  contextName : Option String := none
  deriving DecidableEq, Inhabited

/-- Bounded inspection of real compiler TacticInfo in the requested
declaration; all data is view-only for the immutable checked snapshot. -/
structure ProofInspection where
  request : ProofRequest
  tactics : List TacticState
  omitted : Nat := 0
  problem : Option String := none
  deriving DecidableEq, Inhabited

/-- A checked scalar source occurrence, not a text-match or generated term. -/
structure TermRequest where
  owner : CellId
  anchor : CellId
  revision : Nat
  nonce : CellId
  deriving DecidableEq, Inhabited

structure TermState where
  spelling : String
  type : String
  expected : Option String := none
  binder : Bool := false
  locals : List String := []
  localCount : Nat := 0
  truncated : Bool := false
  deriving DecidableEq, Inhabited

/-- Where Lean resolved a selected use, if a unique original binder or
same-module declaration identifier has a real active source anchor. The
compiler's transient FVarId/reference identity never leaves its process. -/
structure TermDefinition where
  owner : CellId
  anchor : CellId
  localBinder : Bool
  deriving DecidableEq, Inhabited

structure TermInspection where
  request : TermRequest
  state : Option TermState := none
  problem : Option String := none
  definition : Option TermDefinition := none
  deriving DecidableEq, Inhabited

structure CheckReport where
  checked : Bool
  moduleName : Option String := none
  errors : Nat := 0
  warnings : Nat := 0
  information : Nat := 0
  diagnostics : List CheckDiagnostic := []
  truncated : Bool := false
  proof : Option ProofInspection := none
  term : Option TermInspection := none
  deriving DecidableEq, Inhabited

namespace CheckReport

def maxDiagnostics : Nat := 128
def maxText : Nat := 4096
def maxTactics : Nat := 24
def maxGoals : Nat := 4
def maxGoalText : Nat := 2048
def maxTacticText : Nat := 512
def maxLocals : Nat := 12
def maxTermText : Nat := 2048

/-- A rejected request without a reliable source occurrence. -/
def rejected (message : String) (moduleName : Option String := none) : CheckReport :=
  let short := (message.take maxText).toString
  { checked := false, moduleName, errors := 1,
    diagnostics := [{ severity := .error, message := short, truncated := short != message }],
    truncated := short != message }

end CheckReport
end Progred
