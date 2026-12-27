import Progred.ColumnBatch
import Lean.Data.Json
import Std.Sync.Mutex

/-! Browser-only generated F64 sampled column transport, separate from
analytic RGBA, ideal sweeps and all native/checked review export paths. -/
namespace Progred.BrowserColumns
open Lean

structure Ticket where
  session : Nat
  generation : Nat
  serial : Nat
  deriving BEq, DecidableEq

structure Pending where
  ticket : Ticket
  payload : ColumnBatch.Request
  sent : Bool := false
  copied : Bool := false
  reply : Option (Except String ByteArray) := none

/-- Raw CI only: retain one immutable accepted batch to verify actual
decoded ray/plan bits. Production configure(1) does not retain this. -/
structure Audit where
  ticket : Ticket
  request : ColumnBatch.Request
  brackets : ByteArray

structure State where
  enabled : Bool := false
  auditEnabled : Bool := false
  lastAudit : Option Audit := none
  session : Nat := 0
  serial : Nat := 0
  pending : Option Pending := none
  requested : Nat := 0
  accepted : Nat := 0
  failed : Nat := 0
  stale : Nat := 0
  deriving Inhabited

initialize mailbox : Std.Mutex State ← Std.Mutex.new {}

@[export progred_columns_configure]
def configure (selection : UInt32) : IO Unit := mailbox.atomically do
  let s ← get
  set ({enabled := selection == 1 || selection == 2, auditEnabled := selection == 2, session := s.session+1} : State)

def enabled : IO Bool := mailbox.atomically do
  return (← get).enabled

-- No extern/export: only the separate raw CI oracle reads this snapshot.
def audit : IO (Option Audit) := mailbox.atomically do
  return (← get).lastAudit

private def valid (q : ColumnBatch.Request) : Bool :=
  let extent := Float.ofBits q.extentBits
  !q.graph.isEmpty && decide (q.graph.utf8ByteSize ≤ 65536) &&
    decide (q.face ≤ 5 ∧ (q.steps = 24 ∨ q.steps = 96) ∧ 0 < q.count ∧ q.count ≤ 161*161) &&
    q.origins.size == q.count*24 && CAD.finite extent && decide (0 < extent ∧ extent ≤ 1000000)

private def remove (t : Ticket) : IO Unit := mailbox.atomically do
  let s ← get
  if s.pending.any (fun q => q.ticket == t) then set {s with pending := none}

def render (generation : Nat) (current : IO Bool) (payload : ColumnBatch.Request) : IO ByteArray := do
  if !(← current) || !valid payload then
    throw (IO.userError "Cancelled or unsupported column batch request")
  let ticket ← mailbox.atomically do
    let s ← get
    if !s.enabled || s.pending.isSome then return none
    let t : Ticket := ⟨s.session,generation,s.serial+1⟩
    let q : Pending := {ticket := t,payload}
    set {s with serial := t.serial,pending := some q,requested := s.requested+1}
    return some t
  let some t := ticket | throw (IO.userError "Column browser backend unavailable or busy")
  let deadline := (← IO.monoMsNow)+15000
  try
    while (← IO.monoMsNow) < deadline do
      if !(← current) then throw (IO.userError "Superseded column batch request")
      let answer ← mailbox.atomically do
        let s ← get
        match s.pending with
        | some q =>
          if q.ticket == t then return q.reply
          else return some (.error "Obsolete column batch ticket")
        | none => return some (.error "column batch request withdrawn")
      if let some a := answer then
        match a with
        | .ok bytes =>
          if ← current then return bytes
          else throw (IO.userError "Superseded column batch reply")
        | .error e => throw (IO.userError e)
      IO.sleep 2
    throw (IO.userError "column batch worker timed out")
  finally
    remove t

private def ticketJson (t : Ticket) : List (String × Json) :=
  [("session",toJson (toString t.session)),("generation",toJson (toString t.generation)),
   ("serial",toJson (toString t.serial))]

private def bits (x : UInt64) : String := toString x.toNat

private def requestJson (q : Pending) : Json :=
  let p := q.payload
  Json.mkObj (ticketJson q.ticket ++ [
    ("kind",toJson "columns-f64-v1"),("policy",toJson "CAD.traceChecked-v1"),("graph",toJson p.graph),
    ("extentBits",toJson (bits p.extentBits)),("face",toJson p.face),("steps",toJson p.steps),
    ("count",toJson p.count),("byteCount",toJson p.origins.size)])

def take (generation : Nat) : IO Json := do
  let (s,q) ← mailbox.atomically do
    let s ← get
    if let some q := s.pending then
      if q.ticket.generation != generation then
        let next := {s with pending := none, stale := s.stale+1}
        set next
        return (next,none)
      else if !q.sent && q.reply.isNone then
        let next := {s with pending := some {q with sent := true}}
        set next
        return (next,some q)
    return (s,none)
  return Json.mkObj [("enabled",toJson s.enabled),("session",toJson (toString s.session)),
    ("generation",toJson (toString generation)),("requested",toJson s.requested),
    ("accepted",toJson s.accepted),("failed",toJson s.failed),("stale",toJson s.stale),
    ("request",match q with | some p => requestJson p | none => .null)]

private def strAt (j : Json) (name : String) : Option String :=
  ((j.getObjVal? name).bind Json.getStr?).toOption
private def natAt (j : Json) (name : String) : Option Nat :=
  ((j.getObjVal? name).bind Json.getNat?).toOption
private def boolAt (j : Json) (name : String) : Option Bool :=
  ((j.getObjVal? name).bind Json.getBool?).toOption
private def matchesTicket (j : Json) (t : Ticket) : Bool :=
  strAt j "session" == some (toString t.session) &&
  strAt j "generation" == some (toString t.generation) &&
  strAt j "serial" == some (toString t.serial)

-- Private host copy only: the returned ByteArray is the exact stored
-- immutable payload, not a second serialized representation.
@[export progred_columns_take_origins]
def takeOrigins (metadata : String) : IO ByteArray := do
  if metadata.utf8ByteSize > 512 then throw (IO.userError "Oversized column batch ticket")
  let .ok j := Json.parse metadata | throw (IO.userError "Bad column batch ticket")
  let data ← mailbox.atomically do
    let s ← get
    let some q := s.pending | return none
    if !matchesTicket j q.ticket || !q.sent || q.copied || q.reply.isSome then return none
    set {s with pending := some {q with copied := true}}
    return some q.payload.origins
  let some bytes := data | throw (IO.userError "Obsolete or already copied column batch ticket")
  return bytes

private def exactKey (j : Json) (p : ColumnBatch.Request) : Bool :=
  strAt j "kind" == some "columns-f64-v1" && strAt j "policy" == some "CAD.traceChecked-v1" &&
    strAt j "graph" == some p.graph && strAt j "extentBits" == some (bits p.extentBits) &&
    natAt j "face" == some p.face && natAt j "steps" == some p.steps &&
    natAt j "count" == some p.count && natAt j "byteCount" == some p.origins.size

@[export progred_columns_accept]
def accept (metadata : String) (originEcho brackets : ByteArray) : IO Unit := do
  if metadata.utf8ByteSize > 1100000 || originEcho.size > 622104 || brackets.size > 622104 then return
  let .ok j := Json.parse metadata | return
  let ok := boolAt j "ok" == some true
  let error := (strAt j "error").getD "Column browser worker failed"
  mailbox.atomically do
    let s ← get
    let some q := s.pending | return
    if !matchesTicket j q.ticket || !q.sent || q.reply.isSome then
      set {s with stale := s.stale+1}
      return
    let n := q.payload.count*24
    let answer : Except String ByteArray :=
      if !exactKey j q.payload then .error "Column batch semantic key mismatch"
      else if !ok then .error error
      else if !q.copied || originEcho.size != n || brackets.size != n ||
          originEcho.data != q.payload.origins.data then .error "Column batch exact origin echo/length mismatch"
      else .ok brackets
    let good := match answer with | .ok _ => true | .error _ => false
    set {s with pending := some {q with reply := some answer}, accepted := s.accepted+(if good then 1 else 0), failed := s.failed+(if good then 0 else 1), lastAudit := if good && s.auditEnabled then some ⟨q.ticket,q.payload,brackets⟩ else s.lastAudit}

end Progred.BrowserColumns
