import Progred.IdealField
import Lean.Data.Json
import Std.Sync.Mutex

/-! Browser-only mailbox for the distinct SWEEP1 ideal preview. No native
renderer, sampled stock, analytic FIELD1 consumer or export uses this state. -/
namespace Progred.IdealBrowser
open Lean

structure Ticket where
  session : Nat
  generation : Nat
  serial : Nat
  deriving BEq, DecidableEq

structure Pending where
  ticket : Ticket
  payload : IdealField.Payload
  sent : Bool := false
  copied : Bool := false
  reply : Option (Except String ByteArray) := none

structure State where
  enabled : Bool := false
  session : Nat := 0
  serial : Nat := 0
  pending : Option Pending := none
  requested : Nat := 0
  accepted : Nat := 0
  failed : Nat := 0
  stale : Nat := 0
  deriving Inhabited

initialize mailbox : Std.Mutex State ← Std.Mutex.new {}

@[export progred_ideal_configure]
def configure (selection : UInt32) : IO Unit := mailbox.atomically do
  let s ← get
  set ({enabled := selection == 1, session := s.session+1} : State)

def enabled : IO Bool := mailbox.atomically do
  return (← get).enabled

private def valid (q : IdealField.Payload) : Bool :=
  let n := q.rowCounts.foldl (·+·) 0
  let size := Float.ofBits q.sizeBits
  let radius := Float.ofBits q.radiusBits
  q.version == "SWEEP1" && !q.graph.isEmpty &&
    decide (q.graph.utf8ByteSize ≤ 65536 ∧ q.material.utf8ByteSize ≤ 1024) &&
    decide (1 ≤ q.resolution ∧ q.resolution ≤ 160 ∧ q.rowCounts.size ≤ 4096 ∧ n ≤ 100000) &&
    q.sweeps.size == n*56 && q.colorBits.size == 3 && CAD.finite size && CAD.finite radius &&
    decide (0 < size ∧ size ≤ 250000 ∧ 0 < radius ∧ radius ≤ 1000000) &&
    q.colorBits.all (fun b => let x := Float.ofBits b; CAD.finite x && decide (0 ≤ x ∧ x ≤ 1))

private def remove (t : Ticket) : IO Unit := mailbox.atomically do
  let s ← get
  if s.pending.any (fun q => q.ticket == t) then set {s with pending := none}

def render (generation : Nat) (current : IO Bool) (payload : IdealField.Payload) : IO ByteArray := do
  if !(← current) || !valid payload then
    throw (IO.userError "Cancelled or unsupported SWEEP1 request")
  let ticket ← mailbox.atomically do
    let s ← get
    if !s.enabled || s.pending.isSome then return none
    let t : Ticket := ⟨s.session,generation,s.serial+1⟩
    let q : Pending := {ticket := t,payload}
    set {s with serial := t.serial,pending := some q,requested := s.requested+1}
    return some t
  let some t := ticket | throw (IO.userError "Ideal browser backend unavailable or busy")
  let deadline := (← IO.monoMsNow)+15000
  try
    while (← IO.monoMsNow) < deadline do
      if !(← current) then throw (IO.userError "Superseded SWEEP1 request")
      let answer ← mailbox.atomically do
        let s ← get
        match s.pending with
        | some q =>
          if q.ticket == t then return q.reply
          else return some (.error "Obsolete SWEEP1 ticket")
        | none => return some (.error "SWEEP1 request withdrawn")
      if let some a := answer then
        match a with
        | .ok bytes =>
          if ← current then return bytes
          else throw (IO.userError "Superseded SWEEP1 reply")
        | .error e => throw (IO.userError e)
      IO.sleep 2
    throw (IO.userError "SWEEP1 worker timed out")
  finally
    remove t

private def ticketJson (t : Ticket) : List (String × Json) :=
  [("session",toJson (toString t.session)),("generation",toJson (toString t.generation)),
   ("serial",toJson (toString t.serial))]

private def bits (x : UInt64) : String := toString x.toNat

private def requestJson (q : Pending) : Json :=
  let p := q.payload
  Json.mkObj (ticketJson q.ticket ++ [
    ("kind",toJson "ideal-sweep-f64-v1"),("version",toJson p.version),("graph",toJson p.graph),
    ("sizeBits",toJson (bits p.sizeBits)),("radiusBits",toJson (bits p.radiusBits)),
    ("material",toJson p.material),("resolution",toJson p.resolution),
    ("colorBits",toJson (p.colorBits.map bits)),("rowCounts",toJson p.rowCounts),
    ("byteCount",toJson p.sweeps.size)])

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
private def stringsAt (j : Json) (name : String) : Option (Array String) := do
  let a ← ((j.getObjVal? name).bind Json.getArr?).toOption
  a.mapM (fun v => v.getStr?.toOption)
private def natsAt (j : Json) (name : String) : Option (Array Nat) := do
  let a ← ((j.getObjVal? name).bind Json.getArr?).toOption
  a.mapM (fun v => v.getNat?.toOption)

private def matchesTicket (j : Json) (t : Ticket) : Bool :=
  strAt j "session" == some (toString t.session) &&
  strAt j "generation" == some (toString t.generation) &&
  strAt j "serial" == some (toString t.serial)

-- Private host copy only: the returned ByteArray is the exact stored
-- immutable payload, not a second serialized representation.
@[export progred_ideal_take_payload]
def takePayload (metadata : String) : IO ByteArray := do
  if metadata.utf8ByteSize > 512 then throw (IO.userError "Oversized SWEEP1 ticket")
  let .ok j := Json.parse metadata | throw (IO.userError "Bad SWEEP1 ticket")
  let data ← mailbox.atomically do
    let s ← get
    let some q := s.pending | return none
    if !matchesTicket j q.ticket || !q.sent || q.copied || q.reply.isSome then return none
    set {s with pending := some {q with copied := true}}
    return some q.payload.sweeps
  let some bytes := data | throw (IO.userError "Obsolete or already copied SWEEP1 ticket")
  return bytes

private def exactKey (j : Json) (p : IdealField.Payload) : Bool :=
  strAt j "kind" == some "ideal-sweep-f64-v1" && strAt j "version" == some p.version &&
    strAt j "graph" == some p.graph && strAt j "sizeBits" == some (bits p.sizeBits) &&
    strAt j "radiusBits" == some (bits p.radiusBits) && strAt j "material" == some p.material &&
    natAt j "resolution" == some p.resolution && stringsAt j "colorBits" == some (p.colorBits.map bits) &&
    natsAt j "rowCounts" == some p.rowCounts && natAt j "byteCount" == some p.sweeps.size

@[export progred_ideal_accept]
def accept (metadata : String) (rgba : ByteArray) : IO Unit := do
  if metadata.utf8ByteSize > 1100000 || rgba.size > 102400 then return
  let .ok j := Json.parse metadata | return
  let ok := boolAt j "ok" == some true
  let error := (strAt j "error").getD "Ideal browser worker failed"
  mailbox.atomically do
    let s ← get
    let some q := s.pending | return
    if !matchesTicket j q.ticket || !q.sent || q.reply.isSome then
      set {s with stale := s.stale+1}
      return
    let n := q.payload.resolution
    let answer : Except String ByteArray :=
      if !exactKey j q.payload then .error "SWEEP1 semantic key mismatch"
      else if !ok then .error error
      else if !q.copied || rgba.size != n*n*4 then .error "SWEEP1 binary copy/length mismatch"
      else .ok rgba
    let good := match answer with | .ok _ => true | .error _ => false
    set {s with pending := some {q with reply := some answer}, accepted := s.accepted+(if good then 1 else 0), failed := s.failed+(if good then 0 else 1)}

-- Use exactly the existing native ideal fallback on request/host failure.
-- The browser worker receives only a deferred ideal request, never an export.
def fulfillProgressive (r : Prelude.IdealSweepRequest) (p : NativeField.Progress) :
    IO (Option (List Graphic)) := do
  if !(← p.isCurrent) then return none
  if !(← enabled) then return ← IdealField.fulfillProgressive r p
  match IdealField.prepare r with
  | .error e =>
    if ← p.isCurrent then return some (IdealField.invalid e) else return none
  | .ok rows =>
    try
      let bytes ← render p.generation p.isCurrent (IdealField.payload r rows)
      let some image := Prelude.compactRaster 0 0 360 360 r.resolution r.resolution bytes
        | throw (IO.userError "Invalid SWEEP1 browser image")
      if ← p.isCurrent then
        return some [image,.label (8*16) (345*16) "Ideal sweep · exact F64 worker" 12 0xd4e6f0]
      else return none
    catch e =>
      if !(← p.isCurrent) then return none
      IO.eprintln s!"Ideal SWEEP1 browser preview: {e}; exact Lean fallback"
      let ans ← IdealField.fulfillProgressive r p
      return ans.map (fun gs => gs ++ [.label (8*16) (345*16) "Ideal sweep · exact Lean fallback" 12 0xd4e6f0])

end Progred.IdealBrowser
