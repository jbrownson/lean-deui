import Progred.Prelude
import Lean.Data.Json
import Std.Sync.Mutex

namespace Progred.BrowserField
open Lean

structure Ticket where
  session : Nat
  generation : Nat
  serial : Nat
  deriving BEq, DecidableEq

structure Pending where
  ticket : Ticket
  graph : String
  backend : String
  requestedResolution : UInt32
  sizeBits : UInt64
  material : String
  resolution : UInt32
  scaleBits : UInt64
  rgb : UInt32
  sent : Bool := false
  reply : Option (Except String ByteArray) := none

structure State where
  enabled : Bool := false
  backend : String := "lean"
  session : Nat := 0
  serial : Nat := 0
  pending : Option Pending := none
  requested : Nat := 0
  accepted : Nat := 0
  failed : Nat := 0
  stale : Nat := 0
  deriving Inhabited

initialize mailbox : Std.Mutex State ← Std.Mutex.new {}

/-- Explicit session selection: 0 = original Lean, 1 = Fidget, 2 = exact F64.
No unsupported backend silently changes numerical precision or resolution. -/
@[export progred_fidget_configure]
def configure (selection : UInt32) : IO Unit := mailbox.atomically do
  let s ← get
  let backend := if selection == 1 then "fidget" else if selection == 2 then "exact-f64" else "lean"
  set ({enabled := selection == 1 || selection == 2, backend := backend, session := s.session + 1} : State)

def mode : IO String := mailbox.atomically do
  return (← get).backend

private def valid (graph : String) (n : UInt32) (scale : Float) (rgb : UInt32) : Bool :=
  !graph.isEmpty && decide (graph.utf8ByteSize ≤ 1000000) &&
    decide (8 ≤ n.toNat ∧ n.toNat ≤ 1024) && CAD.finite scale &&
    decide (0 < scale ∧ scale ≤ 1000000) && decide (rgb.toNat ≤ 0xffffff)

private def remove (t : Ticket) : IO Unit := mailbox.atomically do
  let s ← get
  if s.pending.any (fun q => q.ticket == t) then set {s with pending := none}

/-- This renderer is passed only on the existing deferred async path.
Mutex protects state reads/writes, not rendering, JSON, sleep or guard invocation. -/
def render (generation : Nat) (current : IO Bool) (backend : String)
    (requestedResolution : UInt32) (size : Float) (material : String) (graph : String)
    (resolution : UInt32) (scale : Float) (rgb : UInt32) : IO ByteArray := do
  let requested := requestedResolution.toNat
  let effective := resolution.toNat
  let policy := decide (8 ≤ requested ∧ requested ≤ 1024) &&
    ((backend == "fidget" && effective == requested) ||
     (backend == "exact-f64" && effective == min requested 96))
  if !(← current) || !policy || !valid graph resolution scale rgb || !CAD.finite size || material.utf8ByteSize > 1024 then
    throw (IO.userError "Cancelled or invalid browser analytic request")
  let ticket ← mailbox.atomically do
    let s ← get
    if !s.enabled || s.backend != backend || s.pending.isSome then return none
    let t : Ticket := ⟨s.session,generation,s.serial+1⟩
    let q : Pending := {ticket := t,graph,backend,requestedResolution,sizeBits := size.toBits,material,resolution,scaleBits := scale.toBits,rgb}
    set {s with serial := t.serial,pending := some q,requested := s.requested+1}
    return some t
  let some t := ticket | throw (IO.userError "Browser analytic backend unavailable or busy")
  let deadline := (← IO.monoMsNow) + 10000
  try
    while (← IO.monoMsNow) < deadline do
      if !(← current) then throw (IO.userError "Superseded browser analytic request")
      let answer ← mailbox.atomically do
        let s ← get
        match s.pending with
        | some q =>
          if q.ticket == t then return q.reply
          else return some (.error "Obsolete browser analytic ticket")
        | none => return some (.error "Browser analytic request withdrawn")
      if let some a := answer then
        match a with
        | .ok bs =>
          if ← current then return bs
          else throw (IO.userError "Superseded browser analytic result")
        | .error e => throw (IO.userError e)
      IO.sleep 2
    throw (IO.userError "Browser analytic backend timed out")
  finally
    remove t

private def ticketJson (t : Ticket) : List (String × Json) :=
  [("session",toJson (toString t.session)),("generation",toJson (toString t.generation)),
   ("serial",toJson (toString t.serial))]

private def requestJson (q : Pending) : Json := Json.mkObj
  (ticketJson q.ticket ++ [("graph",toJson q.graph),("backend",toJson q.backend),("sizeBits",toJson (toString q.sizeBits.toNat)),
    ("material",toJson q.material),("requestedResolution",toJson q.requestedResolution.toNat),("resolution",toJson q.resolution.toNat),
    ("scaleBits",toJson (toString q.scaleBits.toNat)),("rgb",toJson q.rgb.toNat)])

/-- Owner consumes a new request at most once, only for its current generation.
Large JSON is assembled outside the mutex. -/
def take (generation : Nat) : IO Json := do
  let (s,q) ← mailbox.atomically do
    let s ← get
    if let some q := s.pending then
      if q.ticket.generation != generation then
        let next := {s with pending := none, stale := s.stale+1}
        set next
        return (next, none)
      else if !q.sent && q.reply.isNone then
        let next := {s with pending := some {q with sent := true}}
        set next
        return (next, some q)
    return (s, none)
  return Json.mkObj [("enabled",toJson s.enabled),("backend",toJson s.backend),("session",toJson (toString s.session)),
    ("generation",toJson (toString generation)),("requested",toJson s.requested),
    ("accepted",toJson s.accepted),("failed",toJson s.failed),("stale",toJson s.stale),
    ("request",match q with | some p => requestJson p | none => .null)]

private def strAt (j : Json) (name : String) : Option String :=
  ((j.getObjVal? name).bind Json.getStr?).toOption
private def natAt (j : Json) (name : String) : Option Nat :=
  ((j.getObjVal? name).bind Json.getNat?).toOption
private def boolAt (j : Json) (name : String) : Option Bool :=
  ((j.getObjVal? name).bind Json.getBool?).toOption

/-- Binary payload copied into one owned Lean ByteArray by C adapter.
Compare exact graph/view, not digest or ticket alone. Stale/wrong ticket
never completes current request; same-ticket malformed reply fails to Lean. -/
@[export progred_fidget_accept]
def accept (metadata : String) (rgba : ByteArray) : IO Unit := do
  if metadata.utf8ByteSize > 1100000 || rgba.size > 4194304 then return
  let .ok j := Json.parse metadata | return
  let session := strAt j "session"
  let generation := strAt j "generation"
  let serial := strAt j "serial"
  let graph := strAt j "graph"
  let backend := strAt j "backend"
  let sizeBits := strAt j "sizeBits"
  let material := strAt j "material"
  let requestedResolution := natAt j "requestedResolution"
  let resolution := natAt j "resolution"
  let scaleBits := strAt j "scaleBits"
  let rgb := natAt j "rgb"
  let ok := boolAt j "ok" == some true
  let error := (strAt j "error").getD "Browser Fidget failed"
  mailbox.atomically do
    let s ← get
    let some q := s.pending | return
    if session != some (toString q.ticket.session) ||
        generation != some (toString q.ticket.generation) ||
        serial != some (toString q.ticket.serial) || q.reply.isSome || !q.sent then
      set {s with stale := s.stale+1}
      return
    let exact := graph == some q.graph && backend == some q.backend && sizeBits == some (toString q.sizeBits.toNat) &&
      material == some q.material && requestedResolution == some q.requestedResolution.toNat && resolution == some q.resolution.toNat &&
      scaleBits == some (toString q.scaleBits.toNat) && rgb == some q.rgb.toNat
    let n := q.resolution.toNat
    let answer : Except String ByteArray :=
      if !exact then .error "Browser analytic semantic key mismatch"
      else if !ok then .error error
      else if rgba.size != 4*n*n then .error "Browser analytic byte-count mismatch"
      else .ok rgba
    let good := match answer with | .ok _ => true | .error _ => false
    set {s with pending := some {q with reply := some answer}, accepted := s.accepted + (if good then 1 else 0), failed := s.failed + (if good then 0 else 1)}

end Progred.BrowserField
