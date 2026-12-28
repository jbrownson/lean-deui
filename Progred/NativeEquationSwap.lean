import Progred.Outside
import Progred.LeanEquationAuthoring
import Progred.GidText.Selective

/-! A native checked structural graph transaction. The compiler runs in a
    bounded cancellable child, not the editor evaluator or browser. One
    current loading card owns the request; exact graph changes are applied
    together as one ordinary undoable write only after a validated reply. -/
open Progred Progred.LeanSyntax Progred.LeanAuthoritative
namespace Progred.NativeEquationSwap

private def graphLimit : Nat := 64 * 1024 * 1024
private def sameDocument (a b : Document) : Bool := a.root == b.root && a.cells.toList == b.cells.toList

private def cancelled : IO Unit := do
  if ← IO.checkCanceled then throw (IO.userError "Equation move cancelled")

private def waitFor (child : IO.Process.Child cfg) : IO UInt32 := do
  let deadline := (← IO.monoMsNow) + 60 * 1000
  repeat
    if let some code ← child.tryWait then return code
    if (← IO.checkCanceled) || (← IO.monoMsNow) ≥ deadline then
      child.kill
      discard <| child.wait
      throw (IO.userError "Equation move cancelled or exceeded 60 seconds")
    IO.sleep 20

/-- Ordinary graph transport and a bounded response. The child is invoked
    by explicit native consent; process separation is not a security sandbox. -/
unsafe def worker (input output owner left right revision : String) : IO Unit := do
  let reply ← try
    let beside := (← IO.appPath).parent.bind (·.parent) |>.map (· / "lib" / "lean")
    Lean.initSearchPath (← Lean.findSysroot) beside.toList
    unless (← (System.FilePath.mk input).metadata).byteSize.toNat ≤ graphLimit do
      throw (IO.userError "Equation move exceeds the graph transfer limit")
    let some owner := CellId.ofHex? owner | throw (IO.userError "Invalid declaration identity")
    let some left := CellId.ofHex? left | throw (IO.userError "Invalid first equation identity")
    let some right := CellId.ofHex? right | throw (IO.userError "Invalid second equation identity")
    let some revision := revision.toNat? | throw (IO.userError "Invalid document revision")
    let doc ← getOK (← GidText.parse (← IO.FS.readFile input))
    let result ← LeanEquationAuthoring.swapChecked doc ⟨owner,left,right,revision⟩
    let text := GidText.writeCompactSelective result
    unless text.utf8ByteSize ≤ graphLimit do throw (IO.userError "Equation result exceeds the graph transfer limit")
    pure ("ok\n" ++ text)
  catch e => pure ("error\n" ++ ((toString e).take 4096).toString)
  IO.FS.writeFile output reply

/-- Verify worker's output against the exact original graph, independent of
    its claimed success. Source values swap exactly as requested; only the
    chosen command, its existing compiler metadata and source-order value
    may differ. No unrelated cell is added, removed, or rewritten. -/
def verifyReturned (before after : Document) (req : LeanEquationEdit.Request) : Except String Unit := do
  let old ← defnOf before req.owner
  let new ← defnOf after req.owner
  let some expected := LeanEquationEdit.swapped? old req.left req.right | throw "Equation request is no longer valid"
  let (slot,stored) ← astSlot old
  let sealPath := slot.take 3 ++ [.key astSealKey]
  let some oldSeal := old.at? sealPath | throw "Original compiler seal is missing"
  let some restored := new.set slot stored | throw "Returned compiler slot is missing"
  let some restored := restored.set sealPath oldSeal | throw "Returned compiler seal slot is missing"
  unless restored == expected do throw "Worker changed more than the two requested clause values"
  let other := match stored with | .cell c => some c | _ => none
  unless before.cells.size == after.cells.size && before.cells.toList.all (fun (c,v) =>
    (after.definition? c).isSome && (c == req.owner || other == some c || after.definition? c == some v)) do
    throw "Worker changed unrelated cell identities or values"
  let oldRoot ← rootOf before
  let newRoot ← rootOf after
  let oldOrder ← fieldOf oldRoot chunksKey
  let newOrder ← fieldOf newRoot chunksKey
  let .list oldBody ← fieldOf oldOrder Kinds.sectionBody | throw "Missing original source order"
  let .list newBody ← fieldOf newOrder Kinds.sectionBody | throw "Missing returned source order"
  let some (p,order) := oldBody.toList.head? | throw "Missing original source order slot"
  unless oldBody.size == newBody.size do throw "Worker changed source-order guard shape"
  let replaced := newBody.set p trivial order
  let some resetOrder := newOrder.setStep (.key Kinds.sectionBody) (.list replaced) | throw "Missing returned source order field"
  let some resetRoot := newRoot.setStep (.key chunksKey) resetOrder | throw "Missing returned source metadata"
  unless resetRoot == oldRoot do throw "Worker changed unrelated module root information"
  let expectedDoc : Document := {before with cells := before.cells.insert req.owner expected}
  unless (← LeanData.exportBytes expectedDoc) == (← LeanData.exportBytes after) do
    throw "Worker changed source other than the requested equation order"

private unsafe def checked (doc : Document) (req : LeanEquationEdit.Request) : IO Document := do
  cancelled
  let text := GidText.writeCompactSelective doc
  unless text.utf8ByteSize ≤ graphLimit do throw (IO.userError "Equation graph exceeds the transfer limit")
  let back ← getOK (← GidText.parse text)
  unless sameDocument doc back do throw (IO.userError "Original equation graph did not round trip exactly")
  cancelled
  IO.FS.withTempFile fun _ input => IO.FS.withTempFile fun _ output => do
    IO.FS.writeFile input text
    let child ← IO.Process.spawn {
      cmd := (← IO.appPath).toString,
      args := #["--trusted-equation-swap-worker",input.toString,output.toString,req.owner.hex,req.left.hex,req.right.hex,toString req.revision],
      stdin := .null, stdout := .null, stderr := .null, setsid := true }
    let code ← waitFor child
    cancelled
    unless code == 0 do throw (IO.userError s!"Equation worker exited with status {code}")
    unless (← output.metadata).byteSize.toNat ≤ graphLimit+16 do throw (IO.userError "Equation worker output exceeded limit")
    let reply ← IO.FS.readFile output
    if reply.startsWith "error\n" then throw (IO.userError (reply.drop 6).toString)
    unless reply.startsWith "ok\n" do throw (IO.userError "Invalid equation worker response")
    let result ← getOK (← GidText.parse (reply.drop 3).toString)
    getOK (verifyReturned doc result req)
    cancelled
    return result

/-- Keep the canonical declaration in focus; changed internal clause paths
    no longer designate the same occurrences, so clear token selection.
    Ordinary graph write/history laws apply to this whole transaction. -/
def applySwap (m : Model) (doc : Document) : Except String Model := do
  let some root := doc.root | throw "Checked move returned no module root"
  let changes : List Model.Write := doc.cells.toList.filterMap fun (id,value) =>
    if m.doc.definition? id == some value then none else some (.define id value)
  let some next := m.write (changes ++ [.set [] root]) false | throw "Could not record checked graph transaction"
  unless sameDocument next.doc doc do throw "Recorded transaction differs from checked graph"
  let next := next.change (.select none)
  return {next with prompt := none, equationSwapAsked := none, drag := none, typingRun := false, reveal := true}

private def failed (m : Model) (prior : Browser) (problem : String) : Model :=
  {m with equationSwapAsked := none, prompt := some (.browse {prior with problem := some ((problem.take 4096).toString)}), drag := none}

structure Job where
  request : LeanEquationEdit.Request
  generation : Nat
  prior : Browser
  load : IO Document

def Job.view (job : Job) : BrowseView := .equationSwapWorking job.request job.generation

def Job.current (job : Job) (m : Model) : Bool :=
  m.documentRevision == job.request.revision && Graph.equationOwner? m == some job.request.owner &&
    (m.prompt.any fun | .browse b => b.view == job.view | _ => false)

structure Running where
  job : Job
  task : Task (Except IO.Error Document)
  current : Bool := true

structure Work where
  next : IO.Ref Nat
  running : IO.Ref (Option Running)
  queued : IO.Ref (Option Job)

def Work.new : IO Work := do return ⟨← IO.mkRef 0,← IO.mkRef none,← IO.mkRef none⟩

def Work.busy (work : Work) : IO Bool := do
  return (← work.running.get).isSome || (← work.queued.get).isSome

private def requestValid (m : Model) (b : Browser) (req : LeanEquationEdit.Request) : Bool :=
  m.nativeEquationSwap && b.view == .equationSwap req.owner &&
  Graph.equationOwner? m == some req.owner && m.documentRevision == req.revision &&
  (m.doc.definition? req.owner).any (fun v => (LeanEquationEdit.findChoice v req.left req.right).isSome)

unsafe def Work.begin (work : Work) (m : Model) (prior : Browser) (req : LeanEquationEdit.Request) : IO Model := do
  let generation ← work.next.modifyGet (fun n => (n,n+1))
  let job : Job := ⟨req,generation,prior,checked m.doc req⟩
  work.queued.set (some job)
  return {m with equationSwapAsked := none, prompt := some (.browse {view := job.view}), drag := none}

def Work.poll (work : Work) (m : Model) : IO (Model × Bool) := do
  let mut current := m
  let mut changed := false
  if let some running ← work.running.get then
    if ← IO.hasFinished running.task then
      work.running.set none
      if running.current && running.job.current current then
        current := match running.task.get with
          | .ok doc => match applySwap current doc with
            | .ok applied => applied
            | .error e => failed current running.job.prior e
          | .error e => failed current running.job.prior (toString e)
        changed := true
    else if running.current && !running.job.current current then
      IO.cancel running.task
      work.running.set (some {running with current := false})
  if let some job ← work.queued.get then
    if !job.current current then work.queued.set none
    else if (← work.running.get).isNone then
      let task ← IO.asTask job.load
      work.running.set (some ⟨job,task,true⟩)
      work.queued.set none
  return (current,changed)

def Work.stop (work : Work) : IO Unit := do
  work.queued.set none
  if let some running ← work.running.get then
    IO.cancel running.task
    for _ in [:10] do
      if ← IO.hasFinished running.task then break
      IO.sleep 20

unsafe def withSwap (work : Work) (give : Outside.Effects) : Outside.Effects := ⟨give.copy,fun m => do
  let (current,polled) ← work.poll {m.taken with nativeEquationSwap := true}
  let changed ← match current.equationSwapAsked with
    | some req =>
      match current.prompt with
      | some (.browse b) =>
        if requestValid current b req then work.begin current b req
        else pure {current with equationSwapAsked := none}
      | _ => pure {current with equationSwapAsked := none}
    | none => if polled || !m.nativeEquationSwap then pure current else return ← give.respond m
  let ordinary ← give.respond changed.taken
  return changed.emitted ++ ordinary⟩

end Progred.NativeEquationSwap
