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
private def cellArg (s : String) (message : String) : Except String CellId :=
  match CellId.ofHex? s with | some id => .ok id | none => .error message

private def revisionArg (s : String) : Except String Nat :=
  match s.toNat? with | some n => .ok n | none => .error "Invalid document revision"

private unsafe def runWorker (input output : String) (request : Except String LeanEquationEdit.Operation) : IO Unit := do
  let reply ← try
    discard <| Run.Runtime.initRequiredSearchPath
    unless (← (System.FilePath.mk input).metadata).byteSize.toNat ≤ graphLimit do
      throw (IO.userError "Equation edit exceeds the graph transfer limit")
    let request ← getOK request
    let doc ← getOK (← GidText.parse (← IO.FS.readFile input))
    let result ← match request with
      | .swap req => LeanEquationAuthoring.swapChecked doc req
      | .insert req => if req.kind == .term then LeanEquationAuthoring.replaceChecked doc req else LeanEquationAuthoring.insertChecked doc req
    let text := GidText.writeCompactSelective result
    unless text.utf8ByteSize ≤ graphLimit do throw (IO.userError "Equation result exceeds the graph transfer limit")
    pure ("ok\n" ++ text)
  catch e => pure ("error\n" ++ ((toString e).take 4096).toString)
  IO.FS.writeFile output reply

unsafe def worker (input output owner left right revision : String) : IO Unit :=
  runWorker input output (do
    return .swap ⟨← cellArg owner "Invalid declaration identity",← cellArg left "Invalid first equation identity",
      ← cellArg right "Invalid second equation identity",← revisionArg revision⟩)

unsafe def insertWorker (input output owner target revision text : String) : IO Unit :=
  runWorker input output (do
    return .insert ⟨← cellArg owner "Invalid declaration identity",← cellArg target "Invalid target equation identity",
      text,← revisionArg revision,.equation⟩)

unsafe def replaceWorker (input output owner target revision text : String) : IO Unit :=
  runWorker input output (do
    return .insert ⟨← cellArg owner "Invalid declaration identity",← cellArg target "Invalid target term identity",
      text,← revisionArg revision,.term⟩)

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

/-- Independently verify an insertion reply against the immutable request
    and real old graph. The only new cells are anchors of the exact new
    clause and separator; old slots and values remain unchanged. -/
def verifyInserted (before after : Document) (req : LeanEquationEdit.InsertRequest) : Except String Unit := do
  let old ← defnOf before req.owner
  let new ← defnOf after req.owner
  let some site := LeanEquationEdit.findInsertionSite old req.target | throw "Insertion site is no longer valid"
  let some (.list oldItems) := old.at? site.listPath | throw "Original equation list missing"
  let some (.list newItems) := new.at? site.listPath | throw "Returned equation list missing"
  let keys := oldItems.toList.map Prod.fst
  let [(_,clause),(_,gap)] := newItems.toList.filter (fun (p,_) => !keys.contains p) |
    throw "Worker did not add exactly one clause and separator slot"
  let some clausePiece := LeanData.Piece.decode clause [] | throw "Returned clause is not a source node"
  let some gapPiece := LeanData.Piece.decode gap [] | throw "Returned separator is not source trivia"
  unless clausePiece.category == "Lean.Parser.Term.matchAlt" && gapPiece.category == "trivia" &&
      clausePiece.bytes == req.text.toUTF8.data.toList && gapPiece.bytes == site.separator.toUTF8.data.toList do
    throw "Worker did not insert the exact authored clause and chosen whitespace"
  let some expected := LeanEquationEdit.insertValues old site clause gap | throw "Cannot reconstruct intended graph list insertion"
  let (slot,stored) ← astSlot old
  let sealPath := slot.take 3 ++ [.key astSealKey]
  let some oldSeal := old.at? sealPath | throw "Original compiler seal missing"
  let some restored := new.set slot stored | throw "Returned compiler slot missing"
  let some restored := restored.set sealPath oldSeal | throw "Returned compiler seal missing"
  unless restored == expected do throw "Worker changed an existing equation value or list position"
  let chunks := (← collectChunks clause) ++ (← collectChunks gap)
  let fresh := chunks.map (·.anchor)
  let other := match stored with | .cell c => some c | _ => none
  unless !fresh.isEmpty && fresh.eraseDups == fresh && fresh.all (fun c => !before.cells.contains c && after.cells.contains c) &&
    after.cells.size == before.cells.size+fresh.length && before.cells.toList.all (fun (c,v) =>
      (after.definition? c).isSome && (c == req.owner || other == some c || after.definition? c == some v)) do
    throw "Worker allocated unrelated cells or changed existing identities"
  let oldRoot ← rootOf before
  let newRoot ← rootOf after
  let oldOrder ← fieldOf oldRoot chunksKey
  let .list oldBody ← fieldOf oldOrder Kinds.sectionBody | throw "Missing original source order"
  let some (p,_) := oldBody.toList.head? | throw "Missing original source order slot"
  let expectedRoot ← LeanEquationAuthoring.insertOrderRefs oldRoot [.key chunksKey,.key Kinds.sectionBody,.element p] req.target fresh
  let .list oldEditable ← fieldOf oldRoot editableKey | throw "Missing original editable order"
  let .list newEditable ← fieldOf newRoot editableKey | throw "Missing returned editable order"
  let entries := newEditable.toList
  let newEditableIds ← (entries.drop oldEditable.size).mapM (cellOf ∘ Prod.snd)
  unless entries.take oldEditable.size == oldEditable.toList && newEditableIds.eraseDups == newEditableIds && newEditableIds.all fresh.contains do
    throw "Worker changed old editable token slots or added an unrelated permission"
  let some resetRoot := newRoot.setStep (.key editableKey) (.list oldEditable) | throw "Missing returned editable metadata"
  unless resetRoot == expectedRoot do throw "Worker changed other root values or original source-order slots"
  let expectedDoc : Document := {before with cells := before.cells.insert req.owner expected}
  unless (← LeanData.exportBytes expectedDoc) == (← LeanData.exportBytes after) do
    throw "Worker changed source beyond the inserted clause"

/-- Worker must replace exactly the chosen graph value; retired anchors
    alone disappear and new anchors belong exclusively to the new term.
    Independently verify the complete unaffected document and root slots. -/
def verifyReplaced (before after : Document) (req : LeanEquationEdit.InsertRequest) : Except String Unit := do
  let old ← defnOf before req.owner
  let new ← defnOf after req.owner
  let some site := LeanEquationEdit.findTermSite old req.target | throw "Term replacement site invalid"
  let some prior := old.at? site.path | throw "Original term missing"
  let some replacement := new.at? site.path | throw "New term missing"
  let some piece := LeanData.Piece.decode replacement [] | throw "Replacement is not compiler source data"
  unless piece.bytes == req.text.toUTF8.data.toList do throw "Worker did not return the exact authored term"
  unless !site.literal || (piece.category == "str" && LeanEquationEdit.ordinaryStringDraft req.text) do
    throw "Worker did not return one ordinary string literal"
  let removed := (← collectChunks prior).map (·.anchor)
  let fresh := (← collectChunks replacement).map (·.anchor)
  let some expected := LeanEquationEdit.replaceTerm old site replacement | throw "Cannot reconstruct selected term replacement"
  let (slot,stored) ← astSlot old
  let sealPath := slot.take 3 ++ [.key astSealKey]
  let some oldSeal := old.at? sealPath | throw "Original compiler seal missing"
  let some restored := new.set slot stored | throw "Returned compiler slot missing"
  let some restored := restored.set sealPath oldSeal | throw "Returned compiler seal missing"
  unless restored == expected do throw "Worker changed another source occurrence or graph position"
  let other := match stored with | .cell c => some c | _ => none
  unless !removed.isEmpty && removed.eraseDups == removed && removed.all (fun c => before.cells.contains c && !after.cells.contains c) &&
    !fresh.isEmpty && fresh.eraseDups == fresh && fresh.all (fun c => !before.cells.contains c && after.cells.contains c) &&
    after.cells.size+removed.length == before.cells.size+fresh.length && before.cells.toList.all (fun (c,v) =>
      removed.contains c || ((after.definition? c).isSome && (c == req.owner || other == some c || after.definition? c == some v))) do
    throw "Worker changed cell identities outside the selected term"
  let oldRoot ← rootOf before
  let newRoot ← rootOf after
  let oldOrder ← fieldOf oldRoot chunksKey
  let .list oldBody ← fieldOf oldOrder Kinds.sectionBody | throw "Original source order missing"
  let some (p,_) := oldBody.toList.head? | throw "Original source order slot missing"
  let expectedRoot ← LeanEquationAuthoring.spliceOrderRefs oldRoot [.key chunksKey,.key Kinds.sectionBody,.element p] removed fresh
  let expectedRoot ← LeanEquationAuthoring.removeEditable expectedRoot removed
  let .list oldEditable ← fieldOf expectedRoot editableKey | throw "Existing editable order missing"
  let .list newEditable ← fieldOf newRoot editableKey | throw "Returned editable order missing"
  let items := newEditable.toList
  let newIds ← (items.drop oldEditable.size).mapM (cellOf ∘ Prod.snd)
  unless items.take oldEditable.size == oldEditable.toList && newIds.eraseDups == newIds && newIds.all fresh.contains do
    throw "Worker changed surviving token permissions or added unrelated permissions"
  let some reset := newRoot.setStep (.key editableKey) (.list oldEditable) | throw "Missing returned editable metadata"
  unless reset == expectedRoot do throw "Worker changed other root values or surviving positions"
  let retired := removed.foldl (fun (set : Std.HashSet CellId) id => set.insert id) {}
  unless !(GidText.mentions newRoot).any retired.contains &&
    !after.cells.toList.any (fun (_,v) => (GidText.mentions v).any retired.contains) do
    throw "A surviving graph reference targets a retired term anchor"
  let candidate : Document := {before with cells := before.cells.insert req.owner expected}
  unless (← LeanData.exportBytes candidate) == (← LeanData.exportBytes after) do
    throw "Worker changed bytes outside the selected term"

private unsafe def checked (doc : Document) (operation : LeanEquationEdit.Operation) : IO Document := do
  cancelled
  let text := GidText.writeCompactSelective doc
  unless text.utf8ByteSize ≤ graphLimit do throw (IO.userError "Equation graph exceeds the transfer limit")
  let back ← getOK (← GidText.parse text)
  unless sameDocument doc back do throw (IO.userError "Original equation graph did not round trip exactly")
  cancelled
  IO.FS.withTempFile fun _ input => IO.FS.withTempFile fun _ output => do
    IO.FS.writeFile input text
    let args := match operation with
      | .swap req => #["--trusted-equation-swap-worker", input.toString, output.toString, req.owner.hex, req.left.hex, req.right.hex, toString req.revision]
      | .insert req => #[if req.kind == .term then "--trusted-term-replace-worker" else "--trusted-equation-insert-worker", input.toString, output.toString, req.owner.hex, req.target.hex, toString req.revision, req.text]
    let child ← IO.Process.spawn {
      cmd := (← IO.appPath).toString,
      args,
      stdin := .null, stdout := .null, stderr := .null, setsid := true }
    let code ← waitFor child
    cancelled
    unless code == 0 do throw (IO.userError s!"Equation worker exited with status {code}")
    unless (← output.metadata).byteSize.toNat ≤ graphLimit+16 do throw (IO.userError "Equation worker output exceeded limit")
    let reply ← IO.FS.readFile output
    if reply.startsWith "error\n" then throw (IO.userError (reply.drop 6).toString)
    unless reply.startsWith "ok\n" do throw (IO.userError "Invalid equation worker response")
    let result ← getOK (← GidText.parse (reply.drop 3).toString)
    getOK (match operation with
      | .swap req => verifyReturned doc result req
      | .insert req => if req.kind == .term then verifyReplaced doc result req else verifyInserted doc result req)
    cancelled
    return result

/-- Keep the canonical declaration in focus; changed internal clause paths
    no longer designate the same occurrences, so clear token selection.
    Ordinary graph write/history laws apply to this whole transaction. -/
def applySwap (m : Model) (doc : Document) : Except String Model := do
  let some root := doc.root | throw "Checked move returned no module root"
  let changes : List Change := doc.cells.toList.filterMap fun (id,value) =>
    if m.doc.definition? id == some value then none else some (.write ⟨.cell id,[]⟩ (some value))
  let retired : List Change := m.doc.cells.toList.filterMap fun (id,_) =>
    if doc.cells.contains id then none else some (.write ⟨.cell id,[]⟩ none)
  let next := m.enact (changes ++ retired ++ [.write ⟨.root,[]⟩ (some root)]) false
  unless sameDocument next.doc doc do throw "Recorded transaction differs from checked graph"
  let next := next.change (.select none)
  return {next with prompt := none, equationSwapAsked := none, equationInsertAsked := none, drag := none, typingRun := false, reveal := true}

private def failed (m : Model) (prior : Browser) (problem : String) : Model :=
  {m with equationSwapAsked := none, equationInsertAsked := none, prompt := some (.browse {prior with problem := some ((problem.take 4096).toString)}), drag := none}

structure Job where
  operation : LeanEquationEdit.Operation
  generation : Nat
  prior : Browser
  load : IO Document

def Job.view (job : Job) : BrowseView :=
  match job.operation with
  | .swap r => .equationSwapWorking r job.generation
  | .insert r => .equationInsertWorking r job.generation

def Job.current (job : Job) (m : Model) : Bool :=
  !m.sourceOnly && m.documentRevision == job.operation.revision && Graph.structuralOwner? m == some job.operation.owner &&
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
  m.nativeEquationSwap && !m.sourceOnly && b.view == .equationSwap req.owner &&
  Graph.equationOwner? m == some req.owner && m.documentRevision == req.revision &&
  (m.doc.definition? req.owner).any (fun v => (LeanEquationEdit.findChoice v req.left req.right).isSome)

private def insertRequestValid (m : Model) (b : Browser) (req : LeanEquationEdit.InsertRequest) : Bool :=
  m.nativeEquationSwap && !m.sourceOnly && b.view == .equationInsertDraft req.owner req.target req.revision req.kind &&
  b.query.text == req.text && LeanEquationEdit.validFor req.kind req.text &&
  Graph.draftOwner? m req.kind == some req.owner && m.documentRevision == req.revision &&
  (m.doc.definition? req.owner).any (fun v => LeanEquationEdit.targetExists v req.target req.kind)

unsafe def Work.begin (work : Work) (m : Model) (prior : Browser) (op : LeanEquationEdit.Operation) : IO Model := do
  if m.sourceOnly then return {m with equationSwapAsked := none,equationInsertAsked := none}
  let generation ← work.next.modifyGet (fun n => (n,n+1))
  let job : Job := ⟨op,generation,prior,checked m.doc op⟩
  work.queued.set (some job)
  return { m with
    equationSwapAsked := none, equationInsertAsked := none
    prompt := some (.browse {view := job.view}), drag := none }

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
  let cleared := {current with equationSwapAsked := none, equationInsertAsked := none}
  let changed ← match current.equationSwapAsked,current.equationInsertAsked with
    | some req,none =>
      match current.prompt with
      | some (.browse b) =>
        if requestValid current b req then work.begin current b (.swap req) else pure cleared
      | _ => pure cleared
    | none,some req =>
      match current.prompt with
      | some (.browse b) =>
        if insertRequestValid current b req then work.begin current b (.insert req) else pure cleared
      | _ => pure cleared
    | some _,some _ => pure cleared
    | none,none => if polled || !m.nativeEquationSwap then pure current else return ← give.respond m
  let ordinary ← give.respond changed.taken
  return changed.emitted ++ ordinary⟩

end Progred.NativeEquationSwap
