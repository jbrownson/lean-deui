import Progred.GidText.Selective
import Progred.Outside
import Progred.LeanCheck
import Progred.CheckReportJson

/-! Explicit, transient native check of the actual unsaved authoritative
graph. Checking uses a separate process so Lean's importing/initializer
flags cannot conflict with the GUI's ordinary evaluator. -/

open Progred
namespace Progred.NativeCheck

def graphLimit : Nat := 64 * 1024 * 1024
def replyLimit : Nat := 8 * 1024 * 1024
def childLimitMs : Nat := 60 * 1000

/-- A proof query travels next to, not inside, the exact GID transport.
The old plain-graph worker input stays valid. The echoed fresh request
identifies the one immutable selected declaration+editor revision. -/
private def proofInput (text : String) : Except String (Option ProofRequest × Option TermRequest × String) := do
  if text.startsWith "ProgredTermRequest/1 " then
    let header := (text.takeWhile (· != '\n')).toString
    let ["ProgredTermRequest/1",owner,anchor,revision,nonce] := header.splitOn " " |
      throw "Malformed term inspection request"
    let some owner := CellId.ofHex? owner | throw "Malformed term owner"
    let some anchor := CellId.ofHex? anchor | throw "Malformed term anchor"
    let some nonce := CellId.ofHex? nonce | throw "Malformed term request identity"
    let some revision := revision.toNat? | throw "Malformed term document revision"
    return (none,some ⟨owner,anchor,revision,nonce⟩,(text.drop (header.length+1)).toString)
  if !text.startsWith "ProgredProofRequest/1 " then return (none,none,text)
  let header := (text.takeWhile (· != '\n')).toString
  let ["ProgredProofRequest/1",owner,revision,nonce] := header.splitOn " " |
    throw "Malformed proof inspection request"
  let some owner := CellId.ofHex? owner | throw "Malformed proof owner"
  let some nonce := CellId.ofHex? nonce | throw "Malformed proof request identity"
  let some revision := revision.toNat? | throw "Malformed proof document revision"
  return (some ⟨owner,revision,nonce⟩,none,(text.drop (header.length+1)).toString)

private def proofTransport (graph : String) (request : Option ProofRequest) (term : Option TermRequest) : String :=
  if let some t := term then s!"ProgredTermRequest/1 {t.owner.hex} {t.anchor.hex} {t.revision} {t.nonce.hex}\n" ++ graph
  else match request with
  | none => graph
  | some r => s!"ProgredProofRequest/1 {r.owner.hex} {r.revision} {r.nonce.hex}\n" ++ graph

private partial def containsBy (p : LeanData.Piece) : Bool :=
  match p with
  | .leaf .. => false
  | .node k children => k == "Lean.Parser.Term.byTactic" || children.any containsBy

/-- Use the already focused actual source declaration (ordinary Outline
focus), not raw source text, a selected scalar, or a separate editor mode.
Ask for proof context only when there is a genuine by block. -/
private def focusedProofOwner (m : Model) : Option CellId := do
  let f ← m.focus
  let .cell owner := f.place.start | none
  let canonical ← Graph.sourceDeclaration? m owner
  guard (f.path == canonical.path)
  let v ← m.doc.definition? owner
  let source ← LeanData.blockPiece? v
  guard (containsBy source)
  return owner

/-- The child is invoked only by an explicit native action. It decodes
the graph and runs the actual direct compiler; never exports source to
be parsed or writes an ordinary Lean module. -/
unsafe def worker (input output : String) : IO Unit := do
  let report ← try
    discard <| Run.Runtime.initRequiredSearchPath
    if (← (System.FilePath.mk input).metadata).byteSize.toNat > graphLimit then
      pure (CheckReport.rejected "Authoritative graph exceeds the 64 MiB check limit")
    else
      match proofInput (← IO.FS.readFile input) with
      | .error e => pure (CheckReport.rejected e)
      | .ok (request,term,graph) =>
        match ← GidText.parse graph with
        | .error e => pure (CheckReport.rejected ("Graph read failed: " ++ e))
        | .ok doc => LeanCheck.checkDocument doc request term
  catch e => pure (CheckReport.rejected (toString e))
  let response := (CheckReport.toWire report).compress
  if response.utf8ByteSize > replyLimit then
    IO.FS.writeFile output (CheckReport.toWire (CheckReport.rejected "Compiler diagnostic response exceeded its limit")).compress
  else IO.FS.writeFile output response

private def sameDoc (a b : Document) : Bool :=
  a.root == b.root && a.cells.toList == b.cells.toList

private def waitFor (child : IO.Process.Child cfg) : IO UInt32 := do
  let deadline := (← IO.monoMsNow) + childLimitMs
  repeat
    if let some code ← child.tryWait then return code
    if (← IO.monoMsNow) ≥ deadline then
      child.kill
      discard <| child.wait
      throw (IO.userError "Direct Lean check exceeded 60 seconds; use the native CLI for a longer check")
    IO.sleep 20

/-- Serialize exactly the current Model document, not its saved file.
The standard compact writer is lossless; validate the exact graph at
the process boundary as well, especially when working unsaved. A
trusted child can execute compile-time IO: this is process separation,
not a security sandbox. No arbitrary console output is captured. -/
unsafe def checkCurrent (doc : Document) (request : Option ProofRequest := none)
    (term : Option TermRequest := none) : IO CheckReport := do
  unless request.isNone || term.isNone do throw (IO.userError "Choose a single inspection kind")
  let graph := GidText.writeCompactSelective doc
  unless graph.utf8ByteSize ≤ graphLimit do
    throw (IO.userError "Authoritative graph exceeds the 64 MiB check limit")
  let .ok restored ← GidText.parse graph | throw (IO.userError "Current graph cannot round trip")
  unless sameDoc restored doc do throw (IO.userError "Current graph did not round trip exactly")
  IO.FS.withTempFile fun _ input =>
    IO.FS.withTempFile fun _ output => do
      IO.FS.writeFile input (proofTransport graph request term)
      let child ← IO.Process.spawn {
        cmd := (← IO.appPath).toString,
        args := #["--trusted-check-worker", input.toString, output.toString],
        stdin := .null, stdout := .null, stderr := .null, setsid := true }
      let code ← waitFor child
      unless code == 0 do throw (IO.userError s!"Native Lean check worker exited with status {code}")
      unless (← output.metadata).byteSize.toNat ≤ replyLimit do
        throw (IO.userError "Compiler diagnostic response exceeded its limit")
      let result := (Lean.Json.parse (← IO.FS.readFile output)).bind CheckReport.fromWire
      match result with
      | .ok report =>
        match term,report.term with
        | none,none => pure ()
        | some t,some actual =>
          unless report.checked && t == actual.request do
            throw (IO.userError "Term context reply does not identify the checked graph revision")
        | some _,none =>
          if report.checked then throw (IO.userError "Checked term reply lost its request identity")
        | none,some _ => throw (IO.userError "Unexpected term inspection reply")
        match request, report.proof with
        | none, none => pure report
        | some r, some proof =>
          unless report.checked && proof.request == r do
            throw (IO.userError "Proof state reply does not identify the checked graph revision")
          pure report
        | some _, none =>
          if report.checked then throw (IO.userError "Checked proof reply lost its request identity")
          else pure report
        | none, some _ => throw (IO.userError "Unexpected proof inspection reply")
      | .error e => throw (IO.userError e)

/-- A report is only the current modal page. It cannot become a saved
graph property or leave a false persistent green check after editing. -/
def completed (m : Model) (report : CheckReport) : Model :=
  { m with checkAsked := false, prompt := some (.browse {view := .checkResults report}), drag := none }

/-- Reporting is read-only, including exact undo/redo lists, dirty state,
current selection, focus, folds and Back history. -/
theorem completed_readOnly (m : Model) (report : CheckReport) :
    let next := completed m report
    next.doc = m.doc ∧ next.undo = m.undo ∧ next.redo = m.redo ∧ next.dirty = m.dirty ∧
      next.selection = m.selection ∧ next.focus = m.focus ∧ next.folds = m.folds ∧ next.trail = m.trail :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Only explicit confirmation from the still-current trusted card may
check. The ordinary synchronous outside boundary owns this immutable
snapshot until the worker responds; diagnostic navigation therefore
reads that same document from its transient modal page. -/
unsafe def respond (m : Model) : IO Model := do
  unless m.checkAsked do return m
  unless m.nativeCheck && !m.sourceOnly && LeanData.isAuthoritative m.doc do
    return { m with checkAsked := false }
  let some (.browse browser) := m.prompt | return { m with checkAsked := false }
  unless browser.view == .checkLean do return { m with checkAsked := false }
  let request ← match focusedProofOwner m with
    | none => pure none
    | some owner => pure (some ⟨owner,m.documentRevision,← CellId.new⟩)
  let term ← match Graph.termTarget? m with
    | none => pure none
    | some (owner,anchor) => pure (some ⟨owner,anchor,m.documentRevision,← CellId.new⟩)
  let report ← try checkCurrent m.doc (if term.isSome then none else request) term
    catch e => pure (CheckReport.rejected (toString e))
  return completed m report

unsafe def withCheck (give : Outside.Effects) : Outside.Effects :=
  ⟨give.copy, fun m => do
    if m.nativeCheck && !m.checkAsked then return ← give.respond m
    let checked ← respond { m.taken with nativeCheck := true }
    let ordinary ← give.respond checked.taken
    return checked.emitted ++ ordinary⟩

/-- info: 'Progred.NativeCheck.completed_readOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.NativeCheck.completed_readOnly

end Progred.NativeCheck
