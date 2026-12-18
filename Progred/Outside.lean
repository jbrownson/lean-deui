import Progred.Window
import Progred.Skinny
import Progred.Protocol
import Progred.Evaluation

/-!
What reaches the editor from outside its pure update: fresh cell ids, what
evaluations give, and the file written when a save is asked. The window's
loop asks for these after each batch of events, and they go into the model
as edits like any other.
-/

namespace Progred.Outside

open Progred Deui

/-- The runtime's answers before translating diagnostics back to the document. -/
abbrev Memo := IO.Ref (Evaluation.Answers (Except (List Run.Problem) Run.Shown))

/-- A message with the Lean names of the document's cells, `p_` or `d_` and
the cell's id, as the cells are shown. -/
def named (m : Model) (message : String) : String := Id.run do
  let chars := message.toList.toArray
  let mut out := ""
  let mut i := 0
  while i < chars.size do
    let c := chars[i]!
    let boundary := i == 0 || !(chars[i - 1]!.isAlphanum || chars[i - 1]! == '_')
    if boundary && (c == 'p' || c == 'd') && chars[i + 1]? == some '_' && i + 34 ≤ chars.size then
      match CellId.ofHex? (String.ofList (chars.extract (i + 2) (i + 34)).toList) with
      | some id =>
        out := out ++ m.doc.shown m.library id
        i := i + 34
        continue
      | none => pure ()
    out := out.push c
    i := i + 1
  return out

/-- What each evaluation in the document gives. -/
unsafe def evaluate (rt : Run.Runtime) (memo : Memo) (m : Model) : IO (List (Value × Outcome)) := do
  let mut known ← memo.get
  let mut count := 0
  let mut results := #[]
  for e in Skinny.expressions m.doc do
    match Skinny.convert m.doc m.library e with
    | .error f => results := results.push (e, Outcome.failed f.message)
    | .ok (commands, term, nodes) =>
      let (answer, next) ← Evaluation.ask (fun q => rt.eval q.commands q.term) known ⟨commands, term⟩
      known := next
      count := count + 1
      let outcome := match answer with
        | .ok s =>
          match s.layout with
          | some v =>
            if (Node.read v).isSome then Outcome.layout v s.type
            else Outcome.value s.value s.type
          | none => Outcome.value s.value s.type
        | .error ps =>
          let node := (ps.head?.map (·.node)).getD 0
          let at_ := if node == 0 then none else nodes[node - 1]?.join
          Outcome.failed (named m ((ps.head?.map (·.message)).getD "it failed")) at_
      results := results.push (e, outcome)
  memo.set (Evaluation.keep known count)
  return results.toList

/-- A projection function or its raw diagnostic, by the exact syntax elaborated. -/
abbrev Functions := IO.Ref (Evaluation.Answers (Except (List Run.Problem) (Value → Value)))

/-- Every record of a kind in a value, after those found. -/
partial def recordsOf (k : CellId) (found : Array Value) : Value → Array Value
  | .cell _ | .blob _ => found
  | .list items => items.foldl (fun found _ v => recordsOf k found v) found
  | v@(.record fields) =>
    let found := if v.kind? == some k && !found.contains v then found.push v else found
    fields.foldl (fun found _ w => recordsOf k found w) found

/-- What the projections that are functions give: for each def whose
projection isn't a layout as it stands, its function run on every record of
the kind in the document, together with any errors by kind cell so the UI
can show them on affected records. -/
unsafe def project (rt : Run.Runtime) (functions : Functions) (m : Model) :
    IO (List (Value × Value × Value) × List (CellId × String)) := do
  let mut known ← functions.get
  let mut count := 0
  let mut out := #[]
  let mut errs := #[]
  for (c, d) in m.doc.cells.toList do
    if d.kind? == some Kinds.def_ then
      if let some p := d.field? Kinds.projection then
        let source := match p with
          | .cell x => (m.doc.lookup? m.library x).getD p
          | _ => p
        if (Node.read source).isNone then
          match Skinny.function m.doc m.library p with
          | .error f => errs := errs.push (c, f.message)
          | .ok (commands, term) =>
            let (answer, next) ← Evaluation.ask (fun q => rt.function q.commands q.term)
              known ⟨commands, term⟩
            known := next
            count := count + 1
            match answer with
            | .error ps =>
              errs := errs.push (c, named m ((ps.head?.map (·.message)).getD "it failed"))
            | .ok f =>
              let records := m.doc.cells.toList.foldl (fun found (_, v) => recordsOf c found v)
                ((m.doc.root.map (recordsOf c #[])).getD #[])
              for v in records do
                out := out.push (source, v, f v)
  functions.set (Evaluation.keep known count)
  return (out.toList, errs.toList)

/-- A clipboard: the window's, or one that stands in for it. -/
structure Clipboard where
  set : String → IO Unit
  get : IO String

/-- A clipboard that's only a place in memory, for running with no window. -/
def Clipboard.inMemory : IO Clipboard := do
  let held ← IO.mkRef ""
  return ⟨held.set, held.get⟩

/-- Files, by their paths: the disk's, or ones that stand in for them. What
goes wrong reading or writing one is said, in a line. -/
structure Files where
  read : String → IO (Except String String)
  write : String → String → IO (Except String Unit)

/-- An error, as the line a prompt shows. -/
def problemOf (e : IO.Error) : String := ((toString e).splitOn "\n").headD ""

def Files.onDisk : Files where
  read path := try return .ok (← IO.FS.readFile path) catch e => return .error (problemOf e)
  write path text := try return .ok (← IO.FS.writeFile path text) catch e => return .error (problemOf e)

/-- Files that are only a place in memory, for running with no disk to
write on. One that was never written reads as `else_`, if that's given. -/
def Files.inMemory (else_ : Option String := none) : IO Files := do
  let held : IO.Ref (List (String × String)) ← IO.mkRef []
  return {
    read := fun path => do
      match ((← held.get).lookup path).orElse fun _ => else_ with
      | some text => return .ok text
      | none => return .error s!"no file {path}"
    write := fun path text => do
      held.modify fun files => (path, text) :: files.filter (·.1 != path)
      return .ok () }

/-- The platform's dialogs, or none. `file` asks for a file, to save to or
to open, starting from a folder or file, and says whether it could be
asked; the answer comes later by `answer`: none till there is one, then the
path chosen or none, or why the platform couldn't ask after all. `ask` asks
whether to go on with something, by a button named for it, and waits for
the answer; none if it couldn't be asked. -/
structure Dialogs where
  file : (saving : Bool) → (from_ : String) → IO Bool
  answer : IO (Option (Except String (Option String)))
  ask : (question accept : String) → IO (Option Bool)

/-- No dialogs: the window asks, on a card. -/
def Dialogs.none : Dialogs := ⟨fun _ _ => pure false, pure .none, fun _ _ => pure .none⟩

/-- A prompt that's the platform's to ask, asked: a file in its dialog, and
the answer taken when it comes; whether to lose changes, in its message
box. Where the platform can't ask, the window does, on a card. State
transitions go through the pure `Protocol.dialog`. -/
def asked (dialogs : Dialogs) (m : Model) : IO (Option Model) := do
  match m.prompt with
  | some (.file saving from_ false) =>
    if ← dialogs.file saving from_ then return some (Protocol.dialog m .fileOpened)
    else return some (Protocol.dialog m (.fileUnavailable none))
  | some (.file _ _ true) =>
    match ← dialogs.answer with
    | some (.ok (some path)) => return some (Protocol.dialog m (.fileChosen path))
    | some (.ok .none) => return some (Protocol.dialog m .cancelled)
    | some (.error why) =>
      -- Why is the platform's business; the window says only that it's asking instead.
      IO.eprintln s!"no file dialog: {why}"
      return some (Protocol.dialog m (.fileUnavailable (some "There's no file dialog here to ask with: type the path.")))
    | .none => return .none
  | some (.discard _ false) =>
    let go ← dialogs.ask "Discard the changes that aren't saved?" "Discard"
    return some (Protocol.dialog m (.discardAnswered go))
  | _ => return .none

structure LoadedLibraries where
  cells : Library := []
  sources : List LibrarySource := []

/-- Load external `.gid` library documents from file paths (resolving relative
paths against `baseDir`) and merge their cell definitions into one `Library`. -/
def loadLibraries (files : Files) (baseDir : String) (paths : List String) : IO LoadedLibraries := do
  let mut acc : LoadedLibraries := {}
  for p in paths do
    let resolved := if p.startsWith "/" || baseDir.isEmpty then p else baseDir ++ p
    match ← files.read resolved with
    | .ok text =>
      match ← GidText.parse text with
      | .ok d =>
        let cells := Library.ofDocument d
        acc := ⟨Library.merge cells acc.cells, ⟨resolved, cells.map Prod.fst⟩ :: acc.sources⟩
      | .error e => IO.eprintln s!"library {resolved}: {e}"
    | .error e => IO.eprintln s!"library {resolved}: {e}"
  return acc

/-- Synchronous outside I/O pass shared by `edits` and `editsAsync`: fetches
fresh IDs, clipboard, platform dialog answers, and file read/write outcomes,
applying every state transition through the pure `Progred.Protocol`. -/
def syncPass (files : Files) (dialogs : Dialogs) (clipboard : Clipboard) (m : Model) : IO (Model × Bool) := do
  let mut m' := m.taken
  let mut changed := false
  if m.ids.length < 32 then
    let more ← (List.range 64).mapM fun _ => CellId.new
    m' := Protocol.addIds m' more
    changed := true
  if let some text := m.copied then
    clipboard.set text
    m' := Protocol.copyDelivered m'
    changed := true
  if m.pasteAsked then
    let text ← clipboard.get
    let clip ←
      if !m'.prompt.isSome && text.trimAscii.startsWith "{" then
        match ← GidText.parse text with
        | .ok d => pure (some d)
        | .error _ => pure none
      else pure none
    m' := Protocol.paste m' text clip
    changed := true
  if let some answered ← asked dialogs m' then
    m' := answered
    changed := true
  if let some path := m'.saveAsked then
    let request := Protocol.save m' path
    let result ← files.write path request.1
    m' := request.2 result
    changed := true
  if let some request := m'.openAsked then
    match request with
    | .file path =>
      let read ← match ← files.read path with
        | .ok text => GidText.parse text
        | .error e => pure (.error e)
      let libraries ← match read with
        | .ok doc => loadLibraries files (Model.folderOf path) doc.libraryPaths
        | .error _ => pure {}
      m' := Protocol.opened m' path read libraries.cells libraries.sources
    | .example which =>
      let result ← GidText.parse which.source
      if let .error problem := result then IO.eprintln s!"{(Command.example which).label}: {problem}"
      m' := Protocol.exampleOpened m' result
    changed := true
  return (m', changed)

/-- The edits from outside, for a model: ids topped up, what was copied put
on the clipboard, a paste asked for read from it, the platform asked what
a prompt asks, a file written if a save was asked, one read if it was asked
to be opened, or a bundled example parsed, and evaluations run if the
document changed. A file that
can't be written, read or made sense of leaves the document as it is, and
the window says why. -/
unsafe def edits (rt : Run.Runtime) (memo : Memo) (functions : Functions) (files : Files)
    (dialogs : Dialogs) (clipboard : Clipboard) (m : Model) : IO (List Model.Edit) := do
  let (m', changed) ← syncPass files dialogs clipboard m
  let mut m' := m'
  let mut changed := changed
  if m'.stale then
    let (layouts, projErrs) ← project rt functions m'
    let results ← evaluate rt memo m'
    let (m'', _) := Protocol.applyEval m' results layouts projErrs
    m' := { m'' with stale := false }
    changed := true
  return if changed then m'.emitted else []

/-- What the world outside gives a window's model: the edits it makes
(`edits`), applied and settled; and whether they left the selection where
nothing's drawn, for settling to land. -/
unsafe def given (give : Model → IO (List Model.Edit)) (w : Boxed.Window) : IO (Boxed.Window × Bool) := do
  let edits ← give w.m
  if edits.isEmpty then return (w, false)
  let edited := w.edited edits
  return (edited.settled, edited.strands)

/-! ## Asynchronous evaluation

For the interactive window (`Progred/Main.lean`), Skinny elaboration and
evaluation run on a background `Task` so typing, scrolling and quitting
never stall — even on a slow or diverging `partial def`. Only one worker
task runs at a time, owned exclusively between launch and completion, so
`memo` and `functions` need no locks; rapid edits coalesce in `queued`. -/

/-- Single-worker background evaluator state, touched only on the UI thread. -/
structure AsyncEval where
  task : IO.Ref (Option (Task (Except IO.Error Protocol.EvalOutput)))
  queued : IO.Ref (Option Model)

def AsyncEval.new : IO AsyncEval := do
  return ⟨← IO.mkRef none, ← IO.mkRef none⟩

def AsyncEval.busy (a : AsyncEval) : IO Bool := do
  return (← a.task.get).isSome || (← a.queued.get).isSome

/-- Interactive outside edits: ids, clipboard, dialogs and file I/O run
synchronously via `syncPass`; Skinny evaluations and function projections
run on a background task and land as ordinary model edits when finished. -/
unsafe def editsAsync (rt : Run.Runtime) (memo : Memo) (functions : Functions) (async : AsyncEval)
    (files : Files) (dialogs : Dialogs) (clipboard : Clipboard) (m : Model) : IO (List Model.Edit) := do
  let (m', changed) ← syncPass files dialogs clipboard m
  let mut m' := m'
  let mut changed := changed
  -- Harvest any finished background evaluation before launching the next.
  if let some t ← async.task.get then
    if ← IO.hasFinished t then
      async.task.set none
      match t.get with
      | .ok out =>
        let (m'', evalChanged) := Protocol.finished m' (← async.queued.get) out
        m' := m''
        if evalChanged then changed := true
      | .error _ => pure ()
  if m'.stale then
    async.queued.set (some m')
    m' := { m' with stale := false }
    changed := true
  if (← async.task.get).isNone then
    if let some qm ← async.queued.get then
      async.queued.set none
      let t ← IO.asTask do
        let (layouts, projErrs) ← project rt functions qm
        let results ← evaluate rt memo qm
        return ⟨results, layouts, projErrs⟩
      async.task.set (some t)
  return if changed then m'.emitted else []

end Progred.Outside
