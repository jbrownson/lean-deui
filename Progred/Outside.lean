import Progred.Window
import Progred.Skinny

/-!
What reaches the editor from outside its pure update: fresh cell ids, what
evaluations give, and the file written when a save is asked. The window's
loop asks for these after each batch of events, and they go into the model
as edits like any other.
-/

namespace Progred.Outside

open Progred Deui

/-- What an expression gave, remembered by the Lean it became, so an edit
elsewhere doesn't run it again. -/
abbrev Memo := IO.Ref (List (String × Outcome))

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
  let known ← memo.get
  let mut results := []
  let mut kept := []
  for e in Skinny.expressions m.doc do
    match Skinny.convert m.doc m.library e with
    | .error f => results := results ++ [(e, Outcome.failed f.message)]
    | .ok (commands, term, nodes) =>
      let key := String.join (commands.toList.map toString) ++ " ⊢ " ++ toString term
      let outcome ← match known.find? (·.1 == key) with
        | some (_, o) => pure o
        | none =>
          match ← rt.eval commands term with
          | .ok s => pure (Outcome.value s.value s.type)
          | .error ps =>
            let at_ := (ps.head?.bind fun p => nodes[p.node - 1]?).join
            pure (Outcome.failed (named m ((ps.head?.map (·.message)).getD "it failed")) (if (ps.head?.map (·.node)).getD 0 == 0 then none else at_))
      results := results ++ [(e, outcome)]
      kept := (key, outcome) :: kept
  memo.set kept
  return results

/-- Projections that are functions, by the Lean they became, so one is
elaborated once. -/
abbrev Functions := IO.Ref (List (String × (Value → Value)))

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
  let known ← functions.get
  let mut kept := []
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
            let key := String.join (commands.toList.map toString) ++ " ⊢ " ++ toString term
            let f ← match known.find? (·.1 == key) with
              | some (_, f) => pure (some f)
              | none =>
                match ← rt.function commands term with
                | .ok f => pure (some f)
                | .error ps =>
                  errs := errs.push (c, named m ((ps.head?.map (·.message)).getD "it failed"))
                  pure none
            if let some f := f then
              kept := (key, f) :: kept
              let records := m.doc.cells.toList.foldl (fun found (_, v) => recordsOf c found v)
                ((m.doc.root.map (recordsOf c #[])).getD #[])
              for v in records do
                out := out.push (source, v, f v)
  functions.set kept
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
box. Where the platform can't ask, the window does, on a card. -/
def asked (dialogs : Dialogs) (m : Model) : IO (Option Model) := do
  match m.prompt with
  | some (.file saving from_ false) =>
    if ← dialogs.file saving from_ then return some { m with prompt := some (.file saving from_ true) }
    else return some (m.askingPath saving from_)
  | some (.file saving from_ true) =>
    match ← dialogs.answer with
    | some (.ok (some path)) => return some (m.fileChosen saving path)
    | some (.ok .none) => return some m.promptClosed
    | some (.error why) =>
      -- Why is the platform's business; the window says only that it's asking instead.
      IO.eprintln s!"no file dialog: {why}"
      return some (m.askingPath saving from_ (some "There's no file dialog here to ask with: type the path."))
    | .none => return .none
  | some (.discard then_ false) =>
    match ← dialogs.ask "Discard the changes that aren't saved?" "Discard" with
    | some true => return some (m.promptAccepted (.discard then_ false))
    | some false => return some m.promptClosed
    | .none => return some { m with prompt := some (.discard then_ true) }
  | _ => return .none

/-- Load external `.gid` library documents from file paths (resolving relative
paths against `baseDir`) and merge their cell definitions into one `Library`. -/
def loadLibraries (files : Files) (baseDir : String) (paths : List String) : IO Library := do
  let mut acc : Library := []
  for p in paths do
    let resolved := if p.startsWith "/" || baseDir.isEmpty then p else baseDir ++ p
    match ← files.read resolved with
    | .ok text =>
      match ← GidText.parse text with
      | .ok d => acc := Library.merge (Library.ofDocument d) acc
      | .error e => IO.eprintln s!"library {resolved}: {e}"
    | .error e => IO.eprintln s!"library {resolved}: {e}"
  return acc

/-- The edits from outside, for a model: ids topped up, what was copied put
on the clipboard, a paste asked for read from it, the platform asked what
a prompt asks, a file written if a save was asked, one read if it was asked
to be opened, and evaluations run if the document changed. A file that
can't be written, read or made sense of leaves the document as it is, and
the window says why. -/
unsafe def edits (rt : Run.Runtime) (memo : Memo) (functions : Functions) (files : Files)
    (dialogs : Dialogs) (clipboard : Clipboard) (m : Model) : IO (List Model.Edit) := do
  let mut m' := m.taken
  let mut changed := false
  if m.ids.length < 32 then
    let more ← (List.range 64).mapM fun _ => CellId.new
    m' := { m' with ids := m'.ids ++ more }
    changed := true
  if let some text := m.copied then
    clipboard.set text
    m' := { m' with copied := none }
    changed := true
  if m.pasteAsked && m.prompt.isSome then
    -- A paste asked while a path is being typed goes into the path.
    m' := Model.promptTyped { m' with pasteAsked := false } (← clipboard.get)
    changed := true
  else if m.pasteAsked then
    let text ← clipboard.get
    let clip ←
      if text.trimAscii.startsWith "{" then
        match ← GidText.parse text with
        | .ok d => pure (some d)
        | .error _ => pure none
      else pure none
    m' := { (Model.pasted { m' with pasteAsked := false } text clip).caretIn with reveal := true }
    changed := true
  if let some answered ← asked dialogs m' then
    m' := answered
    changed := true
  if let some path := m'.saveAsked then
    match ← files.write path (GidText.write m.doc m.library) with
    | .ok () => m' := { m' with dirty := false, file := some path, prompt := none }
    | .error e => m' := { m' with prompt := some (.path true (.of path) (some e)) }
    m' := { m' with saveAsked := none }
    changed := true
  if let some path := m'.openAsked then
    let read ← match ← files.read path with
      | .ok text => GidText.parse text
      | .error e => pure (.error e)
    match read with
    | .ok doc => m' := { m'.opened doc (some path) with prompt := none }
    | .error e => m' := { m' with prompt := some (.path false (.of path) (some e)) }
    m' := { m' with openAsked := none }
    changed := true
  if m'.stale then
    let (layouts, projErrs) ← project rt functions m'
    let results ← evaluate rt memo m'
    -- What Lean gave goes in as changes, where it's not what's there.
    if results != m'.results then m' := m'.change (.results results)
    if layouts != m'.layouts.val then m' := m'.change (.layouts ⟨layouts⟩)
    if projErrs != m'.projectionErrors.val then m' := m'.change (.projectionErrors ⟨projErrs⟩)
    m' := { m' with stale := false }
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

/-- The result of one background evaluation and projection pass. -/
structure EvalOutput where
  results : List (Value × Outcome)
  layouts : List (Value × Value × Value)
  projErrs : List (CellId × String)

/-- Single-worker background evaluator state, touched only on the UI thread. -/
structure AsyncEval where
  task : IO.Ref (Option (Task (Except IO.Error EvalOutput)))
  queued : IO.Ref (Option Model)

def AsyncEval.new : IO AsyncEval := do
  return ⟨← IO.mkRef none, ← IO.mkRef none⟩

def AsyncEval.busy (a : AsyncEval) : IO Bool := do
  return (← a.task.get).isSome || (← a.queued.get).isSome

/-- Interactive outside edits: ids, clipboard, dialogs and file I/O run
synchronously; Skinny evaluations and function projections run on a
background task and land as ordinary model edits when finished. -/
unsafe def editsAsync (rt : Run.Runtime) (memo : Memo) (functions : Functions) (async : AsyncEval)
    (files : Files) (dialogs : Dialogs) (clipboard : Clipboard) (m : Model) : IO (List Model.Edit) := do
  let mut m' := m.taken
  let mut changed := false
  if m.ids.length < 32 then
    let more ← (List.range 64).mapM fun _ => CellId.new
    m' := { m' with ids := m'.ids ++ more }
    changed := true
  if let some text := m.copied then
    clipboard.set text
    m' := { m' with copied := none }
    changed := true
  if m.pasteAsked && m.prompt.isSome then
    m' := Model.promptTyped { m' with pasteAsked := false } (← clipboard.get)
    changed := true
  else if m.pasteAsked then
    let text ← clipboard.get
    let clip ←
      if text.trimAscii.startsWith "{" then
        match ← GidText.parse text with
        | .ok d => pure (some d)
        | .error _ => pure none
      else pure none
    m' := { (Model.pasted { m' with pasteAsked := false } text clip).caretIn with reveal := true }
    changed := true
  if let some answered ← asked dialogs m' then
    m' := answered
    changed := true
  if let some path := m'.saveAsked then
    match ← files.write path (GidText.write m.doc m.library) with
    | .ok () => m' := { m' with dirty := false, file := some path, prompt := none }
    | .error e => m' := { m' with prompt := some (.path true (.of path) (some e)) }
    m' := { m' with saveAsked := none }
    changed := true
  if let some path := m'.openAsked then
    let read ← match ← files.read path with
      | .ok text => GidText.parse text
      | .error e => pure (.error e)
    match read with
    | .ok doc => m' := { m'.opened doc (some path) with prompt := none }
    | .error e => m' := { m' with prompt := some (.path false (.of path) (some e)) }
    m' := { m' with openAsked := none }
    changed := true
  -- Harvest any finished background evaluation before launching the next.
  if let some t ← async.task.get then
    if ← IO.hasFinished t then
      async.task.set none
      match t.get with
      | .ok out =>
        if out.results != m'.results then
          m' := m'.change (.results out.results)
          changed := true
        if out.layouts != m'.layouts.val then
          m' := m'.change (.layouts ⟨out.layouts⟩)
          changed := true
        if out.projErrs != m'.projectionErrors.val then
          m' := m'.change (.projectionErrors ⟨out.projErrs⟩)
          changed := true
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
