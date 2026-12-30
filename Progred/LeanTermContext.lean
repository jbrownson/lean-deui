import Progred.LeanAuthoritative
import Progred.CheckReport
import Lean.Server.InfoUtils
import Lean.Server.References

/-! Inspect an exact, original scalar token's actual compiler term information.
No evaluated program, guessed type, generated span or persisted FVarId. -/
open Lean Lean.Elab Progred
open Progred.LeanSyntax Progred.LeanCompile Progred.LeanAuthoritative
namespace Progred.LeanTermContext

private structure Region where
  index : Nat
  start : Nat
  stop : Nat
  spelling : String

private def region (doc : Document) (m : DecodedModule) (r : TermRequest) : Except String Region := do
  let plan ← sourcePlan doc
  let some index := plan.activeEntries.tail.findIdx? (· == r.owner) | throw "Inactive source command"
  unless plan.activeEntries.tail.length == m.commands.size do throw "Command order mismatch"
  unless (← activeEditableAnchors doc).contains r.anchor do throw "Inactive scalar anchor"
  let chunks ← collectChunks (← blockPieceValue (← defnOf doc r.owner))
  let [chunk] := chunks.filter (·.anchor == r.anchor) | throw "Ambiguous scalar anchor"
  let [(start,_)] := m.decoded.anchors.filter (fun e => e.2 == r.anchor) | throw "Ambiguous source position"
  let stop := start + chunk.raw.length
  unless start < stop && stop ≤ m.decoded.source.utf8ByteSize &&
      (m.decoded.source.toUTF8.extract start stop).data.toList == chunk.raw do throw "Source bytes mismatch"
  let some spelling := String.fromUTF8? ⟨chunk.raw.toArray⟩ | throw "Invalid source spelling"
  return ⟨index,start,stop,spelling⟩

private def exactRange (r : Region) (stx : Syntax) : Bool :=
  (stx.getHeadInfo matches .original ..) &&
    (stx.getRange? (canonicalOnly := true)).any (fun p => p.start.byteIdx == r.start && p.stop.byteIdx == r.stop)

private partial def originals (r : Region) (stx : Syntax) : List Syntax :=
  (if exactRange r stx then [stx] else []) ++ stx.getArgs.toList.flatMap (originals r)

private structure Candidate where
  ctx : ContextInfo
  info : TermInfo

private def render (r : Region) (c : Candidate) : IO TermState :=
  c.info.runMetaM c.ctx do
    let type ← Meta.ppExpr (← instantiateMVars (← Meta.inferType c.info.expr))
    let expected ← c.info.expectedType?.mapM (fun t => do Meta.ppExpr (← instantiateMVars t))
    let mut lines := #[]
    let mut count := 0
    for d in c.info.lctx do
      if !d.isImplementationDetail then
        count := count+1
        if lines.size < CheckReport.maxLocals then
          let ty ← Meta.ppExpr (← instantiateMVars d.type)
          lines := lines.push (s!"{d.userName} : {ty}")
    let shorten := fun (s : String) => (s.take CheckReport.maxTermText).toString
    let ty := toString type
    let ex := expected.map toString
    let ls := lines.toList
    return {
      spelling := shorten r.spelling, type := shorten ty, expected := ex.map shorten,
      binder := c.info.isBinder, locals := ls.map shorten, localCount := count,
      truncated := shorten r.spelling != r.spelling || shorten ty != ty ||
        ex.map shorten != ex || ls.map shorten != ls || count > ls.length }

/-- Only a genuine original identifier at a unique exact active source
anchor is a navigation target. Use the actual compiler command index, not
the display label, a preceding byte offset, or a matching spelling. -/
private def definitionAt (doc : Document) (m : DecodedModule) (request : TermRequest)
    (localBinder : Bool) (index : Nat) (stx : Syntax) : Option TermDefinition := do
  let .ident (.original ..) _ _ _ := stx | none
  let range ← stx.getRange? (canonicalOnly := true)
  let .ok plan := sourcePlan doc | none
  let owner ← plan.activeEntries.tail[index]?
  let command ← m.commands[index]?
  guard (!localBinder || owner == request.owner)
  let found := m.decoded.anchors.filterMap fun (position,anchor) => do
    guard (position == range.start.byteIdx && anchor != request.anchor)
    let .ok r := region doc m {request with owner,anchor} | none
    guard (r.index == index && exactRange r stx)
    guard (((originals r command.stx).filter (fun s => stx.eqWithInfo s)).length == 1)
    return (⟨owner,anchor,localBinder⟩ : TermDefinition)
  let [one] := found | none
  return one

private def uniqueDefinition (doc : Document) (m : DecodedModule) (request : TermRequest)
    (localBinder : Bool) (observations : Array (Nat × Syntax)) : Option TermDefinition := do
  guard (!observations.isEmpty && observations.size ≤ 32)
  let targets : List TermDefinition ← observations.toList.mapM fun (index,stx) =>
    definitionAt doc m request localBinder index stx
  let [only] := targets.eraseDups | none
  return only

/-- Lean's own reference equivalence accounts for signature/body binder
aliases and FVarAliasInfo. Unlike findModuleRefs, retain every binder
observation: never let the server's first-definition map choose a target.
The selected command's tree was already visited within the inspection
budget. Neither a transient FVarId nor an alias is persisted in the graph. -/
private def localDefinition (doc : Document) (m : DecodedModule) (request : TermRequest)
    (r : Region) (trees : Array InfoTree) (id : Lean.Lsp.RefIdent)
    (actual : List Syntax) : Option TermDefinition := do
  let refs := Server.findReferences (FileMap.ofString m.decoded.source) trees
  let refs := Server.combineIdents trees (refs.filter (fun ref =>
    ref.ci.fileMap.source == m.decoded.source))
  let uses := refs.filter fun ref =>
    !ref.isBinder && exactRange r ref.stx &&
      (actual.filter (fun s => ref.stx.eqWithInfo s)).length == 1 &&
      Server.identOf ref.ci ref.info == some (id,false)
  let [resolved] := (uses.toList.map (·.ident)).eraseDups | none
  let .fvar moduleName _ := resolved | none
  guard (moduleName == m.moduleName.toString)
  let definitions := refs.filter fun ref => ref.isBinder && ref.ident == resolved
  uniqueDefinition doc m request true (definitions.map fun ref => (r.index,ref.stx))

/-- A same-module constant is selected by exact semantic identity. Scan
only the actual compiled info trees (with a work limit), not dependency
files or exported source, and reject multiple distinct binder locations. -/
private def constantDefinition (doc : Document) (m : DecodedModule) (compiled : Compilation)
    (request : TermRequest) (id : Lean.Lsp.RefIdent) : IO (Option TermDefinition) := do
  let count ← IO.mkRef (0 : Nat)
  let exhausted ← IO.mkRef false
  let definitions : IO.Ref (Array (Nat × Syntax)) ← IO.mkRef #[]
  for index in [:compiled.commandTrees.size] do
    for tree in compiled.commandTrees[index]! do
      tree.visitM' (preNode := fun ctx info _ => do
        let n ← count.get
        if n ≥ 100000 then
          exhausted.set true
          return false
        count.set (n+1)
        if let .ofTermInfo ti := info then
          if ti.isBinder && Server.identOf ctx info == some (id,true) &&
              ctx.fileMap.source == m.decoded.source &&
              (ti.stx.getHeadInfo matches .original ..) then
            let kept ← definitions.get
            if kept.size ≥ 32 then exhausted.set true
            else definitions.set (kept.push (index,ti.stx))
        return true)
  if ← exhausted.get then return none
  return uniqueDefinition doc m request false (← definitions.get)

private def resolvedDefinition (doc : Document) (m : DecodedModule) (compiled : Compilation)
    (request : TermRequest) (r : Region) (trees : Array InfoTree) (actual : List Syntax)
    (cs : Array Candidate) : IO (Option TermDefinition) := do
  -- Only an original identifier use with one agreed compiler identity is
  -- linkable. Numeric terms, binders, different interpretations and
  -- generated/unavailable references still have their existing context.
  let some first := cs[0]? | return none
  let some (id,false) := Server.identOf first.ctx (.ofTermInfo first.info) | return none
  unless cs.all (fun c =>
      (c.info.stx matches .ident (.original ..) _ _ _) &&
      Server.identOf c.ctx (.ofTermInfo c.info) == some (id,false)) do return none
  match id with
  | .fvar moduleName _ =>
    if moduleName == m.moduleName.toString then
      return localDefinition doc m request r trees id actual
    else return none
  | .const moduleName _ =>
    if moduleName == m.moduleName.toString then constantDefinition doc m compiled request id
    else pure none

/-- Only unique genuine pre-expansion source syntax matches qualify. A
duplicate InfoTree observation is accepted only when the complete bounded
display agrees; disagreement, missing context or traversal exhaustion is
reported as unavailable, not chosen arbitrarily. -/
def inspect (doc : Document) (m : DecodedModule) (compiled : Compilation)
    (request : TermRequest) : IO TermInspection := do
  let base : TermInspection := {request}
  let unavailable := fun problem => {base with problem := some problem}
  unless !compiled.messages.hasErrors do return unavailable "Check must succeed first."
  let .ok r := region doc m request | return unavailable "Selected source token has no exact active compiler occurrence."
  let some command := m.commands[r.index]? | return unavailable "Selected compiler command unavailable."
  let some trees := compiled.commandTrees[r.index]? | return unavailable "Selected compiler information unavailable."
  let actual := originals r command.stx
  let count ← IO.mkRef 0
  let candidates : IO.Ref (Array Candidate) ← IO.mkRef #[]
  let exhausted ← IO.mkRef false
  for tree in trees do
    tree.visitM' (preNode := fun ctx info _ => do
      let n ← count.get
      if n ≥ 20000 then
        exhausted.set true
        return false
      count.set (n+1)
      if let .ofTermInfo ti := info then
        if ctx.fileMap.source == m.decoded.source && exactRange r ti.stx &&
            (actual.filter (fun s => ti.stx.eqWithInfo s)).length == 1 then
          let a ← candidates.get
          if a.size ≥ 16 then exhausted.set true
          else candidates.set (a.push ⟨ctx,ti⟩)
      return true)
  if ← exhausted.get then return unavailable "Selected term exceeded the bounded compiler inspection budget."
  let cs ← candidates.get
  if cs.isEmpty then return unavailable "No genuine term information at this exact source token."
  let mut rendered := #[]
  for c in cs do
    try rendered := rendered.push (← render r c)
    catch _ => return unavailable "Exact term context could not be rendered."
  let first := rendered[0]!
  unless rendered.all (· == first) && (rendered.size == 1 || !first.truncated) do
    return unavailable "Multiple elaborated interpretations of this source token."
  let definition ← try resolvedDefinition doc m compiled request r trees actual cs
    catch _ => pure none
  return {base with state := some first,definition}

end Progred.LeanTermContext
