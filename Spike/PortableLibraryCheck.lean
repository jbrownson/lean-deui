import Progred.PortableLibrary
import Progred.Model
import Progred.GraphClosure

/-! Actual local authored marked source exported through ordinary GID,
strict bounded intake and independently checked closure. No host attach,
native imported lowering, source-only runtime or fixture-only editor. -/

namespace Spike.PortableLibraryCheck

open Progred

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def requireResult {α : Type} (r : Except String α) : IO α :=
  match r with
  | .ok value => pure value
  | .error reason => throw (IO.userError reason)

private def requireSome {α : Type} (x : Option α) (message : String) : IO α :=
  match x with
  | some value => pure value
  | none => throw (IO.userError message)

private def rejectedFor {α : Type} (r : Except String α) (phrase : String) : Bool :=
  match r with
  | .ok _ => false
  | .error reason => reason.contains phrase

private def sameDocument (a b : Document) : Bool :=
  a.root == b.root && a.cells.toList == b.cells.toList

private def envelopeChecks : IO Unit := do
  let tooManyBytes := ByteArray.mk (Array.replicate (PortableIntake.maxFileBytes+1) 0)
  check (rejectedFor (PortableIntake.load tooManyBytes) "byte bound")
    "Oversized file bytes must fail before UTF-8 or token parsing"
  check (rejectedFor (PortableIntake.load (ByteArray.mk #[0xff])) "UTF-8")
    "Invalid UTF-8 must fail before token parsing"
  let n := PortableIntake.maxDepth+1
  let deep := String.ofList (List.replicate n '[' ++ List.replicate n ']')
  check (rejectedFor (PortableIntake.load deep.toUTF8) "depth")
    "Deep lexically shaped content is refused before GID tree parsing"
  let tokens := String.ofList (List.replicate (PortableIntake.maxTokens+1) ',')
  check (rejectedFor (PortableIntake.load tokens.toUTF8) "token bound")
    "Token fanout is refused before materializing the token list"
  let word := String.ofList (List.replicate (PortableIntake.maxAtomChars+1) 'a')
  check (rejectedFor (PortableIntake.load word.toUTF8) "raw token length")
    "Whole raw atom cap must precede bare-word payload allocation"
  let blob := "0x" ++ String.ofList (List.replicate (2*PortableIntake.maxPayloadBytes+2) 'a')
  check (rejectedFor (PortableIntake.load blob.toUTF8) "raw token length")
    "Oversized raw hex blob must fail before allocating its decoded payload"
  let name := String.ofList (List.replicate (PortableIntake.maxNameBytes+1) 'a')
  check (rejectedFor (PortableIntake.load name.toUTF8) "payload bound")
    "Lexed name payload is bounded separately before GID tree parsing"
  let wide := String.ofList ('"' :: List.replicate (PortableIntake.maxPayloadBytes/2+1) 'é' ++ ['"'])
  check (rejectedFor (PortableIntake.load wide.toUTF8) "payload bound")
    "Decoded text is limited by UTF-8 bytes, not merely its character count"
  check (rejectedFor (PortableIntake.load "{]".toUTF8) "mismatched")
    "Mismatched delimiter preflight refusal"
  let badEscape := String.ofList ['"', '\\', 'q', '"']
  check (rejectedFor (PortableIntake.load badEscape.toUTF8) "escape")
    "Invalid quoted escape is refused before lexer payload allocation"
  let unbound := "{ \"binders\": {}, \"cells\": {}, \"root\": orphan, }"
  check (!(PortableIntake.load unbound.toUTF8).isOk)
    "Bounded GID must never mint fresh identities for unbound names"

  let sample : Document := {root := some (Value.text (String.ofList ['{','[',']','}','"', '\\', '\n','é']))}
  let exact ← requireResult (PortableIntake.load (GidText.writeCompactIds sample).toUTF8)
  check (sameDocument exact.document sample)
    "Quoted delimiter/escape/non-ASCII ordinary GID remains exact through preflight"
  let manyCells : Std.ExtTreeMap CellId Value :=
    (List.range (PortableIntake.maxCells+1)).foldl
      (fun cells i => cells.insert ⟨0xffffffffffffffff,UInt64.ofNat i⟩ (.u64 0)) {}
  let many : Document := {cells := manyCells}
  check (rejectedFor (PortableOwnership.checkRawDocument many) "cell bound")
    "Materialized raw source cap precedes closure traversal"
  IO.println "Portable phase 4A file envelope: byte/token/depth/atom/blob/name/UTF-8/cell/identity bounds and ordinary quoted GID parity passed"

unsafe def checkActual (doc : Document) (lib : Library) (kind fn : CellId)
    (base : TreePath) (left right expectedLeft expectedRight : Value) : IO Unit := do
  envelopeChecks
  check (PortableLibrary.sourcePath "stop.portable.gid" &&
    !PortableLibrary.sourcePath "stop.library.gid")
    "Portable source path is distinct from ordinary static library path"
  let exported ← requireResult (PortableLibrary.exportChecked doc lib kind)
  let accepted ← requireResult (PortableLibrary.validateBytes exported.text.toUTF8)
  let raw ← requireResult (PortableOwnership.certifyDescriptor exported.document)
  let parsed ← requireResult (GidText.load [] exported.text)
  let exactClosure := (Model.reach doc [kind]).toList
  let source := raw.source
  check (exported.document.root == some (PortableOwnership.descriptor kind) &&
    accepted.kind == kind && accepted.cells == exactClosure &&
    raw.kind == kind && raw.cells == exactClosure &&
    source.root.isNone && source.cells.toList == exactClosure &&
    sameDocument parsed exported.document &&
    exported.document.cells.toList == exactClosure &&
    doc.definition? fn == source.definition? fn)
    "Actual authored graph export is exact ordinary descriptor, selected source closure and stable cell IDs"
  let batch ← requireResult (accepted.evaluateBatch [left,right])
  check (batch.values == [expectedLeft,expectedRight])
    "Strict imported file Plan agrees on actual independent records without invoking native lowering"
  let measured ← requireResult (PortableIntake.load exported.text.toUTF8)
  IO.println s!"Portable phase 4A actual descriptor: {measured.bytes} bytes, {measured.tokens} tokens, {measured.cells} cells; exact authored closure and independent portable record outputs passed"

  check (rejectedFor (PortableLibrary.validateBytes (exported.text ++ "\n").toUTF8) "canonical")
    "Noncanonical spelling is not direct attachment authority"
  let namedText := GidText.write exported.document Builtin.library
  let draft ← requireResult (PortableLibrary.loadSourceDraft namedText.toUTF8)
  check (sameDocument draft exported.document)
    "Bounded known source envelope permits ordinary source authoring draft without granting attachment"
  check (rejectedFor (LibraryAttach.validate exported.document) "portable library")
    "Explicit static route cannot flatten the portable descriptor even when renamed"

  let ids ← [0,1,2].mapM fun _ => CellId.new
  let [other,borrowed,peer] := ids | throw (IO.userError "Fresh descriptor test IDs")
  check (ids.eraseDups == ids && ids.all (fun id => (doc.definition? id).isNone &&
    !(Builtin.library.any (·.1 == id)))) "Fresh descriptor negative-test identities"
  let ownedKind ← requireSome (exported.document.definition? kind) "Actual marked kind missing"
  let fnSource ← requireSome (exported.document.definition? fn) "Actual function missing"
  let root ← requireSome exported.document.root "Descriptor root missing"
  let unknownRoot ← requireSome (root.set [.key Kinds.projectionProfile] (.text "unknown"))
    "Unknown descriptor version fixture"
  let nestedRoot ← requireSome (root.set [.key Kinds.staticLibraries] (Value.listOf [.text "nested.gid"]))
    "Nested dependency descriptor fixture"
  check (!(PortableLibrary.validateDocument {exported.document with root := some unknownRoot}).isOk &&
    !(PortableLibrary.validateDocument {exported.document with root := some nestedRoot}).isOk &&
    !(PortableLibrary.validateDocument {exported.document with root := some (PortableOwnership.descriptor other)}).isOk)
    "Unknown profile, nested dependency and wrong selected root all refuse exact descriptor"
  let plain ← requireSome (ownedKind.without [.key Kinds.projectionProfile]) "Unmarked kind fixture"
  let plainFile := {exported.document with cells := exported.document.cells.insert kind plain}
  check (!(PortableLibrary.validateDocument plainFile).isOk &&
    rejectedFor (LibraryAttach.validate plainFile) "portable library")
    "Descriptor itself never grants static or bounded permission without actual marked source"

  let dormant := Value.ofKind Kinds.evaluation [(Kinds.expression,.u64 999)]
  let extra := {exported.document with cells := exported.document.cells.insert other dormant}
  check (rejectedFor (PortableLibrary.validateDocument extra) "complete reachable closure")
    "Unrelated executable cell is not silently included in a portable attachment"
  let nestedFn ← requireSome (fnSource.set [.key Kinds.offers] (PortableOwnership.descriptor kind))
    "Nested descriptor helper fixture"
  check (rejectedFor (PortableLibrary.validateDocument
      {exported.document with cells := exported.document.cells.insert fn nestedFn}) "Nested portable")
    "Nested descriptor inside otherwise-unused source metadata cannot escape strict validation"
  let multi := {exported.document with cells := exported.document.cells.insert peer ownedKind}
  check (!(PortableLibrary.validateDocument multi).isOk)
    "One selected descriptor cannot grant a second marked definition"
  let builtin := {exported.document with cells := exported.document.cells.insert Kinds.name (.u64 7)}
  check (rejectedFor (PortableLibrary.validateDocument builtin) "collides with a builtin")
    "Imported exact source cannot shadow a registered builtin"
  let borrowedFn ← requireSome (fnSource.set [.key Kinds.body] (.cell borrowed))
    "Ambient source fixture"
  let borrowedDoc := {doc with cells := doc.cells.insert fn borrowedFn}
  check (!(PortableLibrary.exportChecked borrowedDoc ((borrowed,.u64 17)::lib) kind).isOk &&
    !(PortableLibrary.validateDocument {exported.document with cells := exported.document.cells.insert fn borrowedFn}).isOk)
    "No ambient or unresolved source helper is borrowed into export/attachment"

  let wrongFn ← requireSome (fnSource.set base (.text "five")) "Wrong typed actual primitive fixture"
  let wrong := {exported.document with cells := exported.document.cells.insert fn wrongFn}
  let wrongRaw ← requireResult (PortableOwnership.certifyDescriptor wrong)
  let wrongDraft ← requireResult (PortableLibrary.loadSourceDraft (GidText.writeCompactIds wrong).toUTF8)
  check (wrongRaw.kind == kind && sameDocument wrongDraft wrong &&
    !(PortableLibrary.validateDocument wrong).isOk &&
    !(PortableLibrary.validateBytes (GidText.writeCompactIds wrong).toUTF8).isOk)
    "Raw exact ownership is not typed attachment: wrong typed real helper is only a source draft"
  let invalidFn ← requireSome (fnSource.set [.key Kinds.body] dormant)
    "Unsupported actual owned evaluation fixture"
  let invalid := {exported.document with cells := exported.document.cells.insert fn invalidFn}
  check (!(PortableLibrary.validateDocument invalid).isOk)
    "Unsupported owned evaluation is not accepted as a bounded library"

  let consumerCollision : Document := {cells := ({} : Std.ExtTreeMap CellId Value).insert kind (.u64 99)}
  let unrelated : Document := {cells := ({} : Std.ExtTreeMap CellId Value).insert other (.text "Stop")}
  check (!(LibraryAttach.disjoint consumerCollision [] accepted.cells).isOk &&
    (LibraryAttach.disjoint unrelated [] accepted.cells).isOk)
    "Consumer collisions use exact CellId, not the spelling of a source name"
  IO.println "Portable phase 4A strict descriptor negatives: canonical format, static/unknown/nested/extra/multiple/builtin/borrowed source, wrong type/draft, collision refusal passed"

end Spike.PortableLibraryCheck
