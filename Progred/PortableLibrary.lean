import Progred.PortableIntake
import Progred.PortableProjection
import Progred.LibraryAttach

/-! Portable v1 descriptor, exact bounded export, and strict typed intake.
A descriptor is an ordinary canonical GID of one marked kind's existing
reachable source graph. The owned capsule certifies its raw exact source;
the separate typed check authorizes only bounded evaluation. Nothing in
this module attaches a file to an editor or enables the native compiler. -/

namespace Progred.PortableLibrary

open Progred

/-- Explicit bounded source-file policy, not an editor launch mode. -/
def sourcePath (path : String) : Bool := PortableOwnership.isPortablePath path

/-- Known descriptor envelope for an inert source authoring draft.
The caller must ensure no automatic native jobs for this source document.
An incomplete typed body may remain editable, but strict attachment
below refuses it. No dependency file is followed here. -/
def loadSourceDraft (bytes : ByteArray) : Except String Document := do
  let loaded ← PortableIntake.load bytes
  let seed ← PortableOwnership.descriptorSeed loaded.document
  let _ ← PortableOwnership.checkRawDocument loaded.document
  let some definition := loaded.document.definition? seed |
    throw "Portable source descriptor root is not a local definition"
  unless definition.kind? == some Kinds.def_ do
    throw "Portable source descriptor root is not an actual local kind"
  return loaded.document

/-- Save an authoring draft without granting attachment permission.
The raw whole document is capped before serializing, and the resulting
canonical bytes cross the same bounded parser again. Typed-invalid drafts
can be repaired and saved; strict attachment still refuses them. -/
def draftPayload (d : Document) : Except String String := do
  let _ ← PortableOwnership.descriptorSeed d
  let _ ← PortableOwnership.checkRawDocument d
  let text := GidText.writeCompactIds d
  let decoded ← loadSourceDraft text.toUTF8
  unless decoded.root == d.root && decoded.cells.toList == d.cells.toList do
    throw "Portable source draft roundtrip changed the graph"
  return text

/-- Only checked file intake constructs this stronger typed wrapper.
The host later stores its immutable raw source and re-decodes at each
bounded pass; there is no native evaluator permission in either value. -/
structure Validated where
  private mk ::
  private owned : PortableOwnership.OwnedLibrary
  private plan : PortableProjection.Plan

def Validated.source (v : Validated) : PortableOwnership.OwnedLibrary := v.owned

def Validated.kind (v : Validated) : CellId := v.owned.kind

def Validated.cells (v : Validated) : Library := v.owned.cells

def Validated.evaluateBatch (v : Validated) (records : List Value) :
    Except String PortableProjection.BatchResult :=
  v.plan.evaluateBatch records

/-- Strict ordinary graph source/closure and actual supported type check.
This direct graph entry is also useful for local export. Whole-file byte
intake is the separate validateBytes entry below. -/
def validateDocument (d : Document) : Except String Validated := do
  if LeanData.compilerGraphMarked d then
    throw "An authoritative Lean source is not a portable library descriptor"
  let owned ← PortableOwnership.certifyDescriptor d
  let plan ← PortableProjection.decodeProjection owned.source owned.kind
  return ⟨owned,plan⟩

/-- Actual portable attachment intake must use this exact bounded byte
path. Require the existing canonical stable-ID writer; normalize
source authoring drafts explicitly by saving them, not during attach. -/
def validateBytes (bytes : ByteArray) : Except String Validated := do
  let loaded ← PortableIntake.load bytes
  let accepted ← validateDocument loaded.document
  unless loaded.text == GidText.writeCompactIds loaded.document do
    throw "Portable library must have canonical explicit stable GID identities; open and save its source first"
  return accepted

/-- Export the bounded exact reachable source of one real local marked
kind. Nothing from the caller's ambient library is borrowed. No static
or ordinary native compiler fallback if the graph fails either check. -/
def exportDocument (doc : Document) (lib : Library) (kind : CellId) : Except String Document := do
  if LeanData.compilerGraphMarked doc then
    throw "Authoritative Lean source is not a portable projection library"
  let scope := PortableOwnership.classify doc lib
  if let some reason := scope.problem then throw reason
  let some source := scope.snapshot? kind |
    throw "Choose an actual local kind with the bounded projection profile"
  if let some reason := source.problem then throw reason
  let candidate := {source.source with root := some (PortableOwnership.descriptor kind)}
  let accepted ← validateDocument candidate
  LibraryAttach.disjoint {} lib accepted.cells
  return candidate

/-- An accepted export carries the actual exact canonical ordinary GID
writer relation, not just a shape or a hash. -/
structure Exported where
  private mk ::
  document : Document
  text : String
  private canonical : text = GidText.writeCompactIds document

theorem Exported.roundtrip (e : Exported) (others : List (String × CellId)) :
    GidText.load others e.text = .ok e.document := by
  rw [e.canonical]
  exact GidText.load_writeCompactIds e.document others

/-- Check our own generated bytes at the same bounded intake boundary
before offering them for exclusive file publication. -/
def exportChecked (doc : Document) (lib : Library) (kind : CellId) : Except String Exported := do
  let candidate ← exportDocument doc lib kind
  let text := GidText.writeCompactIds candidate
  let accepted ← validateBytes text.toUTF8
  unless accepted.cells == Library.ofDocument candidate && accepted.kind == kind do
    throw "Portable export identity or closure roundtrip mismatch"
  return ⟨candidate,text,rfl⟩

def exportPayload (doc : Document) (lib : Library) (kind : CellId) : Except String String :=
  (exportChecked doc lib kind).map (·.text)

end Progred.PortableLibrary
