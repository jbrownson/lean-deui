import Progred.LibraryAttach
import Progred.PortableProjection
import Progred.PortableLibrary
import Progred.NativeField
import Progred.IdealField
import Progred.IdealTimelineRender
import Progred.StockRender
import Progred.StockTimeline
import Progred.StockOrbitSurface
import Progred.IdealOrbitSurface
import Progred.LeanData
import Progred.Window
import Progred.Completion
import Progred.Protocol
import Progred.SavedOpen
import Progred.ExampleSources
import Progred.Evaluation
import Std.Sync.Mutex
import Progred.AsyncWake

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

/-- One exact preflight per actual evaluation/projection effect. Before
any native conversion, discover evaluation owners and reject an observed
inline marker or failed source classification for the entire pass. -/
private structure Preflight where
  scope : PortableOwnership.Scope
  expressions : List Value
  problem : Option String
  sourceOnly : Bool
  hasAttached : Bool

private def prepare (m : Model) : Preflight :=
  let bindings := m.documentSources.reverse.filterMap (·.portable)
  let scope := PortableOwnership.classifyWithSources m.doc m.library bindings
  if m.sourceOnly then ⟨scope,[],none,true,!bindings.isEmpty⟩
  else match scope.guardedExpressions with
  | .ok expressions => ⟨scope,expressions,none,false,!bindings.isEmpty⟩
  | .error e => ⟨scope,[],some e,false,!bindings.isEmpty⟩

/-- What each evaluation in the document gives. -/
private unsafe def evaluatePrepared (rt : Run.Runtime) (memo : Memo) (m : Model)
    (p : Preflight) : IO (List (Value × Outcome)) := do
  let mut known ← memo.get
  let mut count := 0
  let mut results := #[]
  for e in p.expressions do
    match Skinny.convertWithScope p.scope e with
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

unsafe def evaluate (rt : Run.Runtime) (memo : Memo) (m : Model) : IO (List (Value × Outcome)) :=
  evaluatePrepared rt memo m (prepare m)

/-- Every record of a kind in a value, after those found. -/
partial def recordsOf (k : CellId) (found : Array Value) : Value → Array Value
  | .cell _ | .blob _ => found
  | .list items => items.foldl (fun found _ v => recordsOf k found v) found
  | v@(.record fields) =>
    let found := if v.kind? == some k && !found.contains v then found.push v else found
    fields.foldl (fun found _ w => recordsOf k found w) found

/-- A projection function needs the record. A drawing layer is an ordinary
closed Lean expression, independent of the other layers and the record. -/
inductive Job where
  | function (kind : CellId) (source expression : Value)
  | layer (kind : CellId) (request : LayerRequest)
  | portable (kind : CellId)
  | portableFailure (kind : CellId) (message : String)

def Job.deferred : Job → Bool
  | .function _ source _ => source.kind? == some Kinds.async
  | .layer _ job => job.deferred
  | .portable .. | .portableFailure .. => false

/-- Even a valid-looking static alias must not schedule an ordinary layer
from portable-owned graph cells. Ordinary semantic references deeper in
an expression cross the common Skinny lookup guard. -/
private def nativeOwnerAllowed (p : Preflight) (kind : CellId) : Bool :=
  if p.sourceOnly || p.problem.isSome then false
  else if !p.scope.hasProfiles then true
  else
    !p.scope.owns kind &&
    match p.scope.document.lookup? p.scope.library kind with
    | none => true
    | some d => (PortableOwnership.profile? d).isNone &&
      match d.field? Kinds.projection with
      | some (.cell id) => !p.scope.owns id
      | _ => true

/-- Read the layout without running the program. A projection that is a
function can itself be wrapped in async. -/
private def jobsPrepared (m : Model) (p : Preflight) : List Job := Id.run do
  let mut work : Array Job := #[]
  if p.sourceOnly then return []
  if let some e := p.problem then
    let marks := (m.doc.cells.toList ++ m.extraLib.val).filterMap fun (id,v) =>
      if (PortableOwnership.profile? v).isSome then some id else none
    return (if marks.isEmpty then [Kinds.def_] else marks.eraseDups).map (fun k => .portableFailure k e)
  for (kind, d) in m.doc.cells.toList ++ m.extraLib.val do
    unless d.kind? == some Kinds.def_ do continue
    unless m.doc.lookup? m.library kind == some d do continue
    if (PortableOwnership.profile? d).isSome then
      work := work.push (.portable kind)
      continue
    unless nativeOwnerAllowed p kind do continue
    let some projection := d.field? Kinds.projection | continue
    let source := match projection with
      | .cell x => (m.doc.lookup? m.library x).getD projection
      | _ => projection
    if let some node := Node.readProjection source then
      for job in node.requests.eraseDups do
        work := work.push (.layer kind job)
    else
      let expression := if source.kind? == some Kinds.async then
          (source.field? Kinds.expression).getD source else projection
      work := work.push (.function kind source expression)
  return work.toList

def jobs (m : Model) : List Job := jobsPrepared m (prepare m)

abbrev LayerAnswer := Except (List Run.Problem) (List Graphic)

/-- Exact semantic inputs to the indexed base preview. Full graph bytes and
all setup Float bit patterns are compared, not a hash, rounded parameter,
or cell identity. The numerical preview cache is outside the pure graph. -/
structure MachiningKey where
  graph : String
  setupBits : Array UInt64
  faceNumber : Nat
  deriving DecidableEq

def MachiningKey.ofRequest (r : Prelude.MachiningPreviewRequest) : MachiningKey :=
  let s := r.setup
  ⟨Symbolic.exportExpr r.field.expression,
    #[s.stockSize.toBits, s.radius.toBits, s.stepover.toBits, s.stepdown.toBits,
      s.floor.toBits, s.allowance.toBits, s.clearance.toBits], r.faceNumber⟩

/-- A typed graph allows exact per-column specialization on a memo miss.
The drawing and sampled envelope remain common with the generic reference
preview; no machining validation or G-code is recovered from graphics. -/
def machiningGraphics (r : Prelude.MachiningPreviewRequest) : LayerAnswer :=
  match (Prelude.machiningPreviewSymbolic r).mapM Graphic.read with
  | some gs => .ok gs
  | none => .error [⟨0, "Expected a list of drawing shapes"⟩]

structure MachiningMemo where
  entries : List (MachiningKey × List Graphic) := []
  hits : Nat := 0
  misses : Nat := 0

/-- Two entries, most recent first, enough for the ordinary one-step undo.
Do not retain unbounded user graphs or a malformed drawing. All comparisons
are full exact keys; this does not alter the prior syntax-answer cache. -/
private def MachiningMemo.askWith (m : MachiningMemo) (request : Prelude.MachiningPreviewRequest)
    (render : Prelude.MachiningPreviewRequest → LayerAnswer) :
    LayerAnswer × MachiningMemo := Id.run do
  let key := MachiningKey.ofRequest request
  if key.graph.length <= 262144 then
    if let some (_, gs) := m.entries.find? (fun e => decide (e.1 = key)) then
      let rest := m.entries.filter (fun e => decide (e.1 ≠ key))
      return (.ok gs, {m with entries := ((key,gs) :: rest).take 2, hits := m.hits+1})
  let answer := render request
  let entries := match answer with
    | .ok gs => if key.graph.length <= 262144 then
        ((key,gs) :: m.entries.filter (fun e => decide (e.1 ≠ key))).take 2
      else m.entries
    | .error _ => m.entries
  return (answer, {m with entries, misses := m.misses+1})

def MachiningMemo.ask (m : MachiningMemo) (request : Prelude.MachiningPreviewRequest) :
    LayerAnswer × MachiningMemo :=
  m.askWith request machiningGraphics

/-- Only the pure scalar callback differs. The existing checked trace,
grid, plan and graphics functions are the actual consumer. Review and
export continue to call the independent original pure functions. -/
private def machiningWithField (r : Prelude.MachiningPreviewRequest) (f : CAD.Field) :
    LayerAnswer :=
  let s := r.setup
  let values := Prelude.machiningPreview f s.stockSize s.radius s.stepover
    s.stepdown s.floor s.allowance s.clearance r.faceNumber
  match values.mapM Graphic.read with
  | some gs => .ok gs
  | none => .error [⟨0, "Expected a list of drawing shapes"⟩]

/-- Native preview effect. On a genuine miss, prepare a bounded immutable
scalar tape, or retain the original exact frozen-column reference. On a hit
never compile a field. Canceled work returns neither an answer nor a memo. -/
def MachiningMemo.askNative (m : MachiningMemo) (request : Prelude.MachiningPreviewRequest)
    (isCurrent : IO Bool) : IO (Option (LayerAnswer × MachiningMemo)) := do
  if !(← isCurrent) then return none
  let key := MachiningKey.ofRequest request
  let hit := key.graph.length <= 262144 &&
    m.entries.any (fun e => decide (e.1 = key))
  let field ← if hit then pure none else NativeExactField.prepare request.field
  if !(← isCurrent) then return none
  let pair := m.askWith request (fun r =>
    match field with
    | some f => machiningWithField r f
    | none => machiningGraphics r)
  if !(← isCurrent) then return none
  return some pair

/-- Exact immutable uncut stock grid key. The FIELD1 serialization includes
all operator identities, ordered DAG edges, Float literal bits and root. The
format uses ASCII, so length is also the byte count. No hash-only key. -/
structure StockBaseKey where
  graph : String
  sizeBits : UInt64
  n : Nat
  deriving DecidableEq

def StockBaseKey.of (f : Symbolic.Field) (size : Float) (n : Nat) : StockBaseKey :=
  ⟨Symbolic.exportExpr f.expression,size.toBits,n⟩

/-- Complete input to the *sampled-display* illumination kernel.
Every request first stamps its current authored radius and path rows; the
resulting immutable grid is the entire spatial input to SymmetricStock.field.
Represent every height bit and missing sample exactly, not a hash, a graph
identity, a rounded dimension, or a prior depth/color. Equal sampled grids
from distinct paths legitimately have equal previews at this resolution.
The camera, lattice interpolation and light coefficients are fixed by code. -/
structure StockLightKey where
  sizeBits : UInt64
  n : Nat
  resolution : Nat
  heights : Array (Option UInt64)
  deriving DecidableEq

def StockLightKey.of (size : Float) (n resolution : Nat)
    (grid : Array (Option Float)) : StockLightKey :=
  ⟨size.toBits,n,resolution,grid.map (Option.map Float.toBits)⟩

/-- Exact owner of independent row summaries. Material, image resolution
and completed time are not geometry inputs; shape, lattice, and radius are.
Two complete indexes are retained, with bounded event/key counts. -/
structure StockTimelineKey where
  base : StockBaseKey
  radiusBits : UInt64
  rows : Array (Array UInt64)
  deriving DecidableEq

structure ViewQuery where
  key : ViewKey
  completed : Option Nat
  playing : Bool
  initialFrame : Bool := true
  interactiveDraft : Bool := false
  camera : OrbitAngles := .home
  orbiting : Bool := false
  reviewPath : List Nat := []
  reviewRevision : Nat := 0
  deriving DecidableEq

/-- Plain pointer input on the model drawing owns a view-local orbit; the
same authored expression may appear more than once under the same view key.
Keep the raster's true dimensions and do not make it an authored path. -/
def orbitGraphics (v : ViewQuery) (gs : List Graphic) : List Graphic :=
  if !gs.any (· matches .raster ..) then gs else
    gs.map (fun g => match g with
      | .raster .. => g.withLink (.orbitControl v.key v.camera)
      | _ => g) ++ [.label (210*16) (345*16) "Drag · double-click reset" 11 0xd4e6f0]

def nativeOrbitGraphics (q : ViewQuery) (gs : List Graphic) : List Graphic :=
  if System.Platform.isEmscripten then gs else orbitGraphics q gs

structure StockBaseMemo where
  entries : List (StockBaseKey × Array (Option Float)) := []
  hits : Nat := 0
  misses : Nat := 0
  lightEntries : List (StockLightKey × Array (Option StockRender.Lighting)) := []
  lightHits : Nat := 0
  lightMisses : Nat := 0
  timelines : List (StockTimelineKey × StockTimeline.Index) := []
  timelineHits : Nat := 0
  timelineMisses : Nat := 0
  reusedRows : Nat := 0
  timelineFallbacks : Nat := 0
  timelineBaseNs : Nat := 0
  timelinePrefixNs : Nat := 0
  timelineRasterNs : Nat := 0
  orbit : OrbitSurface.Memo := {}

/-- Four bounded entries: two sizes and the two original sampling lattices.
Invalid sampling domains do not create entries; large graphs are sampled
without retention. Only the immutable base array is shared. -/
def StockBaseMemo.base (m : StockBaseMemo) (f : Symbolic.Field) (size : Float)
    (n : Nat) : Array (Option Float) × StockBaseMemo := Id.run do
  if !CAD.stockBaseValid size n then return (#[],m)
  let key := StockBaseKey.of f size n
  let retain := decide (key.graph.length ≤ 262144)
  if retain then
    if let some (_, grid) := m.entries.find? (fun e => decide (e.1 = key)) then
      let rest := m.entries.filter (fun e => decide (e.1 ≠ key))
      return (grid,{m with entries := ((key,grid) :: rest).take 4, hits := m.hits+1})
  let grid := StockRender.baseFrozen f size n
  let entries := if retain then ((key,grid) :: m.entries).take 4 else m.entries
  return (grid,{m with entries, misses := m.misses+1})

/-- A path error, malformed rows, invalid dimensions or pixel resolution,
and the six-face empty-path fallback retain the original drawing without
invoking or mutating the base memo. This is not machine validation. -/
def stockCacheable (r : Prelude.StockPreviewRequest) : Bool :=
  if !CAD.stockGridValid r.size r.radius r.view.gridSize then false
  else
    match r.paths with
    | .error _ => false
    | .ok rows =>
      match CAD.checkedRows rows with
      | .error _ => false
      | .ok _ =>
        match r.view with
        | .passes => true
        | .sixFace resolution | .timeline resolution => !rows.isEmpty && resolution != 0 && decide (resolution ≤ 512)

def stockGraphics (r : Prelude.StockPreviewRequest)
    (base : Option (Array (Option Float)) := none) : LayerAnswer :=
  match (Prelude.stockPreviewValues r base).mapM Graphic.read with
  | some gs => .ok gs
  | none => .error [⟨0, "Expected a list of drawing shapes"⟩]

/-- Two bounded illumination entries. Only a complete valid sampled
    geometry key can hit; material is deliberately not a light input.
    Each entry contains at most 64² exact height words and 512² samples,
    no authored path graph or per-segment raster copies. -/
private def StockBaseMemo.light (m : StockBaseMemo) (size : Float) (n resolution : Nat)
    (cut : Array (Option Float)) : Array (Option StockRender.Lighting) × StockBaseMemo :=
  if n != 64 || cut.size != n*n || resolution == 0 || resolution > 512 ||
      !CAD.stockBaseValid size n then (#[],m)
  else
    let key := StockLightKey.of size n resolution cut
    if let some (_,samples) := m.lightEntries.find? (fun e => decide (e.1 = key)) then
      let rest := m.lightEntries.filter (fun e => decide (e.1 ≠ key))
      (samples,{m with lightEntries := ((key,samples)::rest).take 2, lightHits := m.lightHits+1})
    else
      let stock := StockRender.PackedStock.of (CAD.symmetricStockFromGrid size n cut)
      let samples := StockRender.lightGrid stock.field size resolution
      if samples.size != resolution*resolution then (#[],m)
      else (samples,{m with lightEntries := ((key,samples)::m.lightEntries).take 2, lightMisses := m.lightMisses+1})

/-- Exact prepared stamping for current radius and rows on every request.
Retained illumination is only the color-independent part of the existing
sampled six-face display; all actual cutter/review/export paths are unchanged.
Path errors and the legacy empty/invalid fallback use the original reference. -/
def StockBaseMemo.ask (m : StockBaseMemo) (r : Prelude.StockPreviewRequest) :
    LayerAnswer × StockBaseMemo :=
  if !stockCacheable r then (stockGraphics r,m)
  else
    match r.paths with
    | .error _ => (stockGraphics r,m)
    | .ok rows =>
      let n := r.view.gridSize
      let (grid,next) := m.base r.field r.size n
      let cut := StockRender.stampPrepared grid r.size r.radius rows n
      if cut.size != n*n then (stockGraphics r,m)
      else
        match r.view with
        | .passes =>
          let values := Prelude.knurlPreviewWithGrid r.size r.material r.paths (fun _ => cut)
          let answer : LayerAnswer := match values.mapM Graphic.read with
            | some gs => .ok gs
            | none => .error [⟨0, "Expected a list of drawing shapes"⟩]
          (answer,next)
        | .sixFace resolution | .timeline resolution =>
          let (samples,lit) := next.light r.size n resolution cut
          let pixels := StockRender.recolor samples r.material
          if pixels.size != resolution*resolution then (stockGraphics r (some grid),next)
          else
            match Prelude.compactRaster 0 0 360 360 resolution resolution (StockRender.rgba pixels) with
            | some image => (.ok [image],lit)
            | none => (stockGraphics r (some grid),next)

private def StockBaseMemo.prefix (m : StockBaseMemo) (r : Prelude.StockPreviewRequest)
    (rows : List CAD.Row) (base : Array (Option Float)) (completed : Nat) (live : IO Bool) :
    IO (Option (Array (Option Float) × StockBaseMemo)) := do
  let n := r.view.gridSize
  let key : StockTimelineKey := ⟨StockBaseKey.of r.field r.size n,r.radius.toBits,
    rows.toArray.map StockTimeline.rowKey⟩
  if let some (_,index) := m.timelines.find? (fun p => decide (p.1 = key)) then
    let rest := m.timelines.filter (fun p => decide (p.1 ≠ key))
    return some (index.prefix completed,{m with
      timelines := ((key,index)::rest).take 2
      timelineHits := m.timelineHits+1})
  else
    let compatible := m.timelines.find? fun p =>
      decide (p.1.base = key.base) && p.1.radiusBits == key.radiusBits
    let prior := compatible.map (·.2.rows) |>.getD #[]
    let result ← if key.base.graph.length > 262144 then pure none
      else StockTimeline.compileCancellable base r.size r.radius rows n prior live
    if !(← live) then return none
    match result with
    | none => return some (StockTimeline.direct base r.size r.radius rows n completed,
        {m with timelineFallbacks := m.timelineFallbacks+1})
    | some index =>
      return some (index.prefix completed,{m with
        timelines := ((key,index)::m.timelines).take 2
        timelineMisses := m.timelineMisses+1, reusedRows := m.reusedRows+index.retainedRows})

/-- Ordinary sampled six-face view uses the same exact native tiles when
its authored image is large. The original synchronous light memo remains
the pure reference; neither path changes the 64-square geometry grid. -/
def StockBaseMemo.askSharp (m : StockBaseMemo) (r : Prelude.StockPreviewRequest)
    (resolution : Nat) (p : NativeField.Progress) (requestedResolution : Nat := resolution) : IO (Option (LayerAnswer × StockBaseMemo)) := do
  if !stockCacheable r then return some (stockGraphics r,m)
  let .ok rows := r.paths | return some (stockGraphics r,m)
  let n := r.view.gridSize
  let (base,next) := m.base r.field r.size n
  if !(← p.isCurrent) then return none
  let cut := StockRender.stampPrepared base r.size r.radius rows n
  if cut.size != n*n then return some (stockGraphics r,m)
  let stock := StockRender.PackedStock.of (CAD.symmetricStockFromGrid r.size n cut)
  let publish := fun count total bytes => do
    if let some image := Prelude.compactRaster 0 0 360 360 resolution resolution bytes then
      p.publish count total [image,NativeField.qualityBadge requestedResolution resolution (some count)]
  let some bytes ← StockTimeline.progressive stock r.material resolution p.isCurrent publish | return none
  let some image := Prelude.compactRaster 0 0 360 360 resolution resolution bytes
    | return some (stockGraphics r,m)
  return some (.ok [image,NativeField.qualityBadge requestedResolution resolution],next)

/-- Draw the control as part of the authored layer, not as a globally
selected mode or a toolbar belonging to a specific document. The hit area
is an ordinary linked graphic, with a view action rather than graph path. -/
def timelineControls (q : ViewQuery) (completed total : Nat)
    (description : String := "Sampled symmetric stock · not machine time")
    (draft : Bool := false) (range : Option ReviewTree.Span := none) : List Graphic :=
  let first := (range.map (·.first)).getD 0
  let last := (range.map (·.endExclusive)).getD total
  let seekAction := range.map (fun _ => ViewAction.seekRange first last q.reviewRevision) |>.getD .seek
  let playAction := range.map (fun _ => ViewAction.playRange first last q.reviewRevision) |>.getD .play
  let left : Nat := 8*16
  let width : Nat := 344*16
  let fill := width*(completed-first)/max 1 (last-first)
  let marker := left+fill
  [.label (8*16) (375*16) s!"Completed segments  {completed} / {total}" 12 0x37495d,
    .rect (left : Int) (383*16) width (16*16) (4*16) 0xdde5eb none
      (if last > first then some (.viewControl q.key seekAction total completed) else none),
    .rect (left : Int) (389*16) fill (4*16) (2*16) 0x517fa8,
    .circle (marker : Int) (391*16) (6*16) 0x386d92,
    .rect (8*16) (402*16) (54*16) (16*16) (4*16) 0x29374a none
      (if last > first then some (.viewControl q.key playAction total completed) else none),
    .label (16*16) (414*16) (if q.playing then "Pause" else "Play") 11 0xd7e4f2,
    .label (72*16) (414*16) description 11 0x637082,
    .label (8*16) (433*16) (if draft then "Release or pause for detail · Left/Right step · Home/End"
      else "Click track · Left/Right step · Home/End · Enter play/pause") 10 0x637082]

/-- Navigate authored groups without restarting stock. Each action refers to the
actual absolute span and the document revision that produced it. -/
private def groupScope (q : ViewQuery) (root : ReviewTree.SpanTree) :
    List Nat × ReviewTree.SpanTree :=
  match root.at? q.reviewPath with
  | some node => if node.span.count > 0 then (q.reviewPath,node) else ([],root)
  | none => ([],root)

def groupedTimelineControls (q : ViewQuery) (completed total : Nat)
    (spans : Option ReviewTree.SpanTree) (draft : Bool := false)
    (producers : List (List Nat × Location) := []) : List Graphic :=
  let description := "Ideal swept volume · not machine time"
  match spans with
  | none => timelineControls q completed total description draft
  | some root =>
    let (path,node) := groupScope q root
    let range := if path.isEmpty then none else some node.span
    let button := fun (y : Nat) (target : List Nat) (entry : ReviewTree.SpanTree) (markerText : String) =>
      let span := entry.span
      let link : Option LinkTarget := if span.count > 0 then
        some (.viewControl q.key (.focusGroup target span.first span.endExclusive q.reviewRevision) total completed)
        else none
      [Graphic.rect (8*16) ((y*16 : Nat) : Int) (344*16) (19*16) (3*16) 0xe6edf2 none link,
        Graphic.label (14*16) ((y+13)*16) s!"{markerText}{entry.label}" 11 0x29374a,
        Graphic.label (250*16) ((y+13)*16) s!"{span.first}–{span.endExclusive}" 10 0x637082] ++
      ((producers.lookup target).map fun source =>
        [Graphic.rect (330*16) ((y*16 : Nat) : Int) (22*16) (19*16) (3*16) 0xd5e2ed none
          (some (.producer source q.reviewRevision)),
         Graphic.label (336*16) ((y+13)*16) "↗" 11 0x29374a]).getD []
    let parent := if path.isEmpty then [] else
      let target := path.take (path.length-1)
      button 459 target ((root.at? target).getD root) "↑ "
    let children := node.children.zipIdx.flatMap fun (entry,i) =>
      button (481+20*i) (path++[i]) entry "› "
    timelineControls q completed total description draft range ++
      [Graphic.label (8*16) (451*16) s!"Review · {node.label} · {completed-node.span.first}/{node.span.count} local" 11 0x37495d]
      ++ parent ++ children

private def stockShapes (q : ViewQuery) (completed total resolution : Nat)
    (bytes : ByteArray) : List Graphic :=
  match Prelude.compactRaster 0 0 360 360 resolution resolution bytes with
  | some image => image :: timelineControls q completed total
  | none => []

/-- Complete selected-prefix grid once, then publish independently computed
rows of the final-resolution raster. No preview pixels or low-resolution
samples are discarded. Each tile is a cancellation boundary. If native
tiles are unsupported, the original exact Lean lighting kernel draws the
same selected grid. Native dimensions, tile count and storage are bounded. -/
def StockBaseMemo.askTimeline (m : StockBaseMemo) (r : Prelude.StockPreviewRequest)
    (q : ViewQuery) (resolution : Nat) (progress : Option NativeField.Progress)
    (requestedResolution : Nat := resolution) :
    IO (Option (LayerAnswer × StockBaseMemo)) := do
  if !stockCacheable r then return some (stockGraphics r,m)
  let .ok rows := r.paths | return some (stockGraphics r,m)
  let total := (CAD.pathSegments rows).length
  let completed := min total (q.completed.getD total)
  let live := (progress.map (·.isCurrent)).getD (pure true)
  if !(← live) then return none
  let n := r.view.gridSize
  let t ← IO.monoNanosNow
  let (base,next) := m.base r.field r.size n
  if base.size != n*n then return some (.error [⟨0,"Invalid sampled stock base"⟩],next)
  if !(← live) then return none
  let baseNs := (← IO.monoNanosNow)-t
  let t ← IO.monoNanosNow
  let some (cut,next) ← next.prefix r rows base completed live | return none
  if !(← live) then return none
  if cut.size != n*n then return some (.error [⟨0,"Invalid sampled stock prefix"⟩],next)
  let prefixNs := (← IO.monoNanosNow)-t
  let t ← IO.monoNanosNow
  let stock := StockRender.PackedStock.of (CAD.symmetricStockFromGrid r.size n cut)
  if !System.Platform.isEmscripten && q.orbiting then
    let some (surface,orbit) ← StockOrbitSurface.ask next.orbit stock live | return none
    let some draft ← NativeField.orbitDraftField (fun _ => pure stock.field)
      r.size r.material resolution q.camera surface live | return none
    let gs := orbitGraphics q (draft ++ timelineControls q completed total)
    let rasterNs := (← IO.monoNanosNow)-t
    return some (.ok gs,{next with orbit := orbit, timelineBaseNs := baseNs, timelinePrefixNs := prefixNs, timelineRasterNs := rasterNs})
  let publish := fun count totalPixels interim => do
    if let some p := progress then
      if ← live then
        if let some image := Prelude.compactRaster 0 0 360 360 resolution resolution interim then
          let controls := if q.initialFrame then
            [.label (8*16) (375*16) s!"Completed segments  {completed} / {total}" 12 0x37495d]
          else timelineControls q completed total
          let quality := NativeField.qualityBadge requestedResolution resolution (some count)
          p.publish count totalPixels (nativeOrbitGraphics q (image::controls ++ [quality]))
  let some finalBytes ← StockTimeline.progressive stock r.material resolution live publish (OrbitCamera.of q.camera) | return none
  if !(← live) then return none
  let gs := stockShapes q completed total resolution finalBytes ++
    [NativeField.qualityBadge requestedResolution resolution]
  if gs.isEmpty then return some (.error [⟨0,"Invalid sampled stock raster"⟩],next)
  let rasterNs := (← IO.monoNanosNow)-t
  return some (.ok (nativeOrbitGraphics q gs),{next with
    timelineBaseNs := baseNs, timelinePrefixNs := prefixNs, timelineRasterNs := rasterNs})

/-- A previous interactive answer may be kept across a pure camera gesture
only when the entire evaluation request AND view query match. This is not a
syntax-only answer and it cannot substitute for the orbiting layer. -/
structure ViewAnswerKey where
  request : Evaluation.Request
  view : ViewQuery
  deriving DecidableEq

def ViewAnswerKey.of (r : Evaluation.Request) (v : ViewQuery) : ViewAnswerKey :=
  ⟨r,{v with initialFrame := false}⟩

/-- Only links in the scoped review protocol encode a document revision.
Ordinary analytic and flat timeline answers have no such dependency. -/
def revisionScopedAnswer : LayerAnswer → Bool
  | .ok gs => gs.any fun g => g.linkOf.any fun
      | .viewControl _ (.focusGroup ..) .. | .viewControl _ (.seekRange ..) ..
      | .viewControl _ (.playRange ..) .. | .producer .. => true
      | _ => false
  | .error _ => false

/-- A grouped link must never be recycled with an obsolete revision.
All other view identity, exact term, camera and cursor remain part of the
same key; unrelated authored edits do not invalidate ordinary view answers. -/
def ViewAnswerKey.compatible (cached requested : ViewAnswerKey) (answer : LayerAnswer) : Bool :=
  let requested := if revisionScopedAnswer answer then requested else
    {requested with view := {requested.view with reviewRevision := cached.view.reviewRevision}}
  decide (cached = requested)

/-- Raw answers for the preceding pass, each under the exact commands and
term that produced it. The additional bounded memos belong to the session's
outside evaluator; nothing is persisted. -/
structure Projections where
  functions : Evaluation.Answers (Except (List Run.Problem) (Value → Value)) := []
  layers : Evaluation.Answers LayerAnswer := []
  machining : MachiningMemo := {}
  stock : StockBaseMemo := {}
  analytic : NativeField.AnalyticLightMemo := {}
  orbitSurface : OrbitSurface.Memo := {}
  analyticRequests : Evaluation.Answers Prelude.AnalyticFieldRequest := []
  viewAnswers : List (ViewAnswerKey × LayerAnswer) := []
  /-- Cumulative exact ordinary-view hits across unrelated graph revisions. -/
  viewRevisionHits : Nat := 0
  timelineRequests : Evaluation.Answers Prelude.StockPreviewRequest := []
  idealTimeline : IdealTimeline.Memo := {}
  idealOrbit : IdealOrbitSurface.Memo := {}
  -- A typed request and its validated world sweep rows have identical
  -- request ownership. Neither camera nor cursor changes rebuild them.
  idealTimelineRequests : Evaluation.Answers (Prelude.IdealTimelineRequest × CamReview.Prepared) := []
  idealWorldHits : Nat := 0
  idealPrepareNs : Nat := 0
  idealSceneNs : Nat := 0
  idealProxyNs : Nat := 0
  idealDrawNs : Nat := 0

/-- Decode once, on the worker. A malformed result fails just this layer.
An optional absent result is cancellation, never a cacheable failure. -/
unsafe def runLayerMaybeProgress (rt : Run.Runtime) (cache : IO.Ref Projections)
    (q : Evaluation.Request) (progress : Option NativeField.Progress)
    (generationLock : Option (Std.Mutex Nat) := none) (view : Option ViewQuery := none) :
    IO (Option LayerAnswer) := do
  let type := Lean.mkConst ``Prelude.LayerOutput
  let known ← cache.get
  let knownIdeal := if view.isSome then known.idealTimelineRequests.find? (fun e => decide (e.1 = q))
    else none
  let typed ← match known.timelineRequests.find? (fun e => decide (e.1 = q)), view with
    | some (_,r), some _ => pure (.ok (.stock r))
    | _,_ =>
      match knownIdeal,view with
      | some (_,(r,_)),some _ => pure (.ok (.idealTimeline r))
      | _,_ =>
        match known.analyticRequests.find? (fun e => decide (e.1 = q)),view with
        | some (_,r),some _ => pure (.ok (.analytic r))
        | _,_ => rt.typed Prelude.LayerOutput type q.commands q.term
  match typed with
  | .error ps => return some (.error ps)
  | .ok (.graphics values) =>
    if let some graphics := values.mapM Graphic.read then return some (.ok graphics)
    return some (.error [⟨0, "Expected a list of drawing shapes"⟩])
  | .ok (.compact graphics) => return some (.ok graphics)
  | .ok (.analytic request) =>
    let current ← cache.get
    let nativeView := if System.Platform.isEmscripten then none else view
    let live := (progress.map (·.isCurrent)).getD (pure true)
    let camera := (nativeView.map (·.camera)).getD .home
    let decorate := fun gs => (nativeView.map fun v => orbitGraphics v gs).getD gs
    let p := progress.map fun p =>
      {p with publish := fun count total gs => p.publish count total (decorate gs)}
    let retainProxy := nativeView.isSome && request.resolution ≥ 8 && request.resolution ≤ 1024
    let prepareSurface := fun (_ : Unit) =>
      if retainProxy then current.orbitSurface.ask request.field request.size live
      else pure (some (none,current.orbitSurface))
    let rendered ← if nativeView.any (·.orbiting) then do
        let some (surface,next) ← prepareSurface () | return none
        let some gs ← NativeField.orbitDraft request camera surface live | return none
        pure (some (gs,current.analytic,next))
      else do
        let some (gs,next) ← NativeField.fulfillOrbitCached request current.analytic p camera | return none
        -- Warm the view-independent proxy once the ordinary exact stages have
        -- been computed; neither the first partial nor a later angle requires
        -- a fresh grid. This remains bounded and cancellation-sensitive.
        let some (_,surfaceMemo) ← prepareSurface () | return none
        pure (some (gs,next,surfaceMemo))
    let some (gs,next,surfaceMemo) := rendered | return none
    let install := fun old : Projections =>
      let saved := if nativeView.isSome then ((q,request)::old.analyticRequests.filter
        (fun p => decide (p.1 ≠ q))).take 2 else old.analyticRequests
      {old with analytic := next, orbitSurface := surfaceMemo, analyticRequests := saved}
    -- The same generation mutex protects the proxy, retained light samples
    -- and typed request. No native work runs under this mutex.
    match progress,generationLock with
    | some p,some active =>
      let installed ← active.atomically do
        if (← get) != p.generation then return false
        cache.modify install
        return true
      if !installed then return none
    | _,_ =>
      if !(← live) then return none
      cache.modify install
    return some (.ok (decorate gs))
  | .ok (.idealTimeline authored) =>
    let request := {authored with resolution := NativeField.presentationResolution authored.resolution}
    let live := (progress.map (·.isCurrent)).getD (pure true)
    if !(← live) then return none
    let prepareClock ← IO.monoNanosNow
    let prepared ← match knownIdeal with
      | some (_,( _,prepared)) => pure prepared
      | none => match IdealTimeline.prepareReview request with
        | .ok prepared => pure prepared
        | .error e => return some (.ok (IdealField.invalid e))
    let world := prepared.world
    let prepareNs := (← IO.monoNanosNow)-prepareClock
    let worldHit := if knownIdeal.isSome then 1 else 0
    let total := world.sweeps.length
    let completed := min total (view.bind (·.completed) |>.getD total)
    let completed := match view,prepared.spans with
      | some v,some root =>
        let span := (groupScope v root).2.span
        span.clamp completed
      | _,_ => completed
    let nativeView := if System.Platform.isEmscripten then none else view
    let camera := (nativeView.map (·.camera)).getD .home
    let decorate := fun gs => (nativeView.map fun v => orbitGraphics v gs).getD gs
    let save := fun old : Projections =>
      if view.isSome then ((q,(authored,prepared))::old.idealTimelineRequests.filter
        (fun p => decide (p.1 ≠ q))).take 2 else old.idealTimelineRequests
    if let some v := nativeView.filter (·.orbiting) then
      let sceneClock ← IO.monoNanosNow
      let key := IdealTimeline.Key.of request world camera
      let scene : Except String IdealTimeline.Scene := match known.idealTimeline.entry with
        | some e =>
          if e.key.sameGeometry key then .ok e.scene
          else IdealTimeline.compile world.rows e.scene.rows
        | none => IdealTimeline.compile world.rows
      let .ok scene := scene | return some (.ok (IdealField.invalid "Invalid world swept volume"))
      let sceneNs := (← IO.monoNanosNow)-sceneClock
      let clock ← IO.monoNanosNow
      let some (surface,next) ← IdealOrbitSurface.ask known.idealOrbit request world scene completed live | return none
      let proxyNs := (← IO.monoNanosNow)-clock
      let clock ← IO.monoNanosNow
      let some draft ← NativeField.orbitDraftField (fun _ => IdealOrbitSurface.field request scene completed)
        request.size request.material request.resolution camera surface live | return none
      let drawNs := (← IO.monoNanosNow)-clock
      let install := fun old : Projections => {old with
        idealOrbit := next
        idealTimelineRequests := save old
        idealWorldHits := old.idealWorldHits+worldHit
        idealPrepareNs := prepareNs
        idealSceneNs := sceneNs
        idealProxyNs := proxyNs
        idealDrawNs := drawNs}
      match progress,generationLock with
      | some p,some active =>
        let installed ← active.atomically do
          if (← get) != p.generation then return false
          cache.modify install
          return true
        if !installed then return none
      | _,_ =>
        if !(← live) then return none
        cache.modify install
      return some (.ok (decorate (draft ++ groupedTimelineControls v completed total prepared.spans false prepared.producers)))
    let partialFrame := fun count all bytes => do
      if let some p := progress then
        if ← live then
          if let some image := Prelude.compactRaster 0 0 360 360 request.resolution request.resolution bytes then
            let controls := match view with
              | some q => if !q.initialFrame then groupedTimelineControls q completed total prepared.spans true prepared.producers
                else [.label (8*16) (375*16) s!"Completed segments  {completed} / {total}" 12 0x37495d]
              | none => []
            p.publish count all (decorate (image::controls ++ [
              NativeField.qualityBadge authored.resolution request.resolution (some count)]))
    let some result ← IdealTimeline.render known.idealTimeline request world (some completed)
        live partialFrame ((view.map (·.interactiveDraft)).getD false && request.resolution > 160) true camera | return none
    let .ok rendered := result | return some (.ok (IdealField.invalid "Invalid ideal timeline raster"))
    let some image := Prelude.compactRaster 0 0 360 360 request.resolution request.resolution rendered.bytes
      | return some (.ok (IdealField.invalid "Invalid ideal timeline raster"))
    let controls := (view.map fun v => groupedTimelineControls v rendered.completed rendered.total
      prepared.spans (!rendered.complete) prepared.producers).getD []
    let install := fun old : Projections =>
      {old with
        idealTimeline := rendered.memo
        idealTimelineRequests := save old
        idealWorldHits := old.idealWorldHits+worldHit
        idealPrepareNs := prepareNs}
    match progress,generationLock with
    | some p,some active =>
      let installed ← active.atomically do
        if (← get) != p.generation then return false
        cache.modify install
        return true
      if !installed then return none
    | _,_ =>
      if !(← live) then return none
      cache.modify install
    let quality := if rendered.complete then NativeField.qualityText authored.resolution request.resolution
      else s!"Draft · {Nat.sqrt rendered.samples}² of {request.resolution}²"
    return some (.ok (decorate (image::controls ++ [.label (8*16) (17*16) quality 11 0xd4e6f0])))
  | .ok (.idealSweep authored) =>
    let request := {authored with resolution := NativeField.presentationResolution authored.resolution}
    match progress with
    | none => return some (.ok (← IdealField.fulfill request))
    | some p => return (← IdealField.fulfillProgressive request p authored.resolution).map Except.ok
  | .ok (.machining request) =>
    let current ← cache.get
    let isCurrent := (progress.map (·.isCurrent)).getD (pure true)
    let some (answer,next) ← current.machining.askNative request isCurrent | return none
    -- As for analytic, cover the interval from the last poll to memo
    -- installation. Numeric work never holds the generation mutex.
    match progress,generationLock with
    | some p,some active =>
      let installed ← active.atomically do
        if (← get) != p.generation then return false
        cache.modify fun old => {old with machining := next}
        return true
      if !installed then return none
    | _,_ =>
      if !(← isCurrent) then return none
      cache.modify fun old => {old with machining := next}
    return some answer
  | .ok (.stock authored) =>
    let request := {authored with view := match authored.view with
      | .passes => .passes
      | .sixFace res => .sixFace (NativeField.presentationResolution res)
      | .timeline res => .timeline (NativeField.presentationResolution res)}
    let live := (progress.map (·.isCurrent)).getD (pure true)
    if !(← live) then return none
    let current ← cache.get
    let some (answer,next) ← (match request.view,view with
      | .timeline res, some query => do
        let some pair ← current.stock.askTimeline request query res progress (match authored.view with | .timeline n => n | _ => res) | return none
        pure (some pair)
      | .sixFace res,_ => match progress with
        | some p =>
          let requested := match authored.view with | .sixFace n => n | _ => res
          if res ≥ 256 || requested != res then current.stock.askSharp request res p requested
          else pure (some (current.stock.ask request))
        | none => pure (some (current.stock.ask request))
      | _,_ => pure (some (current.stock.ask request))) | return none
    let install := fun old : Projections =>
      let saved := if request.view matches .timeline _ then
          if view.isSome then ((q,authored)::old.timelineRequests.filter
            (fun p => decide (p.1 ≠ q))).take 2 else old.timelineRequests
        else old.timelineRequests
      {old with stock := next, timelineRequests := saved}
    match progress,generationLock with
    | some p,some active =>
      let installed ← active.atomically do
        if (← get) != p.generation then return false
        cache.modify install
        return true
      if !installed then return none
    | _,_ =>
      if !(← live) then return none
      cache.modify install
    return some answer

unsafe def runLayerCached (rt : Run.Runtime) (cache : IO.Ref Projections)
    (q : Evaluation.Request) : IO LayerAnswer := do
  let some answer ← runLayerMaybeProgress rt cache q none
    | throw (IO.userError "Non-progressive layer was cancelled")
  return answer

/-- Standalone callers still get exactly the same drawing, without sharing
a session's memo. -/
unsafe def runLayer (rt : Run.Runtime) (q : Evaluation.Request) : IO LayerAnswer := do
  runLayerCached rt (← IO.mkRef {}) q

/-- Run one projection pass. The first group can be published before any
deferred work starts. Both groups use the same answers and pruning rule. -/
structure PassProgress where
  generation : Nat
  active : Std.Mutex Nat
  publish : List ProjectionAnswer → List (CellId × String) → IO Unit

def PassProgress.current (p : PassProgress) : IO Bool := do
  p.active.atomically do return (← get) == p.generation

private def portableSource (doc : Document) (kind : CellId) : Option Value := do
  let d ← doc.definition? kind
  let source ← d.field? Kinds.projection
  return match source with
    | .cell id => (doc.definition? id).getD source
    | _ => source

/-- A single portable batch has one checked source and one bounded ordered
result; no native fallback, no partial record prefix. Host-wide remaining
budgets are carried separately across all marked kinds. -/
private def boundedProjection (m : Model) (p : Preflight) (kind : CellId)
    (recordsWork evalWork : Nat) : List ProjectionAnswer × Nat × Nat := Id.run do
  let failed := fun (message : String) => [ProjectionAnswer.portableFailure kind message m.documentRevision m.reviewRevision]
  if p.sourceOnly then return ([],recordsWork,evalWork)
  if let some e := p.problem then return (failed e,recordsWork,evalWork)
  let some snapshot := p.scope.snapshot? kind |
    return (failed "No exact portable source",recordsWork,evalWork)
  if let some e := snapshot.problem then return (failed e,recordsWork,evalWork)
  let some source := portableSource snapshot.source kind |
    return (failed "Portable projection source is missing",recordsWork,evalWork)
  match p.scope.records kind recordsWork with
  | .error e => return (failed e,0,evalWork)
  | .ok batch =>
    let recordLeft := recordsWork-batch.spent
    let result : Except String PortableProjection.BatchResult := do
      let limits : PortableProjection.Limits := {batchWork := evalWork}
      let plan ← PortableProjection.decodeProjection snapshot.source kind limits
      plan.evaluateBatch batch.records
    match result with
    | .error e => return (failed e,recordLeft,0)
    | .ok accepted =>
      unless accepted.totalWork ≤ evalWork do
        return (failed "Portable pass work budget invariant violated",recordLeft,0)
      unless accepted.values.length == batch.records.length &&
          accepted.values.all (fun v => (Node.read v).isSome) do
        return (failed "Portable projection did not give a layout for each record",recordLeft,0)
      let answers := (batch.records.zip accepted.values).map fun (record,layout) =>
        ProjectionAnswer.portable kind source record layout m.documentRevision m.reviewRevision
      return (answers,recordLeft,evalWork-accepted.totalWork)

private unsafe def projectPrepared (rt : Run.Runtime) (run : Evaluation.Request → IO LayerAnswer)
    (cache : IO.Ref Projections) (m : Model) (p : Preflight) (now later : List Job)
    (publish : List ProjectionAnswer → List (CellId × String) → IO Unit)
    (progress : Option PassProgress) (viewControls : Bool := true) : IO (Option (List ProjectionAnswer × List (CellId × String))) := do
  let known ← cache.get
  let mut functions := known.functions
  let mut layers := known.layers
  let mut functionCount := 0
  let mut layerCount := 0
  let mut viewAnswers : List (ViewAnswerKey × LayerAnswer) := []
  let mut viewRevisionHits := 0
  let mut out : Array ProjectionAnswer := #[]
  let mut errs := #[]
  let mut recordWork := 150000
  let mut evalWork := 300000
  for (immediate, group) in [(true, now), (false, later)] do
    for job in group do
      if let some p := progress then
        if !(← p.current) then return none
      match job with
      | .portable kind =>
        let (answers,recordLeft,evalLeft) := boundedProjection m p kind recordWork evalWork
        recordWork := recordLeft
        evalWork := evalLeft
        out := out ++ answers.toArray
      | .portableFailure kind message =>
        out := out.push (.portableFailure kind message m.documentRevision m.reviewRevision)
      | .layer kind request =>
        unless nativeOwnerAllowed p kind do continue
        match Skinny.layerWithScope p.scope request.expression with
        | .error f => out := out.push (.layer kind request (.failed f.message))
        | .ok (commands, term) =>
          let q : Evaluation.Request := ⟨commands, term⟩
          let key : ViewKey := ⟨kind,request.expression,request.deferred⟩
          let hadReady := m.currentLayouts.val.any fun
            | .layer k job (.ready gs) => k == kind && job == request &&
                gs.any (fun g => g.linkOf.any LinkTarget.viewInteractive)
            | _ => false
          let dragging := m.viewDrag.any (fun d => d.key == key && d.isOrbit)
          let seeking := m.viewDrag.any (fun d => d.key == key && !d.isOrbit)
          let query : ViewQuery := ⟨key,m.viewCursors.lookup key,m.viewPlaying == some key,!hadReady,
            m.viewPlaying == some key || seeking,m.viewCamera key,dragging,m.viewGroupPath key,m.reviewRevision⟩
          let chosen := if viewControls then some query else none
          let viewKey := ViewAnswerKey.of q query
          -- The other exact view queries remain usable while orbiting this
          -- one drawing. Do not repeat a full CAM raster or compile pass.
          let viewHit := if viewControls then
              (known.viewAnswers.find? fun x => x.1.compatible viewKey x.2).filter
                (fun pair => m.viewOrbitChanged.any (· != key) ||
                  (match pair.2 with
                   | .ok gs => gs.any fun g => g.linkOf.any (· matches .orbitControl ..)
                   | .error _ => false))
            else none
          let cached := (layers.find? (fun x => decide (x.1 = q))).map Prod.snd
          if cached.isNone && viewHit.any (fun pair => pair.1.view.reviewRevision != query.reviewRevision) then
            viewRevisionHits := viewRevisionHits+1
          let maybeAnswer : Option LayerAnswer ← match cached.orElse (fun _ => viewHit.map Prod.snd) with
            | some answer => pure (some answer)
            | none => do
              let ctx := if immediate then none else progress.map fun p =>
                let prior := out.toList
                let priorErrors := errs.toList
                (⟨p.generation,p.current,fun count total gs =>
                  p.publish (prior ++ [.layer kind request (.progress p.generation count total gs)]) priorErrors⟩
                  : NativeField.Progress)
              if viewControls || ctx.isSome then
                runLayerMaybeProgress rt cache q ctx (progress.map (·.active)) chosen
              else some <$> run q
          let some answer := maybeAnswer | return none
          let interactive : Bool := match answer with
            | .ok gs => gs.any fun g => g.linkOf.any LinkTarget.viewInteractive
            | _ => false
          -- Interactive output depends on a view query beyond the Lean
          -- expression, so it must never populate the syntax-only answer memo.
          if interactive then
            if viewAnswers.length < 8 then viewAnswers := (viewKey,answer)::viewAnswers
          else
            layers := (q,answer)::layers
            layerCount := layerCount+1
          let result : LayerResult := match answer with
            | .ok gs => .ready gs
            | .error ps => .failed (named m ((ps.head?.map (·.message)).getD "Layer failed"))
          out := out.push (.layer kind request result)
      | .function c source expression =>
        unless nativeOwnerAllowed p c do continue
        match Skinny.functionWithScope p.scope expression with
        | .error f => errs := errs.push (c, f.message)
        | .ok (commands, term) =>
          let (answer, next) ← Evaluation.ask (fun q => rt.function q.commands q.term)
            functions ⟨commands, term⟩
          functions := next
          functionCount := functionCount + 1
          match answer with
          | .error ps =>
            errs := errs.push (c, named m ((ps.head?.map (·.message)).getD "it failed"))
          | .ok f =>
            let records := m.doc.cells.toList.foldl (fun found (_, v) => recordsOf c found v)
              ((m.doc.root.map (recordsOf c #[])).getD #[])
            for v in records do
              out := out.push (.computed source v (f v))
    if immediate && !group.isEmpty then
      publish out.toList errs.toList
  if let some p := progress then
    if !(← p.current) then return none
  cache.modify fun p => {p with
    functions := Evaluation.keep functions functionCount
    layers := Evaluation.keep layers layerCount
    viewAnswers := viewAnswers, viewRevisionHits := p.viewRevisionHits+viewRevisionHits}
  return some (out.toList, errs.toList)

unsafe def projectMaybe (rt : Run.Runtime) (run : Evaluation.Request → IO LayerAnswer)
    (cache : IO.Ref Projections) (m : Model) (now later : List Job)
    (publish : List ProjectionAnswer → List (CellId × String) → IO Unit)
    (progress : Option PassProgress) (viewControls : Bool := true) :
    IO (Option (List ProjectionAnswer × List (CellId × String))) :=
  projectPrepared rt run cache m (prepare m) now later publish progress viewControls

/-- Existing synchronous and standalone callers retain the original final
answer API, with no progressive effect or cancellation. -/
unsafe def project (rt : Run.Runtime) (run : Evaluation.Request → IO LayerAnswer)
    (cache : IO.Ref Projections) (m : Model) (now later : List Job)
    (publish : List ProjectionAnswer → List (CellId × String) → IO Unit) (viewControls : Bool := false) :
    IO (List ProjectionAnswer × List (CellId × String)) := do
  let some result ← projectMaybe rt run cache m now later publish none viewControls
    | throw (IO.userError "Synchronous projection was cancelled")
  return result

/-- A clipboard: the window's, or one that stands in for it. -/
structure Clipboard where
  set : Clip → IO Bool
  get : IO Clip

/-- A clipboard that's only a place in memory, for running with no window. -/
def Clipboard.inMemory : IO Clipboard := do
  let held ← IO.mkRef (Clip.plain "")
  return ⟨fun clip => do held.set clip; return true, held.get⟩

/-- Files, by their paths: the disk's, or ones that stand in for them. What
goes wrong reading or writing one is said, in a line. -/
structure Files where
  read : String → IO (Except String String)
  /-- No implicit unbounded fallback for portable source intake. -/
  readBounded : String → Nat → IO (Except String ByteArray) :=
    fun _ _ => pure (.error "Bounded portable file intake is unavailable in this host")
  write : String → String → IO (Except String Unit)
  /-- Publication may only create a fresh path; no replace race. -/
  create : String → String → IO (Except String Unit)
  /-- Real paths on disk (including aliases/symlinks); virtual fixtures
  may provide their own identity function. -/
  canonical : String → IO (Except String String) :=
    fun path => pure (.ok (System.FilePath.mk path).normalize.toString)

/-- An error, as the line a prompt shows. -/
def problemOf (e : IO.Error) : String := ((toString e).splitOn "\n").headD ""

/-- Write and sync a private sibling, replace the destination, then sync its directory. -/
@[extern "progred_replace_file"]
private opaque replaceFile (path text : @& String) : IO Unit

@[extern "progred_create_file"]
private opaque createFile (path text : @& String) : IO Unit

/-- Check the declared limit before opening, then cap every actual read
at the remaining allowance plus one byte. Metadata is only an early
regular-file/size rejection; growth during reading cannot exceed max+1. -/
def readDiskBounded (path : String) (limit : Nat) : IO (Except String ByteArray) := do
  if limit > PortableIntake.maxFileBytes then return .error "Portable input limit exceeds host cap"
  if path.contains '\x00' then return .error "Portable file path contains NUL"
  try
    let name : System.FilePath := path
    let fileInfo ← name.metadata
    unless fileInfo.type == .file do return .error "Portable source must be a regular file"
    if fileInfo.byteSize.toNat > limit then return .error "Portable library file byte bound exceeded"
    IO.FS.withFile name .read fun handle => do
      let mut acc : ByteArray := ByteArray.empty
      while acc.size ≤ limit do
        if ← IO.checkCanceled then return .error "Portable file read cancelled"
        let count := min 4096 (limit + 1 - acc.size)
        let chunk ← handle.read count.toUSize
        if chunk.isEmpty then return .ok acc
        if chunk.size > count then return .error "Portable file reader exceeded its request"
        acc := acc ++ chunk
      return .error "Portable library file byte bound exceeded"
  catch e => return .error (problemOf e)

def Files.onDisk : Files where
  read path := try return .ok (← IO.FS.readFile path) catch e => return .error (problemOf e)
  readBounded := readDiskBounded
  write path text := try return .ok (← replaceFile path text) catch e => return .error (problemOf e)
  canonical path := try return .ok (← IO.FS.realPath path).toString catch e => return .error (problemOf e)
  create path text := try return .ok (← createFile path text) catch e => return .error (problemOf e)

/-- Files that are only a place in memory, for running with no disk to
write on. One that was never written reads as `else_`, if that's given. -/
def Files.inMemory (else_ : Option String := none) : IO Files := do
  let held : IO.Ref (List (String × String)) ← IO.mkRef []
  return {
    read := fun path => do
      match ((← held.get).lookup path).orElse fun _ => else_ with
      | some text => return .ok text
      | none => return .error s!"no file {path}"
    readBounded := fun path limit => do
      if limit > PortableIntake.maxFileBytes then return .error "Portable input limit exceeds host cap"
      if path.contains '\x00' then return .error "Portable file path contains NUL"
      match ((← held.get).lookup path).orElse fun _ => else_ with
      | some text =>
        if text.utf8ByteSize ≤ limit then return .ok text.toUTF8
        else return .error "Portable library file byte bound exceeded"
      | none => return .error s!"no file {path}"
    write := fun path text => do
      held.modify fun files => (path, text) :: files.filter (·.1 != path)
      return .ok ()
    create := fun path text =>
      held.modifyGet fun files =>
        if (files.lookup path).isSome then (.error "Export destination already exists; choose a new file",files)
        else (.ok (), (path,text)::files) }

/-- The platform's dialogs, or none. `file` asks for a file, to save to or
to open, starting from a folder or file, and says whether it could be
asked; the answer comes later by `answer`: none till there is one, then the
path chosen or none, or why the platform couldn't ask after all. `ask` asks
whether to go on with something, by a button named for it, and waits for
the answer; none if it couldn't be asked. -/
structure Dialogs where
  file : (intent : FileIntent) → (from_ : String) → IO Bool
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
  checks : List (String × ByteArray) := []
  portableProblem : Option String := none

/- Legacy ordinary libraries retain their historical executable data
semantics, but cannot disguise reserved portable schema inside arbitrary
stored records/lists. This check runs on already parsed legacy data;
it is not a bound on the ordinary parser or a native sandbox. -/
mutual
private def legacyPortableValue : Value → Bool
  | .cell _ | .blob _ => false
  | .list xs => legacyPortableItems xs
  | v@(.record fs) =>
    v.kind? == some Kinds.portableLibraryDescriptor || v.kind? == some Kinds.portableLibraryRef ||
    (fs.get? Kinds.portableLibraries).isSome || (fs.get? Kinds.portableLibraryRoot).isSome ||
    (fs.get? Kinds.portableLibraryPath).isSome || (fs.get? Kinds.projectionProfile).isSome ||
    legacyPortableFields fs

private def legacyPortableItems {allows : Position → Prop} : Items allows → Bool
  | .nil => false
  | .cons _ _ v rest => legacyPortableValue v || legacyPortableItems rest

private def legacyPortableFields {allows : CellId → Prop} : Fields allows → Bool
  | .nil => false
  | .cons _ _ v rest => legacyPortableValue v || legacyPortableFields rest
end

/-- Load external `.gid` library documents from file paths (resolving relative
paths against `baseDir`) and merge their cell definitions into one `Library`. -/
def loadLibraries (files : Files) (baseDir : String) (paths : List String) : IO LoadedLibraries := do
  let mut acc : LoadedLibraries := {}
  for p in paths do
    let resolved := if p.startsWith "/" || baseDir.isEmpty then p else baseDir ++ p
    if resolved.contains '\x00' then
      let reason := "Library path contains NUL"
      IO.eprintln reason
      acc := {acc with portableProblem := some reason}
      continue
    let actual ← files.canonical resolved
    if PortableOwnership.isPortablePath resolved ||
        (match actual with | .ok path => PortableOwnership.isPortablePath path | .error _ => false) then
      let reason := s!"Portable library {resolved} needs an explicit validated reference"
      IO.eprintln reason
      acc := {acc with portableProblem := some reason}
      continue
    match ← files.read resolved with
    | .ok text =>
      match ← GidText.parse text with
      | .ok d =>
        let cells := Library.ofDocument d
        if d.root.any legacyPortableValue || cells.any (fun (_,v) => legacyPortableValue v) then
          let reason := s!"Portable library {resolved} cannot be loaded through the legacy path list"
          IO.eprintln reason
          acc := {acc with portableProblem := some reason}
        else
          acc := {acc with
            cells := Library.merge cells acc.cells
            sources := {path := resolved, ids := cells.map Prod.fst} :: acc.sources}
      | .error e => IO.eprintln s!"library {resolved}: {e}"
    | .error e => IO.eprintln s!"library {resolved}: {e}"
  return acc

/-! Explicit attachment is deliberately separate from the historical
Open loader: strict all-or-nothing data validation, canonical identity
checks, and no source compiler. A failed load cannot replace the active
readonly snapshot, even if the first files were valid. -/

private abbrev LibraryLoad := ExceptT String IO

private def canonicalLibrary (files : Files) (base path : String) : LibraryLoad String := do
  if path.isEmpty || path.contains '\x00' then throw "Choose a nonempty saved GID library path without NUL."
  let resolved := if (System.FilePath.mk path).isAbsolute || base.isEmpty then path else base ++ path
  let result ← ExceptT.lift (files.canonical resolved)
  let actual ← liftExcept (result.mapError fun reason => s!"Library {path}: {reason}")
  unless actual.endsWith ".gid" && !actual.contains '\x00' do throw s!"Library must be a saved .gid file: {path}"
  return actual

private def canonicalLibraries (files : Files) (base : String) (paths : List String) :
    LibraryLoad (List String) := do
  let mut result := []
  for p in paths do
    let actual ← canonicalLibrary files base p
    if result.contains actual then throw s!"Duplicate library path: {actual}"
    result := result ++ [actual]
  return result

private def rejectSelfLibrary (files : Files) (m : Model) (path : String) : LibraryLoad Unit := do
  if let some own := m.file then
    match ← ExceptT.lift (files.canonical own) with
    | .ok actual =>
      if actual == path then throw "A document cannot attach itself as a library."
    | .error _ => pure ()

private def checkedLibrary (files : Files) (m : Model) (others : Library) (path : String) :
    LibraryLoad LoadedLibraries := do
  rejectSelfLibrary files m path
  if PortableOwnership.isPortablePath path then throw "Portable source requires a validated portable reference"
  let raw ← ExceptT.lift (files.read path)
  let text ← liftExcept (raw.mapError fun reason => s!"Library {path}: {reason}")
  -- A library must carry stable explicit cell IDs. Unlike importing a
  -- hand-written graph, never allocate fresh IDs to unbound names.
  let d ← liftExcept ((GidText.load [] text).mapError fun reason => s!"Library {path}: {reason}")
  let cells ← liftExcept ((LibraryAttach.validate d).mapError fun reason => s!"Library {path}: {reason}")
  liftExcept (LibraryAttach.disjoint m.doc others cells)
  return {cells, sources := [{path, ids := cells.map Prod.fst}]}

/-- Do not silently reload a path that the user edited or whose previous
file went away. Explicit Reload is the repair path; until it succeeds
the old read-only view stays intact. Source attribution and loaded IDs
must agree with the graph before adding another file. -/
private def existingLibraries (files : Files) (m : Model) (declared : List String) :
    LibraryLoad (List String × LoadedLibraries) := do
  let base := (m.file.map Model.folderOf).getD ""
  let canonical ← canonicalLibraries files base declared
  let attribution ← canonicalLibraries files "" (m.documentSources.reverse.map (·.path))
  unless canonical == attribution do throw "The library path list has changed. Use File → Reload Libraries first."
  let session := m.sessionLib
  let actual := m.extraLib.val
  let documentCells := actual.drop session.length
  unless actual.take session.length == session &&
      documentCells.map Prod.fst == m.documentSources.flatMap (·.ids) do
    throw "The loaded library snapshot is stale. Use File → Reload Libraries first."
  let ids := documentCells.map Prod.fst
  unless ids.eraseDups == ids && documentCells.all (fun (_,v) => LibraryAttach.staticData v) do
    throw "Existing libraries are not a disjoint static snapshot. Reload static libraries explicitly."
  liftExcept (LibraryAttach.disjoint m.doc session documentCells)
  return (canonical, {cells := documentCells, sources := m.documentSources})

/-- The explicit portable route never allocates source IDs, follows a
dependency, invokes native code or falls back to the ordinary reader. -/
private def checkedPortable (files : Files) (m : Model) (others : Library) (path : String)
    (expected : Option PortableOwnership.Reference) : LibraryLoad LoadedLibraries := do
  rejectSelfLibrary files m path
  unless PortableOwnership.isPortablePath path do throw "Portable library path must end in .portable.gid"
  let raw ← liftExcept (← ExceptT.lift (files.readBounded path PortableIntake.maxFileBytes))
  let accepted ← liftExcept ((PortableLibrary.validateBytes raw).mapError (fun e => s!"Library {path}: {e}"))
  let ref := expected.getD ⟨path,accepted.kind⟩
  let binding ← liftExcept (PortableOwnership.bindSource ref accepted.source)
  let cells := accepted.cells
  liftExcept (LibraryAttach.disjoint m.doc others cells)
  return {
    cells := cells
    sources := [{path := path, ids := cells.map Prod.fst, portable := some binding}]
    checks := [(path,raw)]}

/-- Repeat bounded intake at the exact canonical path before a changed
snapshot can be installed. Exact bytes, not a modification-time guess. -/
private def verifyPortable (files : Files) (checks : List (String × ByteArray)) : LibraryLoad Unit := do
  for (path,before) in checks do
    let actual ← liftExcept (← ExceptT.lift (files.canonical path))
    unless actual == path do throw "Portable library path changed during validation"
    let after ← liftExcept (← ExceptT.lift (files.readBounded path PortableIntake.maxFileBytes))
    unless before == after do throw "Portable library source changed during validation; reload again"

private def verifyBindings (files : Files) (base : String) (sources : List LibrarySource) : LibraryLoad Unit := do
  for source in sources do
    if let some binding := source.portable then
      let actual ← canonicalLibrary files base binding.reference.path
      unless actual == source.path && PortableOwnership.isPortablePath actual do
        throw "The declared portable source path changed during validation"

private def mergedSnapshot (incoming old : LoadedLibraries) : LoadedLibraries :=
  {cells := Library.merge incoming.cells old.cells,
   sources := incoming.sources ++ old.sources,
   checks := incoming.checks ++ old.checks}

private def maxExplicitFiles : Nat := 16

private def boundedStaticPaths {allows : Position → Prop} : Nat → Items allows → Except String (List String)
  | _, .nil => .ok []
  | 0, .cons .. => .error "Mixed portable/static library file count exceeds host limit"
  | left+1, .cons _ _ v rest => do
    let some path := v.text? | throw "Static library paths must be exact text"
    unless !path.isEmpty && !path.contains '\x00' && path.utf8ByteSize ≤ 4096 do
      throw "Static library path is empty, malformed or too long"
    return path :: (← boundedStaticPaths left rest)

/-- Canonical explicit static paths followed by exact portable references.
A portable consumer must have no unattributed legacy library path list.
Bound the combined list *before* materializing paths or reading files. -/
private def explicitDeclarations (files : Files) (base : String) (doc : Document) :
    LibraryLoad (List (String × Option PortableOwnership.Reference)) := do
  match doc.root.bind (·.field? Kinds.libraries) with
  | none | some (.list .nil) => pure ()
  | _ => throw "Portable libraries cannot mix with legacy unvalidated library paths"
  let refs ← liftExcept (PortableOwnership.references doc)
  let statics ← match doc.root.bind (·.field? Kinds.staticLibraries) with
    | none => pure []
    | some (.list items) => liftExcept (boundedStaticPaths (maxExplicitFiles-refs.length) items)
    | _ => throw "Static library paths must be a list"
  let paths := statics ++ refs.map (·.path)
  let canonical ← canonicalLibraries files base paths
  unless statics.all (fun p => !PortableOwnership.isPortablePath p) &&
      (canonical.take statics.length).all (fun p => !PortableOwnership.isPortablePath p) &&
      (canonical.drop statics.length).all PortableOwnership.isPortablePath do
    throw "A static or portable library filename disagrees with its declared policy"
  let kinds := statics.map (fun _ => none) ++ refs.map some
  return canonical.zip kinds

private def mixedActive (m : Model) : Bool :=
  PortableOwnership.hasReferences m.doc || m.documentSources.any (fun s => s.portable.isSome)

/-- Existing explicit snapshots are partitioned by exact host-recorded
identity order, not recreated from graph references or reread silently. -/
private def existingMixed (m : Model)
    (declared : List (String × Option PortableOwnership.Reference)) :
    LibraryLoad (List LoadedLibraries) := do
  let sources := m.documentSources
  let expected := declared.reverse
  unless expected.length == sources.length do
    throw "The library list has changed; reload the exact sources first"
  let actual := m.extraLib.val
  let session := m.sessionLib
  unless actual.take session.length == session do throw "The session library snapshot changed"
  let mut cells := actual.drop session.length
  let mut groups : List LoadedLibraries := []
  for ((path,ref),source) in expected.zip sources do
    unless source.path == path && source.portable.map PortableOwnership.Binding.reference == ref do
      throw "The library identity or profile changed; reload the exact sources first"
    let own := cells.take source.ids.length
    cells := cells.drop source.ids.length
    unless own.map Prod.fst == source.ids do throw "The installed library identity order is stale"
    match source.portable with
    | some binding =>
      unless own == binding.source.cells do throw "The installed portable snapshot is stale"
    | none =>
      unless own.all (fun (_,v) => LibraryAttach.staticData v) do
        throw "An existing static library is not a validated data snapshot"
    groups := {cells := own, sources := [source]} :: groups
  unless cells.isEmpty do throw "The installed library snapshot has unattributed cells"
  let documentCells := actual.drop session.length
  let ids := documentCells.map Prod.fst
  unless ids.eraseDups == ids do throw "An existing library has overlapping identities"
  liftExcept (LibraryAttach.disjoint m.doc session documentCells)
  return groups

private def loadExplicit (files : Files) (m : Model)
    (declared : List (String × Option PortableOwnership.Reference))
    (retain : Bool) : LibraryLoad LoadedLibraries := do
  let mut snapshot : LoadedLibraries := {}
  for (path,ref) in declared do
    let others := Library.merge m.sessionLib snapshot.cells
    let incoming ← match ref with
      | none => checkedLibrary files m others path
      | some expected => checkedPortable files m others path (some expected)
    if retain then
      for previous in m.documentSources do
        let sameRoot := match previous.portable,ref with
          | some old,some now => old.reference.kind == now.kind
          | _,_ => false
        if previous.path == path || sameRoot then
          if let some old := previous.portable then
            if ref == some old.reference && previous.path != path then
              throw "The portable source's canonical path changed; correct the declared reference first"
          let ids := incoming.cells.foldl (fun (set : Std.TreeSet CellId) (id,_) => set.insert id) {}
          unless previous.ids.all ids.contains do
            throw s!"Library {path} removed existing cell identities. Previous readonly snapshot retained."
          if let some old := previous.portable then
            unless ref.any (fun now => now.kind == old.reference.kind) do
              throw "Portable library root identity or profile changed"
    snapshot := mergedSnapshot incoming snapshot
  verifyPortable files snapshot.checks
  verifyBindings files ((m.file.map Model.folderOf).getD "") snapshot.sources
  return snapshot

private def attachExplicit (files : Files) (m : Model) (path : String) :
    LibraryLoad (Document × Library × List LibrarySource) := do
  let base := (m.file.map Model.folderOf).getD ""
  let declared ← explicitDeclarations files base m.doc
  unless declared.length < maxExplicitFiles do
    throw "Mixed portable/static library file count exceeds host limit"
  let groups ← existingMixed m declared
  if declared.any (fun (old,_) => old == path) then throw "That library is already attached"
  let others := m.extraLib.val
  let incoming ← if PortableOwnership.isPortablePath path then
    checkedPortable files m others path none
    else checkedLibrary files m others path
  let d ← match incoming.sources.head?.bind (·.portable) with
    | some binding => liftExcept (PortableOwnership.appendReference m.doc binding.reference)
    | none => liftExcept (LibraryAttach.appended m.doc path)
  let updated ← explicitDeclarations files base d
  let all := groups ++ [incoming]
  let mut snapshot : LoadedLibraries := {}
  for (actual,ref) in updated do
    let some group := all.find? (fun g => g.sources.any fun s =>
      s.path == actual && s.portable.map PortableOwnership.Binding.reference == ref) |
      throw "The newly declared library has no exact validated source"
    snapshot := mergedSnapshot group snapshot
  verifyPortable files snapshot.checks
  verifyBindings files base snapshot.sources
  return (d,snapshot.cells,snapshot.sources)

def attachLibrary (files : Files) (m : Model) (path : String) :
    IO (Except String (Document × Library × List LibrarySource)) :=
  (do
    unless m.currentLibraryDraft && m.openAsked == some (.attachLibrary path) &&
      !LeanData.compilerGraphMarked m.doc && !m.sourceOnly do throw "This library request no longer belongs to the current ordinary GID document."
    let declared ← if mixedActive m || PortableOwnership.isPortablePath path then pure []
      else liftExcept (LibraryAttach.paths m.doc)
    let base := (m.file.map Model.folderOf).getD ""
    -- A dialog usually supplies an absolute path. A typed relative path
    -- is interpreted from the current document's folder.
    let actual ← canonicalLibrary files base path
    rejectSelfLibrary files m actual
    unless PortableOwnership.isPortablePath path == PortableOwnership.isPortablePath actual do
      throw "Portable library aliases must preserve the .portable.gid filename policy"
    if PortableOwnership.isPortablePath actual || mixedActive m then
      return ← attachExplicit files m actual
    let (canonical, old) ← existingLibraries files m declared
    if canonical.contains actual then throw "That library is already attached."
    let d ← liftExcept (LibraryAttach.appended m.doc actual)
    let incoming ← checkedLibrary files m (Library.merge m.sessionLib old.cells) actual
    return (d, Library.merge incoming.cells old.cells, incoming.sources ++ old.sources)
   : LibraryLoad _).run

def reloadLibraries (files : Files) (m : Model) : IO (Except String (Library × List LibrarySource)) :=
  (do
    unless m.currentLibraryDraft && m.openAsked == some .reloadLibraries &&
      !LeanData.compilerGraphMarked m.doc && !m.sourceOnly do throw "This library request no longer belongs to the current ordinary GID document."
    let base := (m.file.map Model.folderOf).getD ""
    if mixedActive m then
      let declared ← explicitDeclarations files base m.doc
      let snapshot ← loadExplicit files m declared true
      return (snapshot.cells,snapshot.sources)
    let declared ← liftExcept (LibraryAttach.paths m.doc)
    let canonical ← canonicalLibraries files base declared
    if declared.any PortableOwnership.isPortablePath || canonical.any PortableOwnership.isPortablePath then
      throw "Portable library source requires an explicit validated reference"
    let mut snapshot : LoadedLibraries := {}
    for path in canonical do
      let incoming ← checkedLibrary files m (Library.merge m.sessionLib snapshot.cells) path
      for previous in m.documentSources do
        let resolved ← ExceptT.lift (files.canonical previous.path)
        if let .ok previousPath := resolved then
          if previousPath == path then
            let ids := (incoming.cells.map Prod.fst).foldl (fun (set : Std.TreeSet CellId) id => set.insert id) {}
            unless previous.ids.all ids.contains do
              throw s!"Library {path} removed existing cell identities. Previous readonly snapshot retained."
      snapshot := {
        cells := Library.merge incoming.cells snapshot.cells
        sources := incoming.sources ++ snapshot.sources
        checks := incoming.checks ++ snapshot.checks}
    return (snapshot.cells,snapshot.sources)
   : LibraryLoad _).run

/-- Persist the data-only attachment policy in the graph. Legacy lists
retain their historical behavior. A marked document's explicitly static
paths are all validated before the opened graph is installed. No partial
snapshot is returned on error. -/
def loadDocumentLibraries (files : Files) (path : String) (doc : Document)
    (session : Library := []) : IO (Except String LoadedLibraries) := do
  if PortableOwnership.hasDescriptor doc then
    return .error "Open a portable source descriptor with its .portable.gid filename"
  if PortableOwnership.hasReferences doc then
    return ← (do
      if LeanData.compilerGraphMarked doc then throw "Authoritative Lean source graphs cannot attach portable GID libraries"
      let declared ← explicitDeclarations files (Model.folderOf path) doc
      let m : Model := {doc, file := some path, sessionLib := session}
      loadExplicit files m declared false : LibraryLoad _).run
  unless LibraryAttach.hasStatic doc do
    let legacy ← loadLibraries files (Model.folderOf path) doc.libraryPaths
    return match legacy.portableProblem with
    | some e => .error e
    | none => .ok legacy
  (do
    if LeanData.compilerGraphMarked doc then throw "Authoritative Lean source graphs cannot attach static GID libraries."
    let base := Model.folderOf path
    let legacy ← liftExcept (LibraryAttach.pathsFor doc Kinds.libraries)
    let staticPaths ← liftExcept (LibraryAttach.pathsFor doc Kinds.staticLibraries)
    -- In a marked graph prove the two path lists are disjoint as well
    -- as the static definitions. Legacy-only documents are unchanged.
    let canonical ← canonicalLibraries files base (legacy ++ staticPaths)
    if staticPaths.any PortableOwnership.isPortablePath ||
        (canonical.drop legacy.length).any PortableOwnership.isPortablePath then
      throw "Static library paths cannot refer to portable source"
    let old ← ExceptT.lift (loadLibraries files base legacy)
    if let some e := old.portableProblem then throw e
    let mut snapshot := old
    let m : Model := {doc, file := some path, sessionLib := session}
    for actual in canonical.drop legacy.length do
      let incoming ← checkedLibrary files m (Library.merge session snapshot.cells) actual
      snapshot := {
        cells := Library.merge incoming.cells snapshot.cells
        sources := incoming.sources ++ snapshot.sources
        checks := incoming.checks ++ snapshot.checks}
    return snapshot
   : LibraryLoad _).run

/-- Independent payload producer injected by the host. Generic rendering
and file transport do not execute or know the Lean compiler. -/
abbrev ExportPayload := Model → ExportKind → IO (Except String String)

def unavailableExport : ExportPayload := fun _ _ => pure (.error "This export is unavailable in this host")

private def absoluteFile (p : String) : IO System.FilePath := do
  let f : System.FilePath := p
  if f.isAbsolute then return f
  return (← IO.currentDir) / f

/-- Resolve actual existing parent aliases even for a fresh filename.
Virtual test/missing paths fall back to their absolute lexical names;
on-disk fresh-only publication still refuses any existing entry. -/
private def exportCanonical (p : String) : IO String := do
  let f ← absoluteFile p
  try return (← IO.FS.realPath f).toString
  catch _ =>
    if let some name := f.fileName then
      if let some parent := f.parent then
        try return ((← IO.FS.realPath parent) / name).toString catch _ => pure ()
    return f.toString

/-- Protect active graph and source paths even if their old file is absent;
the exclusive publisher additionally rejects all existing entries. -/
def exportPathProblem (m : Model) (req : ExportRequest) : IO (Option String) := do
  if m.sourceOnly && !(req.kind matches .portableLibrary _) then
    return some "Portable source drafts cannot be exported as ordinary native source or static libraries"
  if req.revision != m.documentRevision then
    return some "The document changed; cancel and choose Export again"
  if req.path.isEmpty || req.path.contains '\x00' then return some "Choose a nonempty export filename"
  let valid := match req.kind with
    | .leanSource => req.path.endsWith ".lean"
    | .staticLibrary _ => req.path.endsWith ".gid" && !req.path.endsWith ".lean.gid" && !PortableOwnership.isPortablePath req.path
    | .portableLibrary _ => PortableOwnership.isPortablePath req.path
  if !valid then return some (match req.kind with
    | .leanSource => "Choose an ordinary Lean source filename ending in .lean"
    | .staticLibrary _ => "Choose a standalone static library filename ending in .gid"
    | .portableLibrary _ => "Choose a portable library filename ending in .portable.gid")
  let base := (m.file.map Model.folderOf).getD ""
  let .ok paths := LibraryAttach.paths m.doc |
    return some "Document library paths must be valid before export"
  let .ok portable := PortableOwnership.references m.doc |
    return some "Portable library references must be valid before export"
  let declared := (paths ++ portable.map (·.path)).map (fun x => if (System.FilePath.mk x).isAbsolute then x else base ++ x)
  let sources := m.sessionSources.map (·.path) ++ m.documentSources.map (·.path)
  let labels := (LeanData.sourcePath? m.doc).toList ++
    ((m.doc.root.bind (·.field? LeanData.compilerFileField)).bind Value.text?).toList
  let imported := labels.flatMap fun p =>
    if (System.FilePath.mk p).isAbsolute then [p] else
      (m.sourceBase :: m.sourceFolder.toList).map fun base => (System.FilePath.mk base / p).toString
  let reservedPaths := m.file.toList ++ declared ++ sources ++ imported
  let destination ← exportCanonical req.path
  for path in reservedPaths do
    if path == req.path || (← exportCanonical path) == destination then
      return some "Choose a new export file, not the active document, source or library"
  return none

def publishExport (files : Files) (payload : ExportPayload) (m : Model) (request : ExportRequest) : IO (Except String Unit) := do
  try
    if let some problem ← exportPathProblem m request then return .error problem
    match ← payload m request.kind with
    | .error e => pure (.error e)
    | .ok text => files.create request.path text
  catch e => return .error (problemOf e)

/-- One ordinary GID reader for synchronous and native asynchronous Open.
All declared static libraries cross the current strict data-only validation
before an answer exists; no compiler/runtime is used by this worker.
Native open additionally verifies the selected file did not change during
the decode, and checks cancellation before each subsequent read. -/
def readSaved (files : Files) (path : String) (session : Library)
    (verifyCurrent : Bool := false) : IO (Except String SavedOpen.Loaded) := do
  if path.contains '\x00' then return .error "Saved file path contains NUL"
  let files' : Files := if verifyCurrent then {files with
    read := fun p => do
      if ← IO.checkCanceled then return .error "Open cancelled" else files.read p
    readBounded := fun p n => do
      if ← IO.checkCanceled then return .error "Open cancelled" else files.readBounded p n
    canonical := fun p => do
      if ← IO.checkCanceled then return .error "Open cancelled" else files.canonical p}
    else files
  let canonical ← files'.canonical path
  if PortableOwnership.isPortablePath path then
    let .ok actual := canonical | return .error "Cannot resolve portable source path"
    unless PortableOwnership.isPortablePath actual && !actual.contains '\x00' do
      return .error "Portable source alias must preserve its .portable.gid filename"
    let rawResult ← files'.readBounded actual PortableIntake.maxFileBytes
    let raw ← match rawResult with
      | .ok bytes => pure bytes
      | .error e => return .error e
    let doc ← match PortableLibrary.loadSourceDraft raw with
      | .ok d => pure d
      | .error e => return .error e
    let verify : IO (Except String Unit) :=
      (do
        let atPath ← liftExcept (← ExceptT.lift (files'.canonical path))
        unless atPath == actual do throw "Portable source path changed during open"
        verifyPortable files' [(actual,raw)] : LibraryLoad Unit).run
    match ← verify with
    | .error e => return .error e
    | .ok _ => return .ok ⟨doc,[],[],verify⟩
  if (match canonical with | .ok actual => PortableOwnership.isPortablePath actual | .error _ => false) then
    return .error "Open a portable source with its .portable.gid filename"
  match ← files'.read path with
  | .error e => return .error e
  | .ok text =>
    if verifyCurrent && (← IO.checkCanceled) then return .error "Open cancelled"
    let read ← GidText.parse text
    if verifyCurrent && (← IO.checkCanceled) then return .error "Open cancelled"
    match read with
    | .error e => return .error e
    | .ok doc =>
      match ← loadDocumentLibraries files' path doc session with
      | .error e => return .error e
      | .ok libraries =>
        let verify : IO (Except String Unit) :=
          (do
            if verifyCurrent || PortableOwnership.hasReferences doc then
              if ← ExceptT.lift IO.checkCanceled then throw "Open cancelled"
              let after ← liftExcept (← ExceptT.lift (files'.read path))
              unless text == after do throw "Saved file changed during open. Choose it again."
            verifyPortable files' libraries.checks
            verifyBindings files' (Model.folderOf path) libraries.sources : LibraryLoad Unit).run
        match ← verify with
        | .error e => return .error e
        | .ok _ => return .ok ⟨doc,libraries.cells,libraries.sources,verify⟩

/-- A source-only save cannot follow an existing alias to an ordinary
GID target. If the current file no longer resolves, do not silently
recreate it; a fresh Save As uses the existing exclusive publisher. -/
private def writePortableDraft (files : Files) (m : Model) (path : String)
    (text : String) : IO (Except String Unit) := do
  if path.contains '\x00' then return .error "Portable source path contains NUL"
  match ← files.canonical path with
  | .ok actual =>
    if PortableOwnership.isPortablePath actual && !actual.contains '\x00' then files.write actual text
    else pure (.error "Portable source target must retain its .portable.gid filename")
  | .error e =>
    if m.file == some path then pure (.error e) else files.create path text

/-- Synchronous outside I/O pass shared by `edits` and `editsAsync`: fetches
fresh IDs, clipboard, platform dialog answers, and file read/write outcomes,
applying every state transition through the pure `Progred.Protocol`. -/
def syncPass (files : Files) (dialogs : Dialogs) (clipboard : Clipboard) (m : Model)
    (exportPayload : ExportPayload := unavailableExport)
    (savedOpen : Option SavedOpen.Work := none) : IO (Model × Bool) := do
  let (initial,polled) ← match savedOpen with
    | none => pure (m.taken,false)
    | some work => work.poll m.taken
  let mut m' := initial
  let mut changed := polled
  -- A generic host has no trusted compiler. NativeCheck consumes this
  -- before the ordinary outside pass; a forged request is inert here.
  if m'.checkAsked then
    m' := { m' with checkAsked := false }
    changed := true
  if m.ids.length < 32 then
    let more ← (List.range 64).mapM fun _ => CellId.new
    m' := Protocol.addIds m' more
    changed := true
  if m.pasteAsked then
    m' := Protocol.pasteClip m' (← clipboard.get)
    changed := true
  if let some answered ← asked dialogs m' then
    m' := answered
    changed := true
  if let some request := m'.exportAsked then
    m' := Protocol.exported m' request (← publishExport files exportPayload m' request)
    changed := true
  if let some path := m'.saveAsked then
    -- A portable draft is inert even if its mark was removed or edited.
    -- Never silently save an ordinary file as source, or a source as ordinary.
    if m'.sourceOnly || PortableOwnership.isPortablePath path then
      let result ← if !m'.sourceOnly || !PortableOwnership.isPortablePath path then
        pure (.error "Portable source drafts must retain their .portable.gid filename policy")
        else match PortableLibrary.draftPayload m'.doc with
          | .error e => pure (.error e)
          | .ok text => writePortableDraft files m' path text
      m' := Protocol.saved m' path result
    else
      let request := Protocol.save m' path
      -- A Lean snapshot or authoritative module is still a GID document.
      -- Do not let the fallback path field overwrite ordinary Lean source.
      let result ← match LeanData.savePathProblem? m'.doc path with
        | some problem => pure (.error problem)
        | none => do
          let actual ← files.canonical path
          if (match actual with | .ok name => PortableOwnership.isPortablePath name | .error _ => false) then
            pure (.error "Ordinary documents cannot overwrite a portable source through an alias")
          else files.write path request.1
      m' := request.2 result
    changed := true
  if let some request := m'.openAsked then
    match request with
    | .file path =>
      if m'.nativeSource && path.endsWith ".lean" then
        -- Open never changes the representation of a file. The explicit
        -- Import action is the only way an ordinary source file becomes
        -- an untitled graph.
        m' := { m'.askingPath .open_ path (some "Ordinary Lean source is imported, not opened; use File → Import…") with
          openAsked := none }
      else if let some work := savedOpen then
        m' ← work.begin m' path (readSaved files path m'.sessionLib true)
      else
        m' := SavedOpen.applyLoaded m' path (← readSaved files path m'.sessionLib)
    | .importFile path =>
      if m'.nativeSource && path.endsWith ".lean" then
        m' := { m' with openAsked := none, prompt := some (.browse { view := .sourceFile path }), drag := none }
      else
        m' := { m'.askingPath .import_ path (some "Choose ordinary Lean source (.lean) to import") with openAsked := none }
    | .attachLibrary path =>
      m' := Protocol.libraryAttached m' path (← attachLibrary files m' path)
    | .reloadLibraries =>
      m' := Protocol.librariesReloaded m' (← reloadLibraries files m')
    | .example which =>
      let result ← GidText.parse which.source
      if let .error problem := result then IO.eprintln s!"{(Command.example which).label}: {problem}"
      m' := Protocol.exampleOpened m' result
      if let .ok doc := result then
        let folds := LeanData.initialFolds doc
        if !folds.isEmpty then m' := m'.folding folds
    | .source _ | .sourceRoot _ | .sourceFile _ =>
      -- No source compiler exists in generic outside effects. The native
      -- workspace wrapper consumes a real trust request before this pass.
      m' := { m' with openAsked := none }
    changed := true
  return (m', changed)

/-- An input that copies must finish delivery before the next input or
any other outside work, even if it is the last event of the frame. -/
structure Effects where
  copy : Clip → IO Bool
  respond : Model → IO (List Model.Edit)

def Effects.input (effects : Effects) (w : Boxed.Window) (event : App.Event) : IO Boxed.Window := do
  let proposed := w.input event
  let some clip := proposed.m.copied | return proposed
  return Protocol.finishInput w proposed (← effects.copy clip)

/-- Ownership of the actual picker occurrence, before the existing
Lean completion worker is asked. Unknown locations in a marked scope
are not native permission. Preserve ordinary pending-hole behavior when
there are no declared/observed profiles. -/
def nativePickerAllowed (m : Model) (path : Path) : Bool :=
  let p := prepare m
  if p.sourceOnly || p.hasAttached || p.problem.isSome then false
  else if !p.scope.hasProfiles then true
  else match m.doc.location? path with
    | none => false
    | some place => match place.start with
      | .cell id => !p.scope.owns id
      | .root => true

private def pickerAnswer (rt : Run.Runtime) (index : IO.Ref Completion.Index)
    (m : Model) (path : Path) : IO (Option PickerHints) := do
  if (Completion.context? m path).isNone || !nativePickerAllowed m path then return none
  let hints ← Completion.ask rt index m path
  return hints.map fun answer =>
    { heading := named m answer.heading
      references := answer.references.map fun _ t => { t with text := named m t.text } }

private def withPicker (rt : Run.Runtime) (index : IO.Ref Completion.Index)
    (pass : Model × Bool) : IO (Model × Bool) := do
  let (m, _) := pass
  let .waiting := m.pickerReply | return pass
  let some path := PickerHints.site m.selection | return pass
  let shown ← pickerAnswer rt index m path
  return ({ m with pickerReply := .answered shown }, true)

/-- The edits from outside, for a model: ids topped up, a paste asked for
read from the clipboard, the platform asked what
a prompt asks, a file written if a save was asked, one read if it was asked
to be opened, or a bundled example parsed, and evaluations run if the
document changed. A file that
can't be written, read or made sense of leaves the document as it is, and
the window says why. -/
unsafe def edits (rt : Run.Runtime) (index : IO.Ref Completion.Index) (memo : Memo) (cache : IO.Ref Projections) (files : Files)
    (dialogs : Dialogs) (clipboard : Clipboard) (exportPayload : ExportPayload := unavailableExport) : Effects := ⟨clipboard.set, fun m => do
  let (m', changed) ← withPicker rt index (← syncPass files dialogs clipboard m exportPayload)
  let mut m' := m'
  let mut changed := changed
  if m'.stale then
    let p := prepare m'
    let (now, later) := (jobsPrepared m' p).partition (!·.deferred)
    let some (layouts, projErrs) ← projectPrepared rt (runLayerCached rt cache) cache m' p now later
      (fun _ _ => pure ()) none true | throw (IO.userError "Synchronous projection was cancelled")
    let results ← evaluatePrepared rt memo m' p
    let (m'', _) := Protocol.applyProfileEval m' ⟨results,layouts,projErrs⟩ true
      (p.sourceOnly || p.scope.hasProfiles || p.problem.isSome)
    m' := { m'' with stale := false }
    changed := true
  return if changed then m'.emitted else []⟩

/-- What the world outside gives a window's model: the edits it makes
(`edits`), applied and settled; and whether they left the selection where
nothing's drawn, for settling to land. -/
unsafe def given (give : Effects) (w : Boxed.Window) : IO (Boxed.Window × Bool) := do
  let edits ← give.respond w.m
  if edits.isEmpty then return (w, false)
  let edited := w.edited edits
  return (edited.settled.pruneView, edited.strands)

/-- Dispatch consecutive samples together. The window decides how to
use the samples. A discrete event always gets its own turn. -/
unsafe def batch (give : Effects) (w : Boxed.Window) (inputs : List App.Batch) :
    IO Boxed.Window := do
  let mut next := w
  for input in inputs do
    if next.m.quitAsked then break
    -- A paste can make the document dirty. An open changes which document
    -- a following keystroke edits, even within one frame.
    -- Save also belongs to this snapshot.
    if next.m.pasteAsked || next.m.openAsked.isSome || next.m.saveAsked.isSome || next.m.exportAsked.isSome || next.m.checkAsked then
      next := (← given give next).1
    -- A single text event can contain several constructor shortcuts.
    let needed := match input with
      | .single (.text s) => s.toList.count '('
      | .single _ => 1
      | _ => 0
    if needed > 0 && next.m.ids.length < needed then
      let more ← (List.range (max 64 needed)).mapM fun _ => CellId.new
      next := next.edited (Protocol.addIds next.m more).emitted
    match input with
    | .moves samples => next := next.inputMoves samples
    | .wheels samples => next := (next.wheels samples).pruneView
    | .single e => next ← give.input next e
  return next

/-! ## Scheduling projections

One worker owns the projection and evaluation answers. Ordinary
projection work gets the first frame. Waiting for arbitrary Lean code is
bounded so even a diverging partial definition leaves the window usable.
Explicit async work and notebook evaluations never delay that frame. -/

/-- A partial image is never carried across model generations. -/
def isProgress : ProjectionAnswer → Bool
  | .layer _ _ (.progress ..) => true
  | _ => false

/-- Ephemeral layout removal, not a document or undo change. -/
def clearProgress (m : Model) : Model × Bool :=
  let answers := m.layouts.val.filterMap fun a =>
    match a with
    | .layer kind request (.progress _ _ _ gs) =>
      if gs.any (fun g => g.linkOf.any LinkTarget.viewInteractive) then
        -- Stale ray data is removed. The view's ordinary linked controls
        -- remain hittable while a newer selected-time frame is requested.
        let controls := gs.filter (fun g => match g with
          | .raster .. => false
          | .label _ _ text _ _ => !text.startsWith "Refining"
          | _ => true)
        let link := gs.findSome? fun g => match g.linkOf with
          | some t@(.orbitControl ..) => some t
          | _ => none
        some (.layer kind request (.ready
          ([.rect 0 0 (360*16) (360*16) 0 0x151d2c none link,
            .label (8*16) (24*16) "Waiting for selected frame…" 12 0xd4e6f0] ++ controls)))
      else none
    | _ => some a
  Protocol.applyEval m m.results answers m.projectionErrors.val

structure ProgressReply where
  sequence : Nat
  output : Protocol.EvalOutput

structure Running where
  sampleUntil : Std.Mutex Nat
  first : Option (Task (Option Protocol.EvalOutput))
  final : Task (Except IO.Error (Option Protocol.EvalOutput))
  generation : Nat
  progress : Std.Mutex (Option ProgressReply)
  profile : Std.Mutex Bool
  lastProgress : Nat := 0

/-- Only one worker writes the definition index. An obsolete worker can
still finish indexing. Its picker answer is discarded. -/
structure PickerWork where
  task : Task (Except IO.Error (Option PickerHints))
  current : Bool

structure AsyncEval where
  task : IO.Ref (Option Running)
  queued : IO.Ref (Option Model)
  index : IO.Ref Completion.Index
  picker : IO.Ref (Option PickerWork)
  generation : Std.Mutex Nat
  playing : IO.Ref Bool
  wake : AsyncWake.Callback
  savedOpen : Option SavedOpen.Work

def AsyncEval.new (wake : AsyncWake.Callback := none) (savedOpen : Option SavedOpen.Work := none) : IO AsyncEval := do
  return ⟨← IO.mkRef none, ← IO.mkRef none, ← IO.mkRef {}, ← IO.mkRef none, ← Std.Mutex.new 0, ← IO.mkRef false,wake,savedOpen⟩

def AsyncEval.workBusy (a : AsyncEval) : IO Bool := do
  return (← a.task.get).isSome || (← a.queued.get).isSome || (← a.picker.get).isSome

/-- Hosts, including the existing Wasm session, already poll while this
is true. Playback also needs ticks during the gap between rendered frames. -/
def AsyncEval.busy (a : AsyncEval) : IO Bool := do
  let reading ← match a.savedOpen with
    | none => pure false
    | some work => work.busy
  return (← a.workBusy) || (← a.playing.get) || reading

def AsyncEval.stopSavedOpen (a : AsyncEval) : IO Unit := do
  if let some work := a.savedOpen then work.stop

def AsyncEval.savedViewport (a : AsyncEval) (w : Boxed.Window) : IO Unit := do
  if let some work := a.savedOpen then
    work.setViewport (if w.m.split.isNone then some w.setting else none)

def AsyncEval.takeSavedReady (a : AsyncEval) : IO (Option SavedOpen.Ready) := do
  match a.savedOpen with
  | none => pure none
  | some work => work.takeReady

/-- Changing the document or leaving the site resets checking. If a
second picker opens before the old worker finishes, only the latest
site runs next. Never change an already selected blank row. -/
def AsyncEval.withPicker (a : AsyncEval) (rt : Run.Runtime) (pass : Model × Bool) :
    IO (Model × Bool) := do
  let (m, changed) := pass
  let mut running ← a.picker.get
  if let some work := running then
    let current := work.current && (m.pickerReply matches .checking)
    if ← IO.hasFinished work.task then
      running := none
      a.picker.set none
      let answer ← match work.task.get with
        | .ok answer => pure answer
        | .error e => do IO.eprintln s!"Completion failed: {e}"; pure none
      if current then
        let chosen := match m.selection.bind (·.editing) with
          | some (.query f (some _)) => f.text.isEmpty
          | _ => false
        return ({ m with pickerReply := .answered (if chosen then none else answer) }, true)
    else if work.current && !current then
      a.picker.set (some { work with current := false })
  if m.pickerReply matches .answered _ then return pass
  let some path := PickerHints.site m.selection | return pass
  if m.pickerReply matches .waiting then
    if (Completion.context? m path).isNone then
      return ({ m with pickerReply := .answered none }, true)
  if running.isNone then
    let task ← IO.asTask (pickerAnswer rt a.index m path)
    AsyncWake.after a.wake .picker task
    a.picker.set (some ⟨task, true⟩)
  return ({ m with pickerReply := .checking }, changed || (m.pickerReply matches .waiting))

/-- Take a reply at most once. Completion supersedes the latest mailbox;
only the worker writes it, and the owner remembers the consumed sequence.
Each publication also crosses the existing stale-document guard. -/
def AsyncEval.poll (a : AsyncEval) (m : Model) : IO (Model × Bool) := do
  let some running ← a.task.get | return (m, false)
  let mut running := running
  let current := (← a.generation.atomically get) == running.generation
  if ← IO.hasFinished running.final then
    a.task.set none
    match running.final.get with
    | .ok (some out) =>
      if current then return Protocol.finishedProfile m (← a.queued.get) out true (← running.profile.atomically get)
      else return (m,false)
    | .ok none => return if current then clearProgress m else (m,false)
    | .error e =>
      IO.eprintln s!"Evaluation failed: {e}"
      return if current then clearProgress m else (m,false)
  if let some first := running.first then
    if ← IO.hasFinished first then
      running := {running with first := none}
      a.task.set (some running)
      if current then
        if let some out := first.get then
          return Protocol.finishedProfile m (← a.queued.get) out false (← running.profile.atomically get)
  if current then
    if let some reply ← running.progress.atomically get then
      if reply.sequence > running.lastProgress then
        a.task.set (some {running with lastProgress := reply.sequence})
        return Protocol.finishedProfile m (← a.queued.get) reply.output false (← running.profile.atomically get)
  return (m, false)

/-- Collect motion while the current picture finishes. Always break for
a release, key, or any other input. A superseded pass gets no extra time.
Take the current reply before applying the next sample, so continuous
movement needn't starve every picture until release. The flag says the
outside pass for this frame has already run. Polling twice can lay out
two consecutive pictures before painting either one. -/
unsafe def AsyncEval.sample (a : AsyncEval) (give : Effects)
    (read : UInt32 → IO (List App.Event)) (w : Boxed.Window) (events : List App.Event) :
    IO (Boxed.Window × Bool) := do
  let ordinary (es : List App.Event) : IO (Boxed.Window × Bool) := do
    return (← batch give w (App.batches es), false)
  if (w.m.scrub.isNone && w.m.viewDrag.isNone) || w.m.prompt.isSome || events.isEmpty ||
      !events.all (· matches .move ..) then return ← ordinary events
  let some running ← a.task.get | return ← ordinary events
  if (← a.queued.get).isSome then return ← ordinary events
  let mut held := [events]
  while !(← IO.hasFinished running.final) do
    if (← IO.monoMsNow) >= (← running.sampleUntil.atomically get) then return ← ordinary held.reverse.flatten
    let more ← read 2
    if more.isEmpty then continue
    held := more :: held
    if !more.all (· matches .move ..) then return ← ordinary held.reverse.flatten
  let inputs := App.batches held.reverse.flatten
  let [.moves samples] := inputs | return (← batch give w inputs, false)
  -- Accept the picture while it is still current. Start evaluation of
  -- the next number before laying out both changes together.
  let (m, changed) ← a.poll w.m
  let (w, moved) := if m.viewDrag.isSome then w.viewDragMoves m samples else w.scrubMoves m samples
  let some moved := moved |
    return ((if changed then (w.edited m.emitted).settled else w), false)
  let outside ← give.respond moved
  return ((w.edited (moved.emitted ++ outside)).settled, true)

/-- Complete deferred pictures retain the previous-picture behavior. -/
def sameProjection (a b : ProjectionAnswer) : Bool :=
  match a,b with
  | .layer ka ja _, .layer kb jb _ => ka == kb && ja == jb
  | .computed sa ra _, .computed sb rb _ => sa == sb && ra == rb
  | _,_ => false

def interim (m : Model) (layouts : List ProjectionAnswer) (errors : List (CellId × String)) :
    Protocol.EvalOutput :=
  let previous := m.currentLayouts.val.filter fun answer =>
    !isProgress answer && !(layouts.any (sameProjection answer)) &&
    (match answer with
    | .layer _ job _ => job.deferred
    | .computed source .. => source.kind? == some Kinds.async
    | _ => false)
  ⟨m.currentResults, layouts ++ previous, errors⟩

unsafe def startPass (rt : Run.Runtime) (memo : Memo) (cache : IO.Ref Projections)
    (m : Model) (active : Std.Mutex Nat) (generation : Nat) (wake : AsyncWake.Callback := none) : IO Running := do
  -- Source discovery, ownership, and expression traversal belong to
  -- the worker. The owner publishes an exact immutable model generation,
  -- without a full document scan or a wait for the first projection.
  let sampleUntil ← Std.Mutex.new 0
  let profile ← Std.Mutex.new false
  let first ← IO.Promise.new
  let progress ← Std.Mutex.new (none : Option ProgressReply)
  let sequence ← IO.mkRef 0
  let pass : PassProgress := ⟨generation,active,fun layouts errors => do
    if (← active.atomically get) == generation then
      let n := (← sequence.get)+1
      sequence.set n
      let reply : ProgressReply := ⟨n,interim m layouts errors⟩
      progress.atomically (set (some reply))
      AsyncWake.signal wake (.progress generation n)⟩
  let final ← IO.asTask do
    let p := prepare m
    let (now, later) := (jobsPrepared m p).partition (!·.deferred)
    if !(← pass.current) then return none
    profile.atomically (set (p.sourceOnly || p.scope.hasProfiles || p.problem.isSome))
    let deadline ← if later.any (· matches .layer ..) then
        if m.viewDrag.isSome then pure ((← IO.monoMsNow) + 12)
        else if m.scrub.isSome then pure ((← IO.monoMsNow) + 55)
        else pure 0
      else pure 0
    sampleUntil.atomically (set deadline)
    let some (layouts, errors) ← projectPrepared rt (runLayerCached rt cache) cache m p now later
        (fun layouts errors => do
          first.resolve (interim m layouts errors)
          if (← active.atomically get) == generation then AsyncWake.signal wake (.first generation)) (some pass) | return none
    if !(← pass.current) then return none
    let results ← evaluatePrepared rt memo m p
    if !(← pass.current) then return none
    return some (⟨results, layouts, errors⟩ : Protocol.EvalOutput)
  -- Even an obsolete completion wakes cleanup so the latest queued pass
  -- can start; only AsyncEval.poll decides which model answer is current.
  AsyncWake.after wake (.finished generation) final
  -- A no-immediate-job pass simply completes without a first picture.
  -- Cancellation/final completion is always polled before the promise.
  return ⟨sampleUntil, some first.result?, final,generation,progress,profile,0⟩

/-- One playback tick only after the selected previous frame was accepted.
Cursor movement is bounded, and cannot starve the queued generation.
A disappearing or invalid projection stops playback. -/
def playbackTick (m : Model) (now : Nat) : Model :=
  match m.viewPlaying with
  | none => m
  | some key =>
    if m.prompt.isSome || now < m.viewNextTick then m else
    let scope := m.currentLayouts.val.findSome? fun
      | .layer _ _ (.ready gs) => gs.findSome? fun g =>
        match g.linkOf with
        | some (.viewControl k .play total _) => if k == key then some (total,0,total) else none
        | some (.viewControl k (.playRange first last rev) total _) =>
          if k == key && m.validReviewRange total first last rev then some (total,first,last) else none
        | _ => none
      | _ => none
    match scope with
    | none => {m with viewPlaying := none, stale := true}
    | some (total,first,last) =>
      let completed := max first (min last (m.viewCursor key total))
      let next := min last (completed+max 1 ((last-first)/120))
      let m := m.seekView key total next
      {m with
        viewNextTick := now+33
        viewPlaying := if next == last then none else some key
        stale := m.stale || next == last}

/-- Coalesce edits while a pass is running. Both its first and its final
reply cross the same supersession check. -/
unsafe def editsAsync (rt : Run.Runtime) (memo : Memo) (cache : IO.Ref Projections) (async : AsyncEval)
    (files : Files) (dialogs : Dialogs) (clipboard : Clipboard) (exportPayload : ExportPayload := unavailableExport) : Effects := ⟨clipboard.set, fun m => do
  let pass ← syncPass files dialogs clipboard m exportPayload async.savedOpen
  let (m, changed) ← async.withPicker rt pass
  let busy ← async.workBusy
  let now ← IO.monoMsNow
  let m := if m.stale || busy then m else playbackTick m now
  let (m, cleared) := if m.stale then clearProgress m else (m,false)
  if m.stale then
    async.generation.atomically (modify (·+1))
    async.queued.set (some m)
  let (m, received) ← async.poll m
  let changed := changed || cleared || received || m.stale
  let m := { m with stale := false, viewOrbitChanged := none }
  async.playing.set m.viewPlaying.isSome
  if (← async.task.get).isNone then
    if let some qm ← async.queued.get then
      async.queued.set none
      let running ← startPass rt memo cache qm async.generation (← async.generation.atomically get) async.wake
      async.task.set (some running)
      if running.first.isSome then
        let (m, ready) ← async.poll m
        return if changed || ready then m.emitted else []
  return if changed then m.emitted else []⟩

end Progred.Outside
