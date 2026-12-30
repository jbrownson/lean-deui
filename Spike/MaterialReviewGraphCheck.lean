import Progred.CamExport
import Progred.IdealTimelineRender
import Progred.MaterialReview

/-! Actual ordinary GID authoring and Lean evaluation, independent flat
material witnesses, exact prior fidget source identities/default renderer.
This is not yet a physical native editor event replay. -/
namespace Progred.MaterialReviewGraphCheck
open Progred Lean Builtin CAD CAD.IdealSweep CAD.MaterialReview

def checked {α : Type} : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError e)

def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

def hasText (s part : String) : Bool := decide ((s.splitOn part).length > 1)

def boolValue (b : Bool) : Value := Value.literal Kinds.bool [if b then 1 else 0]

def pointBits (p : Point) : UInt64 × UInt64 × UInt64 :=
  (p.x.toBits,p.y.toBits,p.z.toBits)

def rowBits (rows : Rows) : List (List (UInt64 × UInt64 × UInt64)) :=
  rows.map (List.map pointBits)

def replaceControl (d : Document) (id : CellId) (v : Value) : IO Document := do
  let some old := d.definition? id | throw (IO.userError "Missing actual authored control")
  let .record fields := old | throw (IO.userError "Expected authored value wrapper")
  check (old.kind? == some Kinds.valueWrapper) "Not a value-wrapper control"
  let new := Value.ofKind Kinds.valueWrapper
    ((fields.toList.filter fun (k,_) => k != Kinds.isa && k != Kinds.value) ++ [(Kinds.value,v)])
  return {d with cells := d.cells.insert id new}

def batchAt (plan : MaterialReview.Plan) (i : Nat) : IO (Producer.Observed RestBatch) := do
  let some t := plan.trace[i]? | throw (IO.userError "Missing actual stage")
  let some b := t.batch | throw (IO.userError "Missing actual graph observation")
  return b

def groupAt (batch : RestBatch) (i : Nat) : IO GroupEvidence := do
  let some g := batch.groups[i]? | throw (IO.userError "Missing actual candidate group")
  return g

/-- Resolve the actual explicit capture calls in the stored expression.
The runtime producer must match its exact CellId and stable argument/list
position path, not the displayed function name or execution ordinal. -/
def observationSources (doc : Document) (owner : CellId) : IO (Location × List Location) := do
  let some lambda := doc.definition? owner | throw (IO.userError "Missing actual rest-stage function")
  let some body := lambda.field? Kinds.body | throw (IO.userError "Missing rest-stage body")
  let batchKey := cell! "f57721a3bd5f7356ccaaed3fe93766b0"
  let candidatesKey := cell! "25fd4980a8976a87f670be58c0b2ae12"
  let candidatePathsKey := cell! "5acaf2f54cf59e0434b65603fadae930"
  let observe := cell! "d770530b658843f487f39d662deedd0f"
  let observeValue := cell! "54c7e1209f33493c8cfadb8e283454ec"
  let some capture := body.field? batchKey | throw (IO.userError "Missing explicit batch capture")
  check (capture.field? Kinds.function == some (.cell observe)) "Batch source is not actual observe producer"
  let some batchCall := capture.field? observeValue | throw (IO.userError "Missing observed batch value")
  check (batchCall.field? Kinds.function == some (.cell (cell! "a500dc2bb187b40fc2cb5b472055b1f3")))
    "Capture does not wrap actual observe preceding material call"
  let some (.list candidates) := batchCall.field? candidatesKey
    | throw (IO.userError "Missing stored candidate list")
  let path : TreePath := [.key Kinds.body,.key batchKey]
  let batchLoc : Location := ⟨.cell owner,path⟩
  let mut sources : List Location := []
  for (position,candidate) in candidates.toList do
    let some capture := candidate.field? candidatePathsKey
      | throw (IO.userError "Missing observed candidate path")
    check (candidate.field? Kinds.function == some (.cell (cell! "44a8e01f7236dafe16eb4a5c79433d97")) &&
      capture.field? Kinds.function == some (.cell observe))
      "Candidate source is not an explicit stored observe call"
    sources := sources ++
      [⟨.cell owner,path ++ [.key observeValue,.key candidatesKey,.element position,.key candidatePathsKey]⟩]
  check (sources.length == 2) "Expected two actual distinct candidate capture paths"
  return (batchLoc,sources)

/-- Independent flat sign oracle over the exact prior world capsules. Do
not use the new Snapshot, prepared BVHs, or candidate observation helper.
For small fixture compare the existing full scalar CSG reference at every
point too; fidget uses the flat strict-negative predicate at every point. -/
def flatInside (field : Field) (prior : List BallSweep) (p : Point) : Bool :=
  decide (field.at p ≤ 0) && !prior.any (fun s => decide (s.field p.x p.y p.z < 0))

def referenceRow (field : Field) (prior : List BallSweep) (policy : Sampling)
    (i : Nat) (sweeps : List BallSweep) (alsoScalar : Bool) : IO RowEvidence := do
  let scalar := removeSweeps field prior
  let mut bits := ByteArray.empty
  let mut count := 0
  let mut first : Option Witness := none
  for (s,segment) in sweeps.zipIdx do
    for (t,time) in policy.times.zipIdx do
      for (off,offset) in policy.offsets.zipIdx do
        let a := s.centres.start
        let b := s.centres.stop
        let p : Point := ⟨(a.x+(b.x + (-a.x))*t)+off.x*s.radius,
          (a.y+(b.y + (-a.y))*t)+off.y*s.radius,
          (a.z+(b.z + (-a.z))*t)+off.z*s.radius⟩
        check (boundedPoint p && finite (field.at p) && decide (s.field p.x p.y p.z < 0))
          "Independent candidate probe is not finite strict interior"
        let yes := flatInside field prior p
        if alsoScalar || (segment == 0 && time == 0 && offset == 0) then
          check (yes == decide (scalar.at p ≤ 0)) "Flat sign/scalar reference disagrees"
        bits := bits.push (if yes then 1 else 0)
        if yes then
          count := count+1
          if first.isNone then first := some ⟨segment,time,offset,p⟩
  return ⟨i,bits,count,first⟩

def sameWitness (a b : Option Witness) : Bool :=
  match a,b with
  | none,none => true
  | some x,some y => x.segmentIndex == y.segmentIndex && x.timeIndex == y.timeIndex &&
      x.offsetIndex == y.offsetIndex && pointBits x.point == pointBits y.point
  | _,_ => false

def compareCandidate (field : Field) (prior : List BallSweep) (policy : Sampling)
    (actual : GroupEvidence) (candidate : CAD.SweepGroupAnswer) (source : Location)
    (i : Nat) (alsoScalar : Bool) : IO (OrientedPaths × Float) := do
  let (g,radius) ← checked candidate
  let world ← checked (prepareOriented [(g,radius)])
  let observedWorld ← checked (prepareOriented [(actual.candidate,actual.radius)])
  check (actual.ordinal == i && actual.source == some source &&
    rowBits actual.candidate.rows == rowBits g.rows &&
    actual.radius.toBits == radius.toBits && observedWorld.pack.data == world.pack.data &&
    observedWorld.rowCounts == world.rowCounts) "Actual graph candidate identity/axis/world differs"
  let ref ← world.rows.zipIdx.mapM fun (row,index) => referenceRow field prior policy index row alsoScalar
  check (ref.length == actual.rows.length) "Actual candidate lost row evidence"
  for (x,y) in actual.rows.zip ref do
    check (x.ordinal == y.ordinal && x.tested == y.tested && x.bits.data == y.bits.data &&
      x.witnessed == y.witnessed && sameWitness x.firstWitness y.firstWitness)
      s!"Actual authored sample differs from independent flat prior stock at candidate {i} row {x.ordinal}"
  let selected := (g.rows.zip ref).filterMap fun (row,e) =>
    if e.witnessed > 0 then some row else none
  check (rowBits selected == rowBits (actual.selectedRows .witnessed))
    "Actual selected candidate did not preserve original disconnected rows"
  return (⟨g.axis,selected⟩,radius)

def checkRequest (plan : MaterialReview.Plan) (output : Prelude.LayerOutput) (size : Float)
    (material : String) (resolution : Nat) : IO Unit := do
  let .idealTimeline r := output | throw (IO.userError "Actual graph did not return ordinary ideal timeline request")
  check (Symbolic.exportExpr r.field.expression == Symbolic.exportExpr plan.initial.expression &&
    r.size.toBits == size.toBits && r.material == material && r.resolution == resolution)
    "Preview uses different initial material state or settings"
  let p ← checked (CamReview.prepare r.program)
  check (p.world.pack.data == plan.prepared.world.pack.data &&
    p.world.rowCounts == plan.prepared.world.rowCounts && p.producers == plan.prepared.producers)
    "Preview did not reuse exact authored material review tree/producers"

def graphRoundTrip (doc : Document) : IO Unit := do
  let restored ← checked (← GidText.parse (GidText.writeCompact doc Builtin.library))
  check (restored.root == doc.root && restored.cells.toList == doc.cells.toList)
    "Canonical graph round trip changed authored data/identities"

def reportTexts (v : Value) : IO (String × String) := do
  check (v.field? Kinds.function == some (.cell Layout.column)) "Selected report is not an ordinary layout column"
  let some (.list items) := v.field? Layout.columnChildren | throw (IO.userError "Missing ordinary report values")
  let [(_,a),(_,b)] := items.toList | throw (IO.userError "Unexpected report layout")
  let some summary := (a.field? Layout.faintContent).bind Value.text?
    | throw (IO.userError "Missing authored report text")
  let some detail := (b.field? Layout.faintContent).bind Value.text?
    | throw (IO.userError "Missing authored row evidence text")
  return (summary,detail)

unsafe def evalPlan (rt : Run.Runtime) (d : Document) (id : CellId) : IO MaterialReview.Answer :=
  CamExport.evalAt rt d id [] MaterialReview.Answer (mkConst ``MaterialReview.Answer)

unsafe def evalLayer (rt : Run.Runtime) (d : Document) (id : CellId) : IO Prelude.LayerOutput :=
  CamExport.evalAt rt d id [] Prelude.LayerOutput (mkConst ``Prelude.LayerOutput)

unsafe def evalValue (rt : Run.Runtime) (d : Document) (id : CellId) : IO Value :=
  CamExport.evalAt rt d id [] Value (mkConst ``Value)

unsafe def evalGroup (rt : Run.Runtime) (d : Document) (id : CellId) (args : List Value := []) : IO CAD.SweepGroupAnswer :=
  CamExport.evalAt rt d id args CAD.SweepGroupAnswer (mkConst ``CAD.SweepGroupAnswer)

unsafe def noncube (rt : Run.Runtime) (doc : Document) : IO Unit := do
  graphRoundTrip doc
  let planId := cell! "e99f5d57fd55756990ddef6a836babad"
  let start ← IO.monoMsNow
  let plan ← checked (← evalPlan rt doc planId)
  let planTime := (← IO.monoMsNow)-start
  let field ← CamExport.evalAt rt doc (cell! "9e56516217e397562f01a9f02cd10966") [] Symbolic.Field (mkConst ``Symbolic.Field)
  check (Symbolic.exportExpr field.expression == Symbolic.exportExpr plan.initial.expression)
    "Actual graph initial field changed"
  let rough ← checked (← evalGroup rt doc (cell! "ddd983dc9dce389da1303751ed1f6096"))
  let prior ← checked (prepareOriented [rough])
  let a ← evalGroup rt doc (cell! "bb20d395858b8aa6f277c3a73dd48631")
  let b ← evalGroup rt doc (cell! "09f405bfd41bf5ce5ad53667e9642e28")
  let policy ← CamExport.evalAt rt doc (cell! "166ec5fc2c0c44c21b2db7731cb50909") [] Sampling (mkConst ``Sampling)
  let batch ← batchAt plan 1
  let (batchLoc,sources) ← observationSources doc (cell! "9e16ad6a95b44415f6504aedfd657520")
  let [sourceA,sourceB] := sources | throw (IO.userError "Expected two exact graph candidate sources")
  check (batch.source == some batchLoc &&
    plan.prepared.producers == [([1,0],batchLoc),([1,1],batchLoc)]) "Actual typed graph producer locations missing"
  let ea ← groupAt batch.value 0
  let eb ← groupAt batch.value 1
  let clock ← IO.monoMsNow
  let aa ← compareCandidate field.run prior.sweeps policy ea a sourceA 0 true
  let bb ← compareCandidate field.run prior.sweeps policy eb b sourceB 1 true
  let reference ← checked (prepareOriented [rough,aa,bb])
  check (plan.prepared.world.pack.data == reference.pack.data &&
    plan.prepared.world.rowCounts == #[1,1,1,1] && batch.value.probes == 105 &&
    ea.rows.map (·.witnessed) == [0,21,8,21,0] && eb.rows.map (·.witnessed) == [0])
    "Actual asymmetric graph changed expected independent counts/prefix"
  check ((plan.prepared.spans.bind (·.at? [1])).any (·.span == ⟨1,3⟩))
    "Actual later stage has wrong absolute prefix"
  let oracleTime := (← IO.monoMsNow)-clock
  checkRequest plan (← evalLayer rt doc (cell! "ccb5b27097f245730e8c1584dd7b87f6")) 12 "Aluminum 6061" 96

  let noEarlier ← replaceControl doc (cell! "a8cb76cc521501ee2fca716221c43d23") (boolValue false)
  let noPlan ← checked (← evalPlan rt noEarlier planId)
  let nb ← batchAt noPlan 1
  let na ← groupAt nb.value 0
  let nc ← groupAt nb.value 1
  check (na.rows.map (·.witnessed) == [21,21,21,21,0] &&
    nc.rows.map (·.witnessed) == [21] && noPlan.prepared.world.sweeps.length == 5)
    "Actual earlier graph control failed to recompute later material decision"
  let allDoc ← replaceControl doc (cell! "fae7ce38cc5b44cd8f9f4bc7cb491fe8") (boolValue false)
  let allPlan ← checked (← evalPlan rt allDoc planId)
  let aGroup ← checked a
  let bGroup ← checked b
  let allReference ← checked (prepareOriented [rough,aGroup,bGroup])
  check (allPlan.prepared.world.pack.data == allReference.pack.data &&
    allPlan.prepared.world.rowCounts == allReference.rowCounts)
    "Actual explicit keep-all policy changed ordinary disconnected candidates"
  let reportId := cell! "e9372c041b9fda7f78450cde35aac0c2"
  let off ← evalValue rt doc reportId
  check ((off.field? Layout.faintContent).bind Value.text? ==
    some "Evidence report is off; enable show sample evidence to inspect observations.")
    "Inactive ordinary report defaults changed"
  let reportDoc ← replaceControl doc (cell! "88a254ee63014aa9600885b87c85aade") (boolValue true)
  let (summary,detail) ← reportTexts (← evalValue rt reportDoc reportId)
  check (hasText summary "3/5 rows witnessed" && hasText summary "No witness is not an empty-space" &&
    hasText detail "No material observed at these samples" && hasText detail "21 tested")
    "Actual report lacks explicit no-witness uncertainty/real counts"
  let positive ← replaceControl reportDoc (cell! "51ce0d034457fbe6c3e9c1ccfa339354") (Value.u64 1)
  let (_,positiveText) ← reportTexts (← evalValue rt positive reportId)
  check (hasText positiveText "21/21 probes witnessed material" && hasText positiveText "First witness:")
    "Actual positive evidence report lacks observed witness"
  let invalid ← replaceControl doc (cell! "5cced6285fa99ee3b8b32f88e515138e") (Value.listOf [Value.f64 2])
  match ← evalPlan rt invalid planId with
  | .ok _ => throw (IO.userError "Invalid authored probe policy was accepted")
  | .error e => check (e == "Material witness times must be 1..8 finite samples in [0,1]")
      "Unexpected typed rejection diagnostic"
  match ← evalLayer rt invalid (cell! "ccb5b27097f245730e8c1584dd7b87f6") with
  | .compact (.label _ _ e _ _ :: _) =>
    check (e == "Material witness times must be 1..8 finite samples in [0,1]") "Wrong visible typed failure"
  | _ => throw (IO.userError "Invalid plan did not yield ordinary explicit error graphics")
  let stillOff ← evalValue rt invalid reportId
  check (stillOff == off) "Inactive report changed under invalid material policy"
  IO.println s!"PASS actual asymmetric ordinary GID typed strategy, 105 exact probe bits, source locations, explicit selection and previous-stock controls, visible uncertainty/error, lazy report and graph roundtrip; plan_ms={planTime} oracle_ms={oracleTime}"

/-- The original implicit list uses Position.spread 5. Appending another
implicit element would change all five old keys; the extension explicitly
retains the old keys and puts the optional section after them. -/
def preserveFidget (old doc : Document) : IO Unit := do
  check (doc.cells.toList.length == old.cells.toList.length+20) "Unexpected changed/added original graph cells"
  for (id,v) in old.cells.toList do
    check (doc.definition? id == some v) s!"Original fidget cell changed: {id.hex}"
  let some (.record oroot) := old.root | throw (IO.userError "Missing original fidget root")
  let some (.record nroot) := doc.root | throw (IO.userError "Missing extended fidget root")
  let details := cell! "4a5b6163a1be64d2d25d143e99ae0649"
  check (oroot.toList.filter (fun (k,_) => k != details) ==
    nroot.toList.filter (fun (k,_) => k != details)) "Original default root/interface changed"
  let some (.record od) := (old.root.bind (·.field? details)) | throw (IO.userError "Missing original details")
  let some (.record nd) := (doc.root.bind (·.field? details)) | throw (IO.userError "Missing extended details")
  check (od.toList.filter (fun (k,_) => k != Kinds.sectionBody) ==
    nd.toList.filter (fun (k,_) => k != Kinds.sectionBody)) "Original details record changed"
  let some (.list os) := (Value.record od).field? Kinds.sectionBody | throw (IO.userError "Missing original sections")
  let some (.list ns) := (Value.record nd).field? Kinds.sectionBody | throw (IO.userError "Missing extended sections")
  let xs := os.toList
  let ys := ns.toList
  check (xs.length == 5 && xs.map Prod.fst == Position.spread 5 &&
    ys.length == 6 && ys.take 5 == xs) "Appending optional section moved existing list source positions"
  let some (pos,added) := ys[5]? | throw (IO.userError "Missing optional section")
  check (pos.val == [0xea] &&
    (added.field? Kinds.name).bind Value.text? == some "Optional top material-aware review")
    "Optional section not at the exact new stable Position"
  -- Report is explicitly selected through the ordinary picker. The
  -- default evaluation refers only to a lightweight off definition.
  let some (.list entries) := added.field? Kinds.sectionBody
    | throw (IO.userError "Missing optional authored section body")
  let some (_,report) := entries.toList.getLast? | throw (IO.userError "Missing report evaluation")
  let some expr := report.field? Kinds.expression | throw (IO.userError "Missing report expression")
  check (report.kind? == some Kinds.evaluation &&
    expr.field? Kinds.function == some (.cell (cell! "4888ec6e7cf9e13f5fc87046587aa8fc")))
    "Default fidget report eagerly references expensive material strategy"
  graphRoundTrip doc
  IO.println s!"PASS all {old.cells.toList.length} existing fidget cells/root/interface and 5 existing details Positions exact, 20 optional cells/new Position, inactive report reference, graph roundtrip"

unsafe def defaultFidget (rt : Run.Runtime) (old doc : Document) : IO Unit := do
  let id := cell! "8f5a7c91d8d54b9ea11c570c00001001"
  let .idealTimeline before ← evalLayer rt old id | throw (IO.userError "Original default finish request changed")
  let .idealTimeline after ← evalLayer rt doc id | throw (IO.userError "Extended default finish request changed")
  let first ← checked (CamReview.prepare before.program)
  let second ← checked (CamReview.prepare after.program)
  check (Symbolic.exportExpr before.field.expression == Symbolic.exportExpr after.field.expression &&
    before.size.toBits == after.size.toBits && before.material == after.material &&
    before.resolution == after.resolution && before.resolution == 256 &&
    first.world.pack.data == second.world.pack.data && first.world.rowCounts == second.world.rowCounts &&
    first.producers == second.producers && first.world.sweeps.length == 7776)
    "Original default fidget render/model input changed"
  let start ← IO.monoMsNow
  let some oldRendered ← IdealTimeline.render {} before first.world none (pure true) (fun _ _ _ => pure ()) false false
    | throw (IO.userError "Original default native selected renderer cancelled")
  let oldRaster ← checked oldRendered
  let firstMs := (← IO.monoMsNow)-start
  let start ← IO.monoMsNow
  let some newRendered ← IdealTimeline.render {} after second.world none (pure true) (fun _ _ _ => pure ()) false false
    | throw (IO.userError "Extended default native selected renderer cancelled")
  let newRaster ← checked newRendered
  let secondMs := (← IO.monoMsNow)-start
  check (oldRaster.complete && newRaster.complete && oldRaster.samples == 256*256 &&
    newRaster.samples == oldRaster.samples && oldRaster.bytes.size == 256*256*4 &&
    newRaster.bytes.data == oldRaster.bytes.data)
    "Actual default native final 256x256 raster changed"
  IO.println s!"PASS original default fidget request and actual native full 256x256 RGBA pixels exact; old_render_ms={firstMs} new_render_ms={secondMs} (single parity pair, not performance study)"

unsafe def fidget (rt : Run.Runtime) (doc : Document) : IO Unit := do
  let planId := cell! "bb27b5ea21775f00f8cca901352832b4"
  let begin ← IO.monoMsNow
  let plan ← checked (← evalPlan rt doc planId)
  let planTime := (← IO.monoMsNow)-begin
  let initial ← CamExport.eval rt doc "blankField" [Value.f64 32] Symbolic.Field (mkConst ``Symbolic.Field)
  check (Symbolic.exportExpr initial.expression == Symbolic.exportExpr plan.initial.expression)
    "Actual optional fidget stage uses mismatched initial blank"
  let rough ← CamExport.evalAt rt doc (cell! "bb977d352fe1af5f6f43100e8ad8729d") [] CamReview.AuthoredTree (mkConst ``CamReview.AuthoredTree)
  let roughWorld ← checked (CamReview.prepare (.grouped rough))
  let a ← evalGroup rt doc (cell! "0845bf3a2243dbefb7e03c1f327e86b9") [boolValue false]
  let b ← evalGroup rt doc (cell! "0845bf3a2243dbefb7e03c1f327e86b9") [boolValue true]
  let aGroup ← checked a
  let bGroup ← checked b
  let firstWorld ← checked (prepareOriented [aGroup])
  let prior ← checked (prepareWorldRows (roughWorld.world.rows ++ firstWorld.rows))
  check (roughWorld.world.sweeps.length == 3956 && firstWorld.sweeps.length == 648 &&
    prior.sweeps.length == 4604 && (plan.prepared.world.prefix 4604).pack.data == prior.pack.data)
    "Actual top rough and first finish preceding prefix changed"
  let policy ← CamExport.evalAt rt doc (cell! "87af332c4913497e568b9f23ed2a3d8b") [] Sampling (mkConst ``Sampling)
  let (batchLoc,sources) ← observationSources doc (cell! "004e4f11dde1c0430c60e6defdd91ff0")
  let [sourceA,sourceB] := sources | throw (IO.userError "Missing actual fidget source locations")
  let batch ← batchAt plan 2
  check (batch.source == some batchLoc &&
    plan.prepared.producers.lookup [2,0] == some batchLoc &&
    plan.prepared.producers.lookup [2,1] == some batchLoc &&
    (plan.prepared.spans.bind (·.at? [2])).any (fun s => s.span.first == 4604))
    "Actual optional fidget witness source/absolute prefix missing"
  let ea ← groupAt batch.value 0
  let eb ← groupAt batch.value 1
  let clock ← IO.monoMsNow
  let sa ← compareCandidate initial.run prior.sweeps policy ea a sourceA 0 false
  let sb ← compareCandidate initial.run prior.sweeps policy eb b sourceB 1 false
  let restWorld ← checked (prepareOriented [sa,sb])
  let expected ← checked (prepareWorldRows (prior.rows ++ restWorld.rows))
  check (batch.value.probes == 27216 && ea.rows.all (fun e => e.witnessed == 0) &&
    sa.1.rows.isEmpty && !sb.1.rows.isEmpty &&
    expected.pack.data == plan.prepared.world.pack.data &&
    expected.rowCounts == plan.prepared.world.rowCounts)
    "Actual prior rough/A plus independent B-material witness and geometry parity failed"
  let oracleTime := (← IO.monoMsNow)-clock
  checkRequest plan (← evalLayer rt doc (cell! "acffd37b1dff2179fbb175336a2966e8")) 32 "Aluminum 6061" 256
  let both ← replaceControl doc (cell! "2f2ec081565fce28c7b75d9282dceece") (boolValue true)
  let bothPlan ← checked (← evalPlan rt both planId)
  let bothBatch ← batchAt bothPlan 2
  let ba ← groupAt bothBatch.value 0
  let bb ← groupAt bothBatch.value 1
  let allFinish ← checked (prepareOriented [aGroup,bGroup])
  let bothPrior ← checked (prepareWorldRows (roughWorld.world.rows ++ allFinish.rows))
  let _ ← compareCandidate initial.run bothPrior.sweeps policy ba a sourceA 0 false
  let _ ← compareCandidate initial.run bothPrior.sweeps policy bb b sourceB 1 false
  check (ba.rows.all (fun e => e.witnessed == 0) && bb.rows.all (fun e => e.witnessed == 0) &&
    bothPlan.prepared.world.sweeps.length == 5252 &&
    bothPlan.prepared.world.pack.data == bothPrior.pack.data &&
    (bothPlan.prepared.world.prefix 3956).pack.data == roughWorld.world.pack.data)
    "Actual both-first repeated exact families should have no positive sample witnesses"
  let colored ← replaceControl doc (cell! "a5e30c994ab1b07a6502bfb7c0269b5b") (Value.text "Brass C360")
  let colorPlan ← checked (← evalPlan rt colored planId)
  let colorBatch ← batchAt colorPlan 2
  let ca ← groupAt colorBatch.value 0
  let cb ← groupAt colorBatch.value 1
  check (colorPlan.prepared.world.pack.data == plan.prepared.world.pack.data &&
    ca.rows.map (fun e => e.bits.data) == ea.rows.map (fun e => e.bits.data) &&
    cb.rows.map (fun e => e.bits.data) == eb.rows.map (fun e => e.bits.data))
    "Display material altered actual material-witness strategy"
  let dense ← replaceControl doc (cell! "b7d685c44f722ac5216bfffccbcf6aa4") (Value.u64 8)
  let densePlan ← checked (← evalPlan rt dense planId)
  let denseBatch ← batchAt densePlan 2
  check ((densePlan.prepared.world.prefix 3956).pack.data == roughWorld.world.pack.data &&
    denseBatch.value.probes == 45360 &&
    densePlan.prepared.world.pack.data != plan.prepared.world.pack.data)
    "Actual density edit altered earlier rough prefix or failed to regenerate candidates"
  let off ← evalValue rt doc (cell! "4888ec6e7cf9e13f5fc87046587aa8fc")
  check (((off.field? Layout.faintContent).bind Value.text?).any (fun s => s.startsWith "Material evidence report is off."))
    "Lightweight default report is not visible"
  let (summary,detail) ← reportTexts (← evalValue rt doc (cell! "4b46f0bed1e339235f433cf03309c154"))
  check (hasText summary "No witness is not an empty-space" && hasText detail "No material observed at these samples")
    "Optional actual fidget report lacks uncertainty/observed no-witness"
  let some positive := eb.rows.find? (fun e => decide (e.witnessed > 0))
    | throw (IO.userError "No actual positive B material witness to inspect")
  let positiveGroup ← replaceControl doc (cell! "7935f6b9a39f76d897cdf9976dee64ff") (Value.u64 1)
  let positiveRow ← replaceControl positiveGroup (cell! "73bd8dff7ec9edbb59daab89f39e8476") (Value.u64 positive.ordinal.toUInt64)
  let (_,positiveText) ← reportTexts (← evalValue rt positiveRow (cell! "4b46f0bed1e339235f433cf03309c154"))
  check (hasText positiveText "candidate 1" && hasText positiveText "probes witnessed material" &&
    hasText positiveText "First witness:") "Actual positive B evidence report lacks selected group/row witness"
  IO.println s!"PASS actual optional fidget rough 3956 → first A 648 → sample-witness repeat, selected B rows={sb.1.rows.length}, probes={batch.value.probes}, both-first repeated zero, material/density controls and unchanged rough prefix, source/ordinary renderer request/lazy report; plan_ms={planTime} flat_oracle_ms={oracleTime}"

end Progred.MaterialReviewGraphCheck

unsafe def main (args : List String) : IO Unit := do
  let [baseline] := args | throw (IO.userError "Expected exact original fidget GID path (test-only)")
  let rt ← Progred.Run.Runtime.load
  let first ← Progred.CamExport.readDoc "examples/material-review.gid"
  let old ← Progred.CamExport.readDoc baseline
  let cube ← Progred.CamExport.readDoc "examples/fidget-cube-ideal-timeline.gid"
  Progred.MaterialReviewGraphCheck.noncube rt first
  Progred.MaterialReviewGraphCheck.preserveFidget old cube
  Progred.MaterialReviewGraphCheck.defaultFidget rt old cube
  Progred.MaterialReviewGraphCheck.fidget rt cube
