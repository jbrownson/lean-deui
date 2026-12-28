import Progred.Outside
import Progred.CamExport
import Spike.Script
import Deui.WebWire

/-! The actual bundled graph in the native editor, with real pointer/key
input and ordinary save/open. Explicit queue order is independent of the
automatic prefix and all output remains geometric review only. -/
namespace Progred.SlicingEditorCheck
open Progred Lean Deui

def check (p : Bool) (why : String) : IO Unit := unless p do throw (IO.userError why)

def namedId (doc : Document) (name : String) : IO CellId := do
  match CamExport.uniqueNamedCell doc name with
  | .ok (id,_) => pure id
  | .error e => throw (IO.userError e)

def queueRecord (doc : Document) : IO Value := do
  let kind ← namedId doc "Layer review queue"
  let #[record] := (doc.root.map (Outside.recordsOf kind #[])).getD #[]
    | throw (IO.userError "Expected one actual authored queue")
  pure record

def queueValue (doc : Document) : IO Value := do
  let field ← namedId doc "Layer indices to review"
  let some value := (← queueRecord doc).field? field
    | throw (IO.userError "Expected actual editable queue field")
  pure value

def require (result : Except String α) : IO α :=
  match result with
  | .ok a => pure a
  | .error e => throw (IO.userError e)

def exported (w : Boxed.Window) : String := GidText.write w.m.doc w.m.library

structure Hit where
  text : String
  x : Float
  y : Float
  size : Float

def coord (n : Int) : Float :=
  if n < 0 then -n.natAbs.toFloat else n.natAbs.toFloat

partial def texts (origin : Deui.Point) : Scene → List Hit
  | .group p xs | .clip p xs _ _ => xs.flatMap (texts (origin+p))
  | .shape (.text p _ size _ text) =>
    let p := origin+p
    [⟨text,coord p.x.count,coord p.y.count,size.count.toFloat⟩]
  | _ => []

partial def rasters : Scene → List Raster
  | .group _ xs | .clip _ xs _ _ => xs.flatMap rasters
  | .shape (.raster _ _ _ image) => [image]
  | _ => []

partial def graphicsIn : Node → List Graphic
  | .drawing _ _ layers => layers.filterMap fun
      | .graphic g => some g
      | _ => none
  | .row xs | .column xs | .either xs => xs.flatMap graphicsIn
  | .panes a b => graphicsIn a ++ graphicsIn b
  | .indent a | .center a | .border a | .pad _ a | .disclose _ a => graphicsIn a
  | _ => []

def queueGraphics (w : Boxed.Window) : IO (List Graphic) := do
  let queue ← queueRecord w.m.doc
  let some layout := w.m.layouts.val.findSome? (fun
    | .computed _ v layout => if queue == v then some layout else none
    | _ => none)
    | throw (IO.userError "Current queue projection is absent")
  let some n := Node.read layout | throw (IO.userError "Invalid computed queue layout")
  pure (graphicsIn n)

def graphicRasters (gs : List Graphic) : List ByteArray :=
  gs.filterMap fun
    | .raster _ _ _ _ image _ => some image.rgba
    | _ => none

def queueBytes (w : Boxed.Window) : IO ByteArray := do
  let [b] := graphicRasters (← queueGraphics w)
    | throw (IO.userError "Expected exact queue image")
  pure b

def queueLabel (w : Boxed.Window) (needle : String) : IO Bool :=
  return (← queueGraphics w).any fun
    | .label _ _ t _ _ _ => t.contains needle
    | _ => false

def rowsBits (rows : CAD.Rows) : List (List (UInt64 × UInt64 × UInt64)) :=
  rows.map (List.map fun p => (p.x.toBits,p.y.toBits,p.z.toBits))

unsafe def evaluatedQueue (rt : Run.Runtime) (doc : Document) : IO CAD.PathAnswer := do
  let (id,_) ← require (CamExport.uniqueNamedCell doc "paths for ordered review")
  let .ok (commands,term,_) := Skinny.convert doc Builtin.library (.cell id)
    | throw (IO.userError "Cannot convert the actual authored review strategy")
  let type := Expr.forallE Name.anonymous (mkConst ``Value)
    (mkConst ``CAD.PathAnswer) .default
  let .ok f ← rt.typed (Value → CAD.PathAnswer) type commands term
    | throw (IO.userError "Actual review strategy failed to elaborate")
  pure (f (← queueValue doc))

unsafe def checkReview (rt : Run.Runtime) (w : Boxed.Window) (indices : List Nat) : IO Nat := do
  check ((← require (Prelude.reviewLayerIndices (← queueValue w.m.doc))) == indices)
    "Actual authored queue indices or order changed"
  let got ← evaluatedQueue rt w.m.doc
  if let .error e := got then IO.println s!"Actual queue {indices} error: {e}"
  let actual ← require got
  let mut reference : CAD.Rows := []
  for i in indices do
    let result ← CamExport.eval rt w.m.doc "paths for layer" [Value.u64 i.toUInt64]
      CAD.PathAnswer (mkConst ``CAD.PathAnswer)
    reference := reference ++ (← require result)
  check (rowsBits actual == rowsBits reference) "Queue differs from separate actual layer strategies"
  let expected := Prelude.idealDepositPreview (.ok reference) 12 0.24 128
  let [referenceBytes] := graphicRasters (expected.filterMap Graphic.read)
    | throw (IO.userError "Reference queue preview did not make a raster")
  let actualBytes ← queueBytes w
  check (actualBytes == referenceBytes && (rasters w.scene).any (·.rgba == actualBytes))
    "Current queue image differs from independent composition or is not drawn"
  let orderText := String.intercalate ", " (indices.map toString)
  check (← queueLabel w ("Review order: " ++ orderText)) "Current order not labeled"
  pure actual.length

structure Context where
  async : Outside.AsyncEval
  effects : Outside.Effects
  files : Outside.Files

unsafe def tick (ctx : Context) (w : Boxed.Window) (events : List App.Event := []) :
    IO Boxed.Window := do
  let next ← Outside.batch ctx.effects w (App.batches events)
  let (next,left) ← Outside.given ctx.effects next
  check (!left) "Native selection stranded after additive edit"
  pure next.sent

unsafe def settle (ctx : Context) (initial : Boxed.Window) : IO Boxed.Window := do
  let mut w := initial
  for _ in [:12000] do
    if !(← ctx.async.busy) then return w
    IO.sleep 10
    w ← tick ctx w
  throw (IO.userError "Native additive projection timeout")

unsafe def keys (ctx : Context) (w : Boxed.Window) (s : String) : IO Boxed.Window := do
  let mut w := w
  for e in script s do
    w ← tick ctx w [e]
  pure w

unsafe def editControl (ctx : Context) (w : Boxed.Window)
    (name old next : String) : IO Boxed.Window := do
  let hits := texts ⟨0,0⟩ w.scene
  let some label := hits.find? (·.text == name)
    | throw (IO.userError s!"Control {name} not drawn")
  let some number := hits.find? fun h => h.text == old && h.x ≥ label.x && (h.y-label.y).abs < 2
    | throw (IO.userError s!"Value {old} for {name} not drawn")
  let x := number.x+3
  let y := number.y-number.size/2
  let w ← tick ctx w [.press x y 0 true,.press x y 0 false]
  tick ctx w [.key 97 true 2,.key 97 false 2,.text next,.key 13 true 0,.key 13 false 0]

/-- Actual inline numeric queue elements are ordinary list values, not
hidden time controls. Pick the exact visible occurrence below the queue title. -/
unsafe def editQueueItem (ctx : Context) (w : Boxed.Window)
    (old next : String) (last : Bool := false) : IO Boxed.Window := do
  let hits := texts ⟨0,0⟩ w.scene
  let some title := hits.find? (fun h => h.text.startsWith "Review queue · ")
    | throw (IO.userError "Queue title not drawn")
  let values := hits.filter fun h => h.text == old && h.x ≥ title.x &&
    h.y > title.y+10 && h.y < title.y+40
  let some number := if last then values.getLast? else values.head?
    | throw (IO.userError "Requested visible queue item not drawn")
  let x := number.x+2
  let y := number.y-number.size/2
  let w ← tick ctx w [.press x y 0 true,.press x y 0 false]
  tick ctx w [.key 97 true 2,.key 97 false 2,.text next,.key 13 true 0,.key 13 false 0]

/-- Hit only the actual graph-authored append action, resolved through the
placed drawing's live structural target, not a guessed coordinate. -/
def queueButton (w : Boxed.Window) : IO (Path × Value × Value × Point) := do
  let queueField ← namedId w.m.doc "Layer indices to review"
  let buttons := w.presented.placed.flatMap fun (at_, piece) =>
    piece.fitted.placed.rooms.flatMap fun (mark, origin, _) =>
      match mark with
      | .drawing links => links.filterMap fun link => do
        let .choice path current options := link.target | none
        guard (path.getLast? == some (.key queueField))
        let next ← Choice.next options current
        let point := origin + at_ + link.origin + ⟨link.room.width.half, link.room.height.half⟩
        guard ((Boxed.linkUnder w.presented point).any (fun (target,_,_) => target == link.target))
        let screen := w.origin+point
        guard (screen.x.count ≥ 0 && screen.y.count ≥ 0 &&
          screen.x.count < w.width.count && screen.y.count < w.height.count)
        pure (path,current,next,screen)
      | _ => []
  let [b] := buttons | throw (IO.userError s!"Expected one bound review queue button: {buttons.length}")
  pure b

def snapshot (out : System.FilePath) (name : String) (w : Boxed.Window) : IO Unit := do
  IO.FS.writeFile (out / s!"{name}.scene.json") (WebWire.resetPacket w.scene Editor.paper).compress
  IO.FS.writeFile (out / s!"{name}.gid") (exported w)
  for (r,i) in (rasters w.scene).zipIdx do
    IO.FS.writeBinFile (out / s!"{name}-{i}.rgba") r.rgba

unsafe def run (out : System.FilePath) : IO Unit := do
  IO.FS.createDirAll out
  let doc ← CamExport.readDoc "examples/programmable-slice.gid"
  let rt ← Run.Runtime.load
  let async ← Outside.AsyncEval.new
  let files ← Outside.Files.inMemory
  let effects := Outside.editsAsync rt (← IO.mkRef []) (← IO.mkRef {}) async files
    .none (← Outside.Clipboard.inMemory)
  let ctx : Context := ⟨async,effects,files⟩
  let model : Model := { doc := doc, preset := .all, file := some "review.gid" }
  let initial : Boxed.Window := {m := model.taken, d := ⟨1,1⟩, width := .ofDevice 1440, height := .ofDevice 1500}
  let start ← IO.monoNanosNow
  let w ← settle ctx (← tick ctx initial)
  IO.println s!"Cold native source to settled ms={((← IO.monoNanosNow)-start)/1000000}"
  let original := exported w
  let count0 ← checkReview rt w [0,1]
  let first ← queueBytes w
  let imgs0 := (rasters w.scene).map (·.rgba)
  check (imgs0.length == 2 && imgs0.contains first) "Expected automatic and queue preview images"
  snapshot out "initial" w

  let (path,current,next,screen) ← queueButton w
  let some expected := doc.set path next | throw (IO.userError "Queue target not writable")
  let start ← IO.monoNanosNow
  let a ← tick ctx w [.press (coord screen.x.count) (coord screen.y.count) 0 true,
    .press (coord screen.x.count) (coord screen.y.count) 0 false]
  IO.println s!"Queue click acknowledged ms={((← IO.monoNanosNow)-start)/1000000}"
  check (a.m.doc.root == expected.root && a.m.doc.cells.toList == expected.cells.toList &&
    a.m.undo.length == 1 && a.m.dirty && a.m.at? path == some next && current != next)
    "Queue click did not write exactly one structurally appended field"
  let a ← settle ctx a
  IO.println s!"Queue click settled ms={((← IO.monoNanosNow)-start)/1000000}"
  let count1 ← checkReview rt a [0,1,2]
  let second ← queueBytes a
  check (count1 > count0 && first != second &&
    (imgs0.filter (· != first)).all (fun b => ((rasters a.scene).map (·.rgba)).contains b))
    "Review queue did not alter its own geometry independently of automatic prefix"
  snapshot out "queued" a
  let changed := exported a

  let u ← settle ctx (← keys ctx a "<c-z>")
  check (exported u == original && (← queueBytes u) == first && !u.m.dirty)
    "Undo did not recover exact original graph and queue image"
  let a ← settle ctx (← keys ctx u "<c-s-z>")
  check (exported a == changed && (← queueBytes a) == second) "Redo did not restore queue"
  -- Reverse the queue by editing the actual visible list entries, not by
  -- replacing its document in the harness. Exact rows reorder while the
  -- ideal upper-height union is correctly invariant for the same layers.
  let rev ← settle ctx (← editQueueItem ctx a "0" "2")
  let _ ← checkReview rt rev [2,1,2]
  let rev ← settle ctx (← editQueueItem ctx rev "2" "0" true)
  let reversedRows ← checkReview rt rev [2,1,0]
  check (reversedRows == count1 && (← queueBytes rev) == second && exported rev != changed)
    "Review reversal changed the ideal union or lost explicit ordering"
  snapshot out "reversed" rev
  let rev ← settle ctx (← keys ctx rev "<c-z>")
  let a ← settle ctx (← keys ctx rev "<c-z>")
  check (exported a == changed && (← queueBytes a) == second) "Undo reversal lost exact queue"
  let edited ← settle ctx (← editControl ctx a "hatch spacing · mm" "1.2" "2.4")
  let count2 ← checkReview rt edited [0,1,2]
  check (count2 < count1 && (← queueBytes edited) != second) "Hatch edit did not change actual paths"
  snapshot out "hatch" edited
  let a ← settle ctx (← keys ctx edited "<c-z>")
  check (exported a == changed && (← queueBytes a) == second) "Undo lost exact authored strategy"

  let invalid ← settle ctx (← editControl ctx a "sample layer pitch · mm" "1" "3")
  let bad ← evaluatedQueue rt invalid.m.doc
  check ((match bad with | .error _ => true | _ => false) &&
    (← queueLabel invalid "out-of-range layer") &&
    (graphicRasters (← queueGraphics invalid)).isEmpty)
    "Changing layer count did not reject a now-invalid queue"
  snapshot out "invalid-queue" invalid
  let a ← settle ctx (← keys ctx invalid "<c-z>")
  check (exported a == changed && (← queueBytes a) == second) "Undo did not recover invalid queue"

  let invalidPolicy ← settle ctx (← editControl ctx a "contour policy · centre 0, inside 1, outside 2" "0" "3")
  check ((← queueLabel invalidPolicy "Contour policy") &&
    (graphicRasters (← queueGraphics invalidPolicy)).isEmpty)
    "Invalid contour policy painted stale material"
  let a ← settle ctx (← keys ctx invalidPolicy "<c-z>")
  check (exported a == changed && (← queueBytes a) == second) "Undo did not recover contour policy"

  let saved ← settle ctx (← keys ctx a "<c-s>")
  let .ok raw ← files.read "review.gid" | throw (IO.userError "Ordinary Save did not write")
  check (!saved.m.dirty && raw == changed) "Save did not retain exact graph"
  let reopened ← settle ctx (← keys ctx saved "<c-n> <c-o> review.gid <enter>")
  check (exported reopened == changed && !reopened.m.dirty && reopened.m.undo.isEmpty &&
    (← queueBytes reopened) == second) "Ordinary reopen lost queue graph or exact preview"
  let _ ← checkReview rt reopened [0,1,2]
  snapshot out "reopened" reopened
  IO.println s!"Actual native graph queue: [0,1] {count0} rows → [0,1,2] {count1} rows; spacing edit {count2} rows. Exact independent paths/raster, valid policy, invalid queue, reversed order with identical union, undo/redo/save/open passed."


def inputValue (doc : Document) (name : String) : IO Value := do
  let (_,v) ← require (CamExport.uniqueNamedCell doc name)
  let some value := v.field? Kinds.value | throw (IO.userError s!"Missing input {name}")
  pure value

def floatInput (doc : Document) (name : String) : IO Float := do
  let some x := (← inputValue doc name).f64? | throw (IO.userError s!"Invalid float input {name}")
  pure x

def natInput (doc : Document) (name : String) : IO Nat := do
  let some x := (← inputValue doc name).u64? | throw (IO.userError s!"Invalid whole-number input {name}")
  pure x

def floatListInput (doc : Document) (name : String) : IO (List Float) := do
  let .list items ← inputValue doc name | throw (IO.userError s!"Invalid list input {name}")
  items.toList.mapM fun (_,v) =>
    match v.f64? with
    | some x => pure x
    | none => throw (IO.userError s!"Invalid float element in {name}")

unsafe def thinningField (rt : Run.Runtime) (doc : Document) : IO CAD.Field := do
  let id ← namedId doc "thinning annular field"
  let .ok (commands,term,_) := Skinny.convert doc Builtin.library (.cell id)
    | throw (IO.userError "Cannot convert the actual authored thinning field")
  let .ok f ← rt.typed CAD.Field (mkConst ``CAD.Field) commands term
    | throw (IO.userError "Cannot evaluate the actual authored thinning field")
  pure f

def sliceBits (s : Additive.Slice) :
    Bool × Nat × List (Bool × List (UInt64 × UInt64 × UInt64)) :=
  (s.touchesBoundary,s.contours.branches,
    s.contours.paths.map fun c => (c.closed, c.points.map fun p => (p.x.toBits,p.y.toBits,p.z.toBits)))

/-- Evaluate actual authored schedule and level strategy, then independently
sample each shifted field instead of using the shared lattice. Validate
whole contours, exact row order and actual vector preview. -/
unsafe def checkAdaptiveLayer (rt : Run.Runtime) (w : Boxed.Window)
    (wanted : Nat) : IO (Float × List Nat × Nat) := do
  let doc := w.m.doc
  let selected ← natInput doc "selected layer"
  check (selected == wanted) "Unexpected selected variable sample layer"
  let cuts ← floatListInput doc "layer boundaries · mm"
  let levels ← floatListInput doc "ordered field levels"
  let index ← natInput doc "hatch contour index"
  let extent ← floatInput doc "sample half width · mm"
  let intervals ← natInput doc "grid intervals"
  let policy ← natInput doc "contour policy · centre 0, inside 1, outside 2"
  let spacing ← floatInput doc "hatch spacing · mm"
  let phase ← floatInput doc "hatch phase · mm"
  let angle ← CamExport.eval rt doc "angle for layer" [Value.u64 selected.toUInt64]
    Float (mkConst ``Float)
  let schedule ← require (← CamExport.eval rt doc "authored layer schedule" []
    Additive.LayerScheduleResult (mkConst ``Additive.LayerScheduleResult))
  check (schedule.map (fun s => (s.lower.toBits,s.upper.toBits)) ==
    (cuts.zip cuts.tail).map (fun (lo,hi) => (lo.toBits,hi.toBits))) "Actual explicit schedule lost endpoints"
  let some (lo,hi) := (cuts.zip cuts.tail)[selected]? | throw (IO.userError "Selected layer invalid")
  let z := lo+(hi-lo)/2
  check (schedule[selected]!.sampleZ.toBits == z.toBits) "Actual variable layer midpoint differs"
  let actual ← require (← CamExport.eval rt doc "levels for layer" [Value.u64 selected.toUInt64]
    Additive.LevelSlicesResult (mkConst ``Additive.LevelSlicesResult))
  let f ← thinningField rt doc
  let reference ← levels.mapM fun level => do
    let sample ← require (Additive.squareSliceWith (fun x y z => f x y z-level) extent z intervals policy)
    pure ({level,sample} : Additive.LevelSlice)
  check (actual.map (fun a => (a.level.toBits,sliceBits a.sample)) ==
    reference.map (fun a => (a.level.toBits,sliceBits a.sample))) "Shared actual level set differs from separate sampled reference"
  let some hatchSlice := reference[index]? | throw (IO.userError "Selected hatch level invalid")
  IO.println s!"Selected layer {selected} z={z}: levels {actual.map fun l => (l.level,l.sample.contours.paths.length,l.sample.contours.branches,l.sample.contours.closed,l.sample.touchesBoundary)}; hatch index {index}"
  let filling ← require (Additive.hatch hatchSlice.sample ⟨spacing,angle,phase⟩)
  let actualPaths ← require (← CamExport.eval rt doc "paths for layer" [Value.u64 selected.toUInt64]
    CAD.PathAnswer (mkConst ``CAD.PathAnswer))
  let independent := reference.flatMap (fun l => l.sample.contours.rows) ++ filling
  check (rowsBits actualPaths == rowsBits independent) "Actual level contours and hatch did not preserve row order"
  let expected := (Prelude.levelPathPreview (.ok reference) index (.ok filling)).filterMap Graphic.read
  let some actualDrawing := w.m.layouts.val.findSome? (fun
    | .layer _ _ (.ready shapes) =>
      if shapes.any (fun | .label _ _ t _ _ _ => t.contains "field levels" | _ => false)
      then some shapes else none
    | _ => none)
    | throw (IO.userError "Actual selected field-level drawing missing")
  check (actualDrawing == expected && (texts ⟨0,0⟩ w.scene).any
    (fun h => h.text.contains "field levels" && h.text.contains (toString z)))
    "Actual selected level vector drawing differs from the independent reference or not visible"
  pure (z, actual.map (fun l => l.sample.contours.paths.length), actualPaths.length)

/-- Edit an actual visible numeric list item next to its own wrapper.
The selected path must land in the graph; subsequent exact independent
checks make a wrong same-valued occurrence fail. -/
unsafe def editNamedListItem (ctx : Context) (w : Boxed.Window) (name old next : String) :
    IO Boxed.Window := do
  let hits := texts ⟨0,0⟩ w.scene
  let some label := hits.find? (·.text == name)
    | throw (IO.userError s!"Missing editable authored list {name}")
  let some number := hits.find? (fun h => h.text == old && h.x ≥ label.x &&
    h.y ≥ label.y-2 && h.y ≤ label.y+26)
    | throw (IO.userError s!"Missing visible list value {old} for {name}")
  let x := number.x+2
  let y := number.y-number.size/2
  let w ← tick ctx w [.press x y 0 true,.press x y 0 false]
  tick ctx w [.key 97 true 2,.key 97 false 2,.text next,.key 13 true 0,.key 13 false 0]

unsafe def timedEdit (ctx : Context) (name : String) (action : IO Boxed.Window) :
    IO Boxed.Window := do
  let t ← IO.monoNanosNow
  let pending ← action
  let ack := ((← IO.monoNanosNow)-t)/1000000
  let w ← settle ctx pending
  IO.println s!"Adaptive {name}: ack ms={ack}, settled ms={((← IO.monoNanosNow)-t)/1000000}"
  pure w

unsafe def runAdaptive (out : System.FilePath) : IO Unit := do
  IO.FS.createDirAll out
  let doc ← CamExport.readDoc "examples/adaptive-slice.gid"
  let uniform ← CamExport.readDoc "examples/programmable-slice.gid"
  check (!(doc.cells.toList.any fun (id,_) => uniform.cells.toList.any (·.1 == id)))
    "Independent example shares owned cell identities with the default"
  let rt ← Run.Runtime.load
  let async ← Outside.AsyncEval.new
  let files ← Outside.Files.inMemory
  let effects := Outside.editsAsync rt (← IO.mkRef []) (← IO.mkRef {}) async files
    .none (← Outside.Clipboard.inMemory)
  let ctx : Context := ⟨async,effects,files⟩
  let blank : Boxed.Window := {m := ({doc := {}} : Model).taken, d := ⟨1,1⟩, width := .ofDevice 1440, height := .ofDevice 1700}
  let start ← IO.monoNanosNow
  let initial ← settle ctx (← tick ctx blank)
  -- Actual registered native Examples command, no test-only open mode.
  let w ← settle ctx (← keys ctx initial "<c-s-6>")
  check (w.m.doc.root == doc.root && w.m.doc.cells.toList == doc.cells.toList &&
    w.m.file.isNone && w.m.undo.isEmpty) "Adaptive example menu did not open exact authored document"
  IO.println s!"Native variable example cold settled ms={((← IO.monoNanosNow)-start)/1000000}"
  let initialStats ← checkAdaptiveLayer rt w 4
  let firstRows ← checkReview rt w [0,1]
  let initialGraph := exported w
  snapshot out "initial" w

  let (path,_,next,point) ← queueButton w
  let some expected := doc.set path next | throw (IO.userError "Adaptive queue target not writable")
  let a ← settle ctx (← tick ctx w [.press (coord point.x.count) (coord point.y.count) 0 true,
    .press (coord point.x.count) (coord point.y.count) 0 false])
  check (a.m.doc.root == expected.root && a.m.doc.cells.toList == expected.cells.toList)
    "Actual adaptive queue append changed unexpected data"
  let rows ← checkReview rt a [0,1,4]
  check (rows > firstRows) "Appending selected variable layer did not add review rows"
  let queued := exported a
  let priorBytes ← queueBytes a
  snapshot out "queued" a

  let a ← timedEdit ctx "boundary edit" (editNamedListItem ctx a "layer boundaries · mm" "0.25" "0.5")
  let editedStats ← checkAdaptiveLayer rt a 4
  let _ ← checkReview rt a [0,1,4]
  check (editedStats.1.toBits != initialStats.1.toBits && editedStats.1 == 0.25 &&
    exported a != queued && (← queueBytes a) != priorBytes)
    "Boundary edit did not move this layer and the queue geometry"
  snapshot out "boundaries" a
  let boundaryGraph := exported a

  let a ← timedEdit ctx "field level edit" (editNamedListItem ctx a "ordered field levels" "-0.45" "-0.1")
  check ((← floatListInput a.m.doc "ordered field levels").map Float.toBits ==
    ([0,-0.25,-0.1] : List Float).map Float.toBits) "Level edit did not preserve exact authored order"
  let _ ← checkAdaptiveLayer rt a 4
  let _ ← checkReview rt a [0,1,4]
  snapshot out "levels" a

  -- The edited -0.1 level is at the first layer's field cap. Although
  -- valid at selected layer 4, the complete queue finds an open/degenerate
  -- sampled region. The strict hatch guard must expose that failure, not
  -- silently invent a different set of paths or erase an explicit layer.
  let atCap ← settle ctx (← editControl ctx a "hatch contour index" "1" "2")
  let _ ← checkAdaptiveLayer rt atCap 4
  let capPaths ← evaluatedQueue rt atCap.m.doc
  let capParts ← ([0,1,4] : List Nat).mapM fun i =>
    CamExport.eval rt atCap.m.doc "paths for layer" [Value.u64 i.toUInt64]
      CAD.PathAnswer (mkConst ``CAD.PathAnswer)
  -- A cap tie is sensitive to the host Float arithmetic. Compare the
  -- queue to independently evaluated actual per-layer strategies on this
  -- host, rather than assert an architecture-independent topology for it.
  match capPaths, Additive.collectPaths capParts with
  | .error actual, .error expected =>
    check (actual == expected && (← queueLabel atCap actual) &&
      (graphicRasters (← queueGraphics atCap)).isEmpty)
      "Degenerate field-cap review did not fail visibly"
    IO.println s!"Cap-level review on this host rejected: {actual}"
  | .ok actual, .ok expected =>
    check (rowsBits actual == rowsBits expected) "Cap-level review differs from independent paths"
    let _ ← checkReview rt atCap [0,1,4]
    IO.println "Cap-level review on this host has closed sampled contours."
  | _,_ => throw (IO.userError "Cap-level queue changed independent strategy validity")
  snapshot out "strict-hatch" atCap
  let a ← settle ctx (← keys ctx atCap "<c-z>")
  let a ← settle ctx (← keys ctx a "<c-z>")
  check (exported a == boundaryGraph) "Undo altered boundary/level identities"
  -- The original deepest field level is valid or empty on the queued
  -- layers; choosing it is distinct from the prior cap coincidence.
  let a ← settle ctx (← editControl ctx a "hatch contour index" "1" "2")
  let _ ← checkAdaptiveLayer rt a 4
  let _ ← checkReview rt a [0,1,4]
  snapshot out "hatch-level" a
  let a ← settle ctx (← editControl ctx a "hatch contour index" "2" "1")
  let a ← settle ctx (← editControl ctx a "selected layer" "4" "6")
  let thin ← checkAdaptiveLayer rt a 6
  snapshot out "thin" a
  let beforeGrid := exported a
  let a ← timedEdit ctx "grid 96→160" (editControl ctx a "grid intervals" "96" "160")
  let refined ← checkAdaptiveLayer rt a 6
  snapshot out "refined" a
  IO.println s!"Thin upper layer z={thin.1}, 96-grid contours {thin.2.1}, rows {thin.2.2}; 160-grid contours {refined.2.1}, rows {refined.2.2}"
  let a ← timedEdit ctx "grid 160→256" (editControl ctx a "grid intervals" "160" "256")
  let finest ← checkAdaptiveLayer rt a 6
  snapshot out "finest" a
  IO.println s!"256-grid observed contours {finest.2.1}, rows {finest.2.2}; no unsampled topology guarantee."
  let a ← settle ctx (← keys ctx a "<c-z>")
  let finalGraph := exported a
  let finalBytes ← queueBytes a
  let undo ← settle ctx (← keys ctx a "<c-z>")
  check (exported undo == beforeGrid) "Undo grid lost authored variable strategy"
  let a ← settle ctx (← keys ctx undo "<c-s-z>")
  check (exported a == finalGraph && (← queueBytes a) == finalBytes) "Redo grid lost exact result"
  let invalid ← settle ctx (← editNamedListItem ctx a "layer boundaries · mm" "0.5" "0")
  check ((texts ⟨0,0⟩ invalid.scene).any (fun h => h.text.contains "strictly increasing") &&
    (graphicRasters (← queueGraphics invalid)).isEmpty)
    "Non-increasing explicit boundaries did not reject actual selected and review outputs"
  snapshot out "invalid" invalid
  let a ← settle ctx (← keys ctx invalid "<c-z>")
  check (exported a == finalGraph && (← queueBytes a) == finalBytes) "Undo invalid schedule did not recover exact graph"
  let saved ← settle ctx (← keys ctx a "<c-s> <enter>")
  let .ok raw ← files.read "untitled.gid" | throw (IO.userError "Actual adaptive Save did not write")
  check (raw == finalGraph && !saved.m.dirty) "Adaptive Save lost exact graph"
  let reopened ← settle ctx (← keys ctx saved "<c-n> <c-o> untitled.gid <enter>")
  check (exported reopened == finalGraph && !reopened.m.dirty && reopened.m.undo.isEmpty &&
    (← queueBytes reopened) == finalBytes && finalGraph != initialGraph)
    "Ordinary adaptive reopen lost exact source or review preview"
  let _ ← checkAdaptiveLayer rt reopened 6
  snapshot out "reopened" reopened
  IO.println s!"Native explicit boundary and field-level edit, hatch choice, grid refinement, queue {firstRows}→{rows} rows, exact selected vector and independent contour references, invalid boundary, undo/redo/save/open passed."

/-- Independent parameter selection and separate shifted-field reference.
The selected drawing is derived from exactly that observed value, not
an extra global hatch policy. -/
unsafe def checkStrategyLayer (rt : Run.Runtime) (w : Boxed.Window)
    (i : Nat) (selected : Bool := false) : IO CAD.Rows := do
  let doc := w.m.doc
  let late := i ≥ (← natInput doc "late strategy begins at layer")
  let label := if late then "late" else "early"
  let levels ← floatListInput doc (label ++ " field levels")
  let hatchIndex ← natInput doc (label ++ " hatch contour index")
  let spacing ← floatInput doc (label ++ " hatch spacing · mm")
  let base ← floatInput doc "base hatch angle · rad"
  let delta ← floatInput doc "alternate angle delta · rad"
  let basePhase ← floatInput doc "base hatch phase · mm"
  let phaseDelta ← floatInput doc "odd layer phase shift · mm"
  let angle := if i % 2 == 0 then base else base+delta
  let phase := if i % 2 == 0 then basePhase else basePhase+phaseDelta
  let intervals ← natInput doc "grid intervals"
  let policy ← natInput doc "contour policy · centre 0, inside 1, outside 2"
  let extent ← floatInput doc "sample half width · mm"
  let cuts ← floatListInput doc "layer boundaries · mm"
  let some (lo,hi) := (cuts.zip cuts.tail)[i]? | throw (IO.userError "Invalid strategy layer")
  let z := lo+(hi-lo)/2
  let actual ← require (← CamExport.eval rt doc "strategy for layer" [Value.u64 i.toUInt64]
    Additive.LayerStrategyResult (mkConst ``Additive.LayerStrategyResult))
  let p ← require (Additive.ContourPolicy.ofNat policy)
  check (actual.levels.map Float.toBits == levels.map Float.toBits && actual.hatchIndex == hatchIndex &&
    actual.hatch.spacing.toBits == spacing.toBits && actual.hatch.angle.toBits == angle.toBits &&
    actual.hatch.phase.toBits == phase.toBits && actual.intervals == intervals && actual.policy == p)
    "Actual graph-authored strategy differs from independent branch and parity calculation"
  let observation ← require (← CamExport.eval rt doc "observation for layer" [Value.u64 i.toUInt64]
    Additive.LayerObservationResult (mkConst ``Additive.LayerObservationResult))
  check (observation.slab.lower.toBits == lo.toBits && observation.slab.upper.toBits == hi.toBits &&
    observation.slab.sampleZ.toBits == z.toBits) "Observed slab differs from authored boundaries"
  let f ← thinningField rt doc
  let reference ← levels.mapM fun level => do
    let sample ← require (Additive.squareSliceWith (fun x y z => f x y z-level) extent z intervals policy)
    pure ({level,sample} : Additive.LevelSlice)
  check (observation.levels.map (fun a => (a.level.toBits,sliceBits a.sample)) ==
    reference.map (fun a => (a.level.toBits,sliceBits a.sample))) "Per-layer shared samples differ from independently shifted contours"
  let some chosen := reference[hatchIndex]? | throw (IO.userError "Invalid reference hatch")
  let filling ← require (Additive.hatch chosen.sample ⟨spacing,angle,phase⟩)
  check (rowsBits (← require observation.hatchPaths) == rowsBits filling)
    "Observation hatch differs from independent hatch"
  let rows ← require (← CamExport.eval rt doc "paths for layer" [Value.u64 i.toUInt64]
    CAD.PathAnswer (mkConst ``CAD.PathAnswer))
  check (rowsBits rows == rowsBits (reference.flatMap (·.sample.contours.rows) ++ filling))
    "Actual authored layer paths differ from independent ordered contour/hatch"
  if selected then
    let expected := (Prelude.observedLayerPreview (.ok ⟨actual,⟨lo,hi,z⟩,reference,.ok filling⟩)).filterMap Graphic.read
    let some drawing := w.m.layouts.val.findSome? (fun
      | .layer _ _ (.ready shapes) =>
        if shapes.any (fun | .label _ _ t _ _ _ => t.contains "field levels" | _ => false)
        then some shapes else none
      | _ => none)
      | throw (IO.userError "Selected actual observation drawing missing")
    check (drawing == expected && (texts ⟨0,0⟩ w.scene).any (fun h =>
      h.text.contains (s!"Spacing {spacing} mm · phase {phase} mm")))
      "Selected actual preview does not show independent observation and active strategy"
  IO.println s!"Layer {i}: {label}, z={z}, levels={levels}, hatch={hatchIndex}, spacing={spacing}, angle={angle}, phase={phase}, rows={rows.length}"
  pure rows

unsafe def runStrategy (out : System.FilePath) : IO Unit := do
  IO.FS.createDirAll out
  let doc ← CamExport.readDoc "examples/layer-strategy.gid"
  for name in ["examples/adaptive-slice.gid","examples/programmable-slice.gid"] do
    let other ← CamExport.readDoc name
    check (!(doc.cells.toList.any fun (id,_) => other.cells.toList.any (·.1 == id)))
      "Independent strategy example reuses document-owned identities"
  let rt ← Run.Runtime.load
  let async ← Outside.AsyncEval.new
  let files ← Outside.Files.inMemory
  let effects := Outside.editsAsync rt (← IO.mkRef []) (← IO.mkRef {}) async files
    .none (← Outside.Clipboard.inMemory)
  let ctx : Context := ⟨async,effects,files⟩
  let blank : Boxed.Window := {m := ({doc := {}} : Model).taken, d := ⟨1,1⟩, width := .ofDevice 1440, height := .ofDevice 1900}
  let start ← IO.monoNanosNow
  let w ← settle ctx (← keys ctx (← settle ctx (← tick ctx blank)) "<c-s-5>")
  check (w.m.doc.root == doc.root && w.m.doc.cells.toList == doc.cells.toList && w.m.file.isNone &&
    w.m.undo.isEmpty) "Per-layer native example did not open exact document via normal command"
  IO.println s!"Native per-layer strategy cold settled ms={((← IO.monoNanosNow)-start)/1000000}"
  let early0 ← checkStrategyLayer rt w 0
  let early1 ← checkStrategyLayer rt w 1
  let late4 ← checkStrategyLayer rt w 4 true
  let first ← checkReview rt w [0,1]
  snapshot out "late-initial" w
  let (path,_,next,point) ← queueButton w
  let some expected := doc.set path next | throw (IO.userError "Per-layer queue target not writable")
  let w ← settle ctx (← tick ctx w [.press (coord point.x.count) (coord point.y.count) 0 true,
    .press (coord point.x.count) (coord point.y.count) 0 false])
  check (w.m.doc.root == expected.root && w.m.doc.cells.toList == expected.cells.toList)
    "Actual queue append changed unexpected graph fields"
  let queued ← checkReview rt w [0,1,4]
  check (queued == first+late4.length) "Actual queue lost late strategy rows"
  snapshot out "queued" w
  let w ← timedEdit ctx "late spacing" (editControl ctx w "late hatch spacing · mm" "0.75" "1.5")
  let moreSparse ← checkStrategyLayer rt w 4 true
  check (moreSparse.length < late4.length &&
    rowsBits (← checkStrategyLayer rt w 0) == rowsBits early0 &&
    rowsBits (← checkStrategyLayer rt w 1) == rowsBits early1)
    "Changing late spacing altered early strategy or failed to reduce late rows"
  let sparseQueue ← checkReview rt w [0,1,4]
  snapshot out "late-spacing" w
  let w ← timedEdit ctx "late contour levels" (editNamedListItem ctx w "late field levels" "-0.2" "-0.35")
  let newLevels ← checkStrategyLayer rt w 4 true
  check (rowsBits newLevels != rowsBits moreSparse &&
    rowsBits (← checkStrategyLayer rt w 0) == rowsBits early0) "Late contour edits changed earlier strategy or had no effect"
  let _ ← checkReview rt w [0,1,4]
  snapshot out "late-levels" w
  let w ← settle ctx (← editControl ctx w "late hatch contour index" "1" "2")
  let _ ← checkStrategyLayer rt w 4 true
  let _ ← checkReview rt w [0,1,4]
  snapshot out "late-hatch" w
  let w ← settle ctx (← editControl ctx w "selected layer" "4" "1")
  let _ ← checkStrategyLayer rt w 1 true
  snapshot out "early-selected" w
  let lateBeforePhase ← checkStrategyLayer rt w 4
  let w ← timedEdit ctx "odd phase" (editControl ctx w "odd layer phase shift · mm" "0.15" "0.35")
  let altered1 ← checkStrategyLayer rt w 1 true
  check (rowsBits altered1 != rowsBits early1 && rowsBits (← checkStrategyLayer rt w 0) == rowsBits early0 &&
    rowsBits (← checkStrategyLayer rt w 4) == rowsBits lateBeforePhase)
    "Odd phase did not isolate the affected layer strategy"
  let _ ← checkReview rt w [0,1,4]
  snapshot out "early-phase" w
  let w ← timedEdit ctx "odd angle delta" (editControl ctx w "alternate angle delta · rad" "1.5707963267948966" "0.8")
  let rotated1 ← checkStrategyLayer rt w 1 true
  check (rowsBits rotated1 != rowsBits altered1 && rowsBits (← checkStrategyLayer rt w 0) == rowsBits early0 &&
    rowsBits (← checkStrategyLayer rt w 4) == rowsBits lateBeforePhase)
    "Odd angle did not isolate the affected layer strategy"
  let _ ← checkReview rt w [0,1,4]
  snapshot out "early-angle" w
  let w ← settle ctx (← editControl ctx w "selected layer" "1" "4")
  let finalGraph := exported w
  let finalBytes ← queueBytes w
  let invalid ← settle ctx (← editControl ctx w "late hatch spacing · mm" "1.5" "0")
  check ((texts ⟨0,0⟩ invalid.scene).any (fun h => h.text.contains "hatch spacing, angle or phase is invalid") &&
    (graphicRasters (← queueGraphics invalid)).isEmpty &&
    rowsBits (← checkStrategyLayer rt invalid 0) == rowsBits early0)
    "Invalid late strategy failed to reject selected/queue preview or affected valid early branch"
  snapshot out "invalid-late" invalid
  let w ← settle ctx (← keys ctx invalid "<c-z>")
  check (exported w == finalGraph && (← queueBytes w) == finalBytes) "Undo failed to restore exact strategy"
  let w ← settle ctx (← editControl ctx w "late strategy begins at layer" "4" "5")
  let moved ← checkStrategyLayer rt w 4 true
  check (rowsBits moved != rowsBits lateBeforePhase) "Moving split did not change the selected layer strategy"
  let _ ← checkReview rt w [0,1,4]
  snapshot out "moved-split" w
  let changedGraph := exported w
  let changedBytes ← queueBytes w
  let undo ← settle ctx (← keys ctx w "<c-z>")
  check (exported undo == finalGraph && (← queueBytes undo) == finalBytes) "Undo split lost exact strategy"
  let redo ← settle ctx (← keys ctx undo "<c-s-z>")
  check (exported redo == changedGraph && (← queueBytes redo) == changedBytes) "Redo split lost exact strategy"
  let saved ← settle ctx (← keys ctx redo "<c-s> <enter>")
  let .ok raw ← files.read "untitled.gid" | throw (IO.userError "Actual strategy Save did not write")
  check (raw == changedGraph && !saved.m.dirty) "Strategy Save lost exact graph"
  let reopened ← settle ctx (← keys ctx saved "<c-n> <c-o> untitled.gid <enter>")
  check (exported reopened == changedGraph && !reopened.m.dirty && reopened.m.undo.isEmpty &&
    (← queueBytes reopened) == changedBytes) "Ordinary strategy reopen lost exact graph or review geometry"
  let _ ← checkStrategyLayer rt reopened 4 true
  snapshot out "reopened" reopened
  IO.println s!"Actual native per-layer strategy, independent contour/hatch reference, queue {first}→{queued}→{sparseQueue}, late-only edits, odd phase, split, rejection, undo/redo/save/open passed."

structure RegionPaths where
  outer : CAD.Rows
  left : CAD.Rows
  right : CAD.Rows

/-- Independent half-plane masks applied after shifting the part field.
The actual graph functions must retain all separately sampled row bits,
the positive gap bounds, and the exact authored group order. -/
unsafe def checkRegionLayer (rt : Run.Runtime) (w : Boxed.Window)
    (i : Nat) (selected : Bool := false) : IO RegionPaths := do
  let doc := w.m.doc
  let f ← thinningField rt doc
  let cuts ← floatListInput doc "layer boundaries · mm"
  let some (lo,hi) := (cuts.zip cuts.tail)[i]? | throw (IO.userError "Bad spatial sample layer")
  let z := lo+(hi-lo)/2
  let extent ← floatInput doc "sample half width · mm"
  let intervals ← natInput doc "grid intervals"
  let policy ← natInput doc "contour policy · centre 0, inside 1, outside 2"
  let levels ← floatListInput doc "outer contour field levels"
  let level ← floatInput doc "regional hatch field level"
  let split ← floatInput doc "region split x · mm"
  let gap ← floatInput doc "intentional hatch gap · mm"
  let leftLimit := split-gap/2
  let rightLimit := split+gap/2
  let leftField : CAD.Field := fun x y z => max (f x y z-level) (x-leftLimit)
  let rightField : CAD.Field := fun x y z => max (f x y z-level) (rightLimit-x)
  let referenceOuter ← levels.mapM fun l => do
    let sample ← require (Additive.squareSliceWith (fun x y z => f x y z-l) extent z intervals policy)
    pure sample.contours.rows
  let outer := referenceOuter.flatten
  let leftPlane ← require (Additive.squareSliceWith leftField extent z intervals policy)
  let rightPlane ← require (Additive.squareSliceWith rightField extent z intervals policy)
  let hatchFor (side : String) : IO Additive.Hatch := do
    let spacing ← floatInput doc (side ++ " hatch spacing · mm")
    let angle ← floatInput doc (side ++ " hatch angle · rad")
    let phase ← floatInput doc (side ++ " hatch phase · mm")
    pure ⟨spacing,angle,phase⟩
  let left ← require (Additive.hatch leftPlane (← hatchFor "left"))
  let right ← require (Additive.hatch rightPlane (← hatchFor "right"))
  for (name,expected) in [("outer contour paths for layer",outer),
      ("left hatch paths for layer",left),("right hatch paths for layer",right)] do
    let actual ← require (← CamExport.eval rt doc name [Value.u64 i.toUInt64]
      CAD.PathAnswer (mkConst ``CAD.PathAnswer))
    check (rowsBits actual == rowsBits expected) s!"Actual authored {name} differs from independent sampled reference"
  check (left.all (fun row => row.all (fun p => p.x ≤ leftLimit+1e-10)) &&
    right.all (fun row => row.all (fun p => p.x ≥ rightLimit-1e-10)))
    "Actual masked hatch crossed the intentional geometric gap"
  let order ← natInput doc "hatch order · left 0, right 1"
  let groups := (if order == 0 then [outer,left,right] else [outer,right,left]).map (fun r => (.ok r : CAD.PathAnswer))
  let names := if order == 0 then ["Outer contours","Left hatch","Right hatch"]
    else ["Outer contours","Right hatch","Left hatch"]
  let all ← require (← CamExport.eval rt doc "paths for layer" [Value.u64 i.toUInt64]
    CAD.PathAnswer (mkConst ``CAD.PathAnswer))
  check (rowsBits all == rowsBits (if order == 0 then outer++left++right else outer++right++left))
    "Authored group order changed row identity, geometry or disconnection"
  if selected then
    let expected := (Prelude.planarPathGroupsPreview groups names extent).filterMap Graphic.read
    let some drawing := w.m.layouts.val.findSome? (fun
      | .layer _ _ (.ready shapes) =>
        if shapes.any (fun | .label _ _ t _ _ _ => t.contains "ordered groups" | _ => false)
        then some shapes else none
      | _ => none)
      | throw (IO.userError "Selected actual ordered groups drawing missing")
    let titlePrefix := if order == 0 then "2. Left hatch" else "2. Right hatch"
    check (drawing == expected && (texts ⟨0,0⟩ w.scene).any (fun h => h.text.startsWith titlePrefix))
      "Selected exact drawing did not show actual independent group order"
  IO.println s!"Layer {i} z={z}: gap [{leftLimit},{rightLimit}], groups {outer.length}/{left.length}/{right.length}, order={order}"
  pure ⟨outer,left,right⟩

unsafe def runRegion (out : System.FilePath) : IO Unit := do
  IO.FS.createDirAll out
  let doc ← CamExport.readDoc "examples/region-strategy.gid"
  for name in ["examples/layer-strategy.gid","examples/adaptive-slice.gid","examples/programmable-slice.gid"] do
    let other ← CamExport.readDoc name
    check (!(doc.cells.toList.any fun (id,_) => other.cells.toList.any (·.1 == id)))
      "Spatial strategy example reuses document-owned identities"
  let badNames := Prelude.planarPathGroupsPreview [(.ok [] : CAD.PathAnswer)] [] 5
  check ((badNames.filterMap Graphic.read).any (fun
    | .label _ _ t _ _ _ => t.contains "Name each ordered path group"
    | _ => false)) "Group projection accepted a missing label"
  let rt ← Run.Runtime.load
  let async ← Outside.AsyncEval.new
  let files ← Outside.Files.inMemory
  let effects := Outside.editsAsync rt (← IO.mkRef []) (← IO.mkRef {}) async files
    .none (← Outside.Clipboard.inMemory)
  let ctx : Context := ⟨async,effects,files⟩
  let blank : Boxed.Window := {m := ({doc := {}} : Model).taken, d := ⟨1,1⟩, width := .ofDevice 1440, height := .ofDevice 1900}
  let start ← IO.monoNanosNow
  let w ← settle ctx (← keys ctx (← settle ctx (← tick ctx blank)) "<c-s-4>")
  check (w.m.doc.root == doc.root && w.m.doc.cells.toList == doc.cells.toList &&
    w.m.file.isNone && w.m.undo.isEmpty) "Spatial example did not open through normal registered native command"
  IO.println s!"Native spatial strategy cold settled ms={((← IO.monoNanosNow)-start)/1000000}"
  let original ← checkRegionLayer rt w 4 true
  let _ ← checkRegionLayer rt w 1
  check (!original.left.isEmpty && !original.right.isEmpty && !original.outer.isEmpty)
    "Spatial example failed to exercise two disjoint populated regions"
  let first ← checkReview rt w [0,1]
  snapshot out "initial" w
  let (path,_,next,point) ← queueButton w
  let some expected := doc.set path next | throw (IO.userError "Spatial queue target not writable")
  let w ← settle ctx (← tick ctx w [.press (coord point.x.count) (coord point.y.count) 0 true,
    .press (coord point.x.count) (coord point.y.count) 0 false])
  check (w.m.doc.root == expected.root && w.m.doc.cells.toList == expected.cells.toList)
    "Actual queue append changed unexpected graph data"
  let queued ← checkReview rt w [0,1,4]
  check (queued == first+original.outer.length+original.left.length+original.right.length)
    "Queue lost independent spatial groups"
  snapshot out "queued" w
  let w ← timedEdit ctx "left density" (editControl ctx w "left hatch spacing · mm" "0.85" "1.7")
  let dens ← checkRegionLayer rt w 4 true
  check (dens.left.length < original.left.length && rowsBits dens.right == rowsBits original.right &&
    rowsBits dens.outer == rowsBits original.outer)
    "Changing only left spacing unexpectedly altered other groups"
  let sparse ← checkReview rt w [0,1,4]
  snapshot out "left-spacing" w
  let w ← timedEdit ctx "left direction" (editControl ctx w "left hatch angle · rad" "0" "0.7")
  let angle ← checkRegionLayer rt w 4 true
  check (rowsBits angle.left != rowsBits dens.left && rowsBits angle.right == rowsBits dens.right &&
    rowsBits angle.outer == rowsBits dens.outer) "Left angle edit changed unrelated groups"
  let _ ← checkReview rt w [0,1,4]
  snapshot out "left-angle" w
  let w ← timedEdit ctx "right phase" (editControl ctx w "right hatch phase · mm" "0.25" "0.55")
  let phase ← checkRegionLayer rt w 4 true
  check (rowsBits phase.right != rowsBits angle.right && rowsBits phase.left == rowsBits angle.left &&
    rowsBits phase.outer == rowsBits angle.outer) "Right phase edit changed unrelated groups"
  let _ ← checkReview rt w [0,1,4]
  snapshot out "right-phase" w
  let w ← timedEdit ctx "mask boundary" (editControl ctx w "region split x · mm" "0" "1")
  let shifted ← checkRegionLayer rt w 4 true
  check (rowsBits shifted.outer == rowsBits phase.outer && rowsBits shifted.left != rowsBits phase.left &&
    rowsBits shifted.right != rowsBits phase.right) "Explicit mask split did not reclip both groups independently"
  let _ ← checkReview rt w [0,1,4]
  snapshot out "shifted-mask" w
  let w ← timedEdit ctx "mask gap" (editControl ctx w "intentional hatch gap · mm" "1" "2")
  let narrow ← checkRegionLayer rt w 4 true
  -- A positive change in the mask need not change paths if no hatch line
  -- crosses the newly excluded strip. Compare exact independent references,
  -- not an assumption that every edit must change all outputs.
  check (rowsBits narrow.outer == rowsBits shifted.outer && rowsBits narrow.left != rowsBits shifted.left)
    "Widening the gap unexpectedly changed outer contours or did not reclip left"
  IO.println s!"Small gap edit: right path bits changed={rowsBits narrow.right != rowsBits shifted.right}"
  let _ ← checkReview rt w [0,1,4]
  snapshot out "small-wider-gap" w
  let w ← timedEdit ctx "larger mask gap" (editControl ctx w "intentional hatch gap · mm" "2" "6")
  let widened ← checkRegionLayer rt w 4 true
  check (rowsBits widened.outer == rowsBits shifted.outer && rowsBits widened.left != rowsBits narrow.left &&
    rowsBits widened.right != rowsBits narrow.right) "Larger gap failed to reclip actual masked paths"
  let _ ← checkReview rt w [0,1,4]
  snapshot out "wider-gap" w
  let preOrder := exported w
  let preImage ← queueBytes w
  let forward ← require (← evaluatedQueue rt w.m.doc)
  let w ← settle ctx (← editControl ctx w "hatch order · left 0, right 1" "0" "1")
  let ordered ← checkRegionLayer rt w 4 true
  let reverse ← require (← evaluatedQueue rt w.m.doc)
  let _ ← checkReview rt w [0,1,4]
  check (rowsBits ordered.outer == rowsBits widened.outer && rowsBits ordered.left == rowsBits widened.left &&
    rowsBits ordered.right == rowsBits widened.right && rowsBits forward != rowsBits reverse &&
    (← queueBytes w) == preImage) "Reordering groups changed independent geometry or geometric union"
  let finalGraph := exported w
  snapshot out "reordered" w
  let undo ← settle ctx (← keys ctx w "<c-z>")
  check (exported undo == preOrder && (← queueBytes undo) == preImage) "Undo order did not restore exact graph"
  let w ← settle ctx (← keys ctx undo "<c-s-z>")
  check (exported w == finalGraph && (← queueBytes w) == preImage) "Redo order did not restore exact graph"
  let invalid ← settle ctx (← editControl ctx w "intentional hatch gap · mm" "6" "-1")
  check ((texts ⟨0,0⟩ invalid.scene).any (fun h => h.text.contains "Region gap must be positive") &&
    (graphicRasters (← queueGraphics invalid)).isEmpty)
    "Invalid region mask did not reject actual selected and queued preview"
  let outerStill ← require (← CamExport.eval rt invalid.m.doc "outer contour paths for layer" [Value.u64 4]
    CAD.PathAnswer (mkConst ``CAD.PathAnswer))
  check (rowsBits outerStill == rowsBits ordered.outer) "Invalid region mask erased independent contours"
  snapshot out "invalid-gap" invalid
  let w ← settle ctx (← keys ctx invalid "<c-z>")
  let invalidOrder ← settle ctx (← editControl ctx w "hatch order · left 0, right 1" "1" "2")
  check ((texts ⟨0,0⟩ invalidOrder.scene).any (fun h => h.text.contains "Hatch order must be 0 or 1") &&
    (graphicRasters (← queueGraphics invalidOrder)).isEmpty) "Invalid authored order silently coerced"
  snapshot out "invalid-order" invalidOrder
  let w ← settle ctx (← keys ctx invalidOrder "<c-z>")
  check (exported w == finalGraph && (← queueBytes w) == preImage)
    "Recovering invalid spatial strategy lost exact graph or queue"
  let saved ← settle ctx (← keys ctx w "<c-s> <enter>")
  let .ok raw ← files.read "untitled.gid" | throw (IO.userError "Actual spatial Save did not write")
  check (raw == finalGraph && !saved.m.dirty) "Spatial Save lost exact graph"
  let reopened ← settle ctx (← keys ctx saved "<c-n> <c-o> untitled.gid <enter>")
  check (exported reopened == finalGraph && !reopened.m.dirty && reopened.m.undo.isEmpty &&
    (← queueBytes reopened) == preImage) "Spatial ordinary reopen lost exact source/geometry"
  let _ ← checkRegionLayer rt reopened 4 true
  snapshot out "reopened" reopened
  IO.println s!"Actual native spatial groups, independent region-clipped hatch/contours/boundary, queue {first}→{queued}→{sparse}, isolated edits, order, invalid masks, undo/redo/save/open passed."

structure ClearancePaths where
  nominal : CAD.Rows
  outer : CAD.Rows
  inner : CAD.Rows
  hatch : CAD.Rows
  intrusions : Nat

/-- Ordinary graph functions must retain nominal geometry, keep an
independent outer path, and vary only the ideal target band. Check
analytic tangent polygon chord radius, separate hatch samples and
segment-circle overlap, as well as the selected real native raster. -/
unsafe def checkClearanceLayer (rt : Run.Runtime) (w : Boxed.Window)
    (i : Nat) (selected : Bool := false) : IO ClearancePaths := do
  let doc := w.m.doc
  let cuts ← floatListInput doc "layer boundaries · mm"
  let some (lo,hi) := (cuts.zip cuts.tail)[i]? | throw (IO.userError "Invalid clearance sample layer")
  let z := lo+(hi-lo)/2
  let radius0 ← floatInput doc "outer radius at bottom · mm"
  let taper ← floatInput doc "top radius change · mm"
  let height ← floatInput doc "height · mm"
  let wall0 ← floatInput doc "wall width at bottom · mm"
  let wallTop ← floatInput doc "wall width at top · mm"
  let fraction := z/height+0.5
  let outerRadius := radius0+taper*fraction
  let innerRadius := outerRadius-(wall0+(wallTop-wall0)*fraction)
  let b ← floatInput doc "ideal deposit radius · mm"
  let bandFrom ← natInput doc "adjusted band start · inclusive"
  let bandTo ← natInput doc "adjusted band end · exclusive"
  let adjustment ← floatInput doc "ideal inner clearance adjustment · mm"
  let active := if bandFrom ≤ i && i < bandTo then adjustment else 0
  let targetRadius := innerRadius+active
  let sides ← natInput doc "circle path sides"
  let nominal ← require (Additive.appendPaths (Additive.circlePaths outerRadius z sides)
    (Additive.circlePaths innerRadius z sides))
  let outer ← require (Additive.circlePaths (outerRadius-b) z sides)
  let inner ← require (Additive.tangentCirclePaths (targetRadius+b) z sides)
  let f ← thinningField rt doc
  let extent ← floatInput doc "sample half width · mm"
  let intervals ← natInput doc "grid intervals"
  let policy ← natInput doc "contour policy · centre 0, inside 1, outside 2"
  let level ← floatInput doc "hatch field level · not offset"
  let spacing ← floatInput doc "hatch spacing · mm"
  let angle ← floatInput doc "hatch angle · rad"
  let phase ← floatInput doc "hatch phase · mm"
  let referenceSlice ← require (Additive.squareSliceWith (fun x y z => f x y z-level) extent z intervals policy)
  let filling ← require (Additive.hatch referenceSlice ⟨spacing,angle,phase⟩)
  for (name,expected) in [("nominal boundary paths for layer",nominal),
      ("outer centreline paths for layer",outer),("inner centreline paths for layer",inner),
      ("independent hatch paths for layer",filling)] do
    let actual ← require (← CamExport.eval rt doc name [Value.u64 i.toUInt64]
      CAD.PathAnswer (mkConst ``CAD.PathAnswer))
    check (rowsBits actual == rowsBits expected) s!"Actual {name} differs from independent geometric reference"
  let actualAdjustment ← CamExport.eval rt doc "process-only adjustment for layer" [Value.u64 i.toUInt64]
    Float (mkConst ``Float)
  let actualTarget ← CamExport.eval rt doc "requested ideal void radius for layer" [Value.u64 i.toUInt64]
    Float (mkConst ``Float)
  check (actualAdjustment.toBits == active.toBits && actualTarget.toBits == targetRadius.toBits)
    "Actual nominal/process band radius differs from authored independent calculation"
  let center : CAD.Point := ⟨0,0,z⟩
  let sq := (CAD.pathSegments inner).foldl (fun m segment =>
    min m (center.segmentDistanceSquared segment.start segment.stop)) (1/0)
  check ((Float.sqrt sq-b-targetRadius).abs < 1e-9)
    "Numerical tangent polygon chord minimum does not match ideal target circle"
  let limit := targetRadius+b
  let intrusions := (CAD.pathSegments filling).filter (fun segment =>
    center.segmentDistanceSquared segment.start segment.stop < limit*limit) |>.length
  check ((← require (Additive.circleEnvelopeIntrusions targetRadius b (.ok filling))) == intrusions)
    "Selected hatch-circle intersection count differs from independent segment predicate"
  let actualPaths ← require (← CamExport.eval rt doc "paths for layer" [Value.u64 i.toUInt64]
    CAD.PathAnswer (mkConst ``CAD.PathAnswer))
  check (rowsBits actualPaths == rowsBits (outer++inner++filling))
    "Ideal serialized process paths included nominal paths or lost a row break"
  if selected then
    let expected := (Prelude.circularClearancePreview (.ok nominal) (.ok outer) (.ok inner)
      (.ok filling) targetRadius extent b 128).filterMap Graphic.read
    let some drawing := w.m.layouts.val.findSome? (fun
      | .layer _ _ (.ready shapes) =>
        if shapes.any (fun | .label _ _ t _ _ _ => t.contains "requested void radius" | _ => false)
        then some shapes else none
      | _ => none)
      | throw (IO.userError "Actual selected clearance drawing missing")
    let warning := if intrusions == 0 then "No hatch-circle interior intersection found."
      else s!"Hatch envelope intersects target: {intrusions} segments."
    check (drawing == expected && (texts ⟨0,0⟩ w.scene).any (fun h => h.text == warning) &&
      (graphicRasters drawing).length == 1)
      "Actual clearance overlay/raster or intersection warning differs from independent geometry"
  IO.println s!"Layer {i}: nominal inner R={innerRadius}, adjustment={active}, ideal target={targetRadius}, chord envelope minimum={Float.sqrt sq-b}, hatch intersections={intrusions}"
  pure ⟨nominal,outer,inner,filling,intrusions⟩

def sameClearancePaths (a b : ClearancePaths) : Bool :=
  rowsBits a.nominal == rowsBits b.nominal && rowsBits a.outer == rowsBits b.outer &&
    rowsBits a.inner == rowsBits b.inner && rowsBits a.hatch == rowsBits b.hatch &&
    a.intrusions == b.intrusions

unsafe def runClearance (out : System.FilePath) : IO Unit := do
  IO.FS.createDirAll out
  let doc ← CamExport.readDoc "examples/clearance-study.gid"
  for name in ["examples/region-strategy.gid","examples/layer-strategy.gid",
      "examples/adaptive-slice.gid","examples/programmable-slice.gid"] do
    let other ← CamExport.readDoc name
    check (!(doc.cells.toList.any fun (id,_) => other.cells.toList.any (·.1 == id)))
      "Clearance study reuses independent document-owned identities"
  let rt ← Run.Runtime.load
  let async ← Outside.AsyncEval.new
  let files ← Outside.Files.inMemory
  let effects := Outside.editsAsync rt (← IO.mkRef []) (← IO.mkRef {}) async files
    .none (← Outside.Clipboard.inMemory)
  let ctx : Context := ⟨async,effects,files⟩
  let blank : Boxed.Window := {m := ({doc := {}} : Model).taken, d := ⟨1,1⟩, width := .ofDevice 1440, height := .ofDevice 1900}
  let start ← IO.monoNanosNow
  let w ← settle ctx (← keys ctx (← settle ctx (← tick ctx blank)) "<c-s-3>")
  check (w.m.doc.root == doc.root && w.m.doc.cells.toList == doc.cells.toList && w.m.file.isNone &&
    w.m.undo.isEmpty) "Clearance example failed ordinary native open"
  IO.println s!"Native process clearance example cold settled ms={((← IO.monoNanosNow)-start)/1000000}"
  let early ← checkClearanceLayer rt w 1
  let last ← checkClearanceLayer rt w 6
  let active ← checkClearanceLayer rt w 4 true
  let active5 ← checkClearanceLayer rt w 5
  let first ← checkReview rt w [0,1]
  snapshot out "nominal" w
  let (path,_,next,point) ← queueButton w
  let some expected := doc.set path next | throw (IO.userError "Clearance review queue target not writable")
  let w ← settle ctx (← tick ctx w [.press (coord point.x.count) (coord point.y.count) 0 true,
    .press (coord point.x.count) (coord point.y.count) 0 false])
  check (w.m.doc.root == expected.root && w.m.doc.cells.toList == expected.cells.toList)
    "Actual queue append changed unrelated nominal/process data"
  let queued ← checkReview rt w [0,1,4]
  check (queued == first+active.outer.length+active.inner.length+active.hatch.length)
    "Review queue lost independent process path groups"
  let baseGraph := exported w
  let baseImage ← queueBytes w
  snapshot out "queued" w
  let w ← timedEdit ctx "process-only clearance" (editControl ctx w "ideal inner clearance adjustment · mm" "0" "0.35")
  let changed ← checkClearanceLayer rt w 4 true
  let changed5 ← checkClearanceLayer rt w 5
  check (rowsBits changed.nominal == rowsBits active.nominal && rowsBits changed.outer == rowsBits active.outer &&
    rowsBits changed.hatch == rowsBits active.hatch && rowsBits changed.inner != rowsBits active.inner &&
    rowsBits changed5.inner != rowsBits active5.inner && sameClearancePaths (← checkClearanceLayer rt w 1) early &&
    sameClearancePaths (← checkClearanceLayer rt w 6) last)
    "Process-only band adjustment altered nominal, outer, hatch or non-target layer geometry"
  check (changed.intrusions > active.intrusions && changed.intrusions > 0 &&
    (← queueBytes w) != baseImage) "Clearance edit did not expose geometric hatch interference and changed envelope"
  let _ ← checkReview rt w [0,1,4]
  let finalGraph := exported w
  let finalImage ← queueBytes w
  snapshot out "adjusted" w
  let shifted ← settle ctx (← editControl ctx w "adjusted band start · inclusive" "4" "5")
  check (sameClearancePaths (← checkClearanceLayer rt shifted 4 true) active &&
    sameClearancePaths (← checkClearanceLayer rt shifted 5) changed5 &&
    (← queueBytes shifted) == baseImage) "Moving process band failed to restore non-target layer exactly"
  snapshot out "band-moved" shifted
  let w ← settle ctx (← keys ctx shifted "<c-z>")
  check (exported w == finalGraph && (← queueBytes w) == finalImage) "Undo moved band failed"
  let invalid ← settle ctx (← editControl ctx w "adjusted band start · inclusive" "4" "6")
  check ((texts ⟨0,0⟩ invalid.scene).any (fun h => h.text.contains "Invalid process band") &&
    (graphicRasters (← queueGraphics invalid)).isEmpty) "Invalid process band silently retained a stale envelope"
  for (name,expected) in [("nominal boundary paths for layer",active.nominal),
      ("outer centreline paths for layer",active.outer),("independent hatch paths for layer",active.hatch)] do
    let actual ← require (← CamExport.eval rt invalid.m.doc name [Value.u64 4] CAD.PathAnswer (mkConst ``CAD.PathAnswer))
    check (rowsBits actual == rowsBits expected) "Invalid band erased independent nominal or other paths"
  snapshot out "invalid-band" invalid
  let w ← settle ctx (← keys ctx invalid "<c-z>")
  check (exported w == finalGraph && (← queueBytes w) == finalImage) "Undo invalid band failed"
  let coarse ← settle ctx (← editControl ctx w "circle path sides" "64" "8")
  check ((texts ⟨0,0⟩ coarse.scene).any (fun h => h.text.contains "requested inner centreline") &&
    (graphicRasters (← queueGraphics coarse)).isEmpty)
    "Coarse tangent and inscribed centreline polygons with crossing radial bounds were silently accepted"
  snapshot out "coarse-centreline" coarse
  let w ← settle ctx (← keys ctx coarse "<c-z>")
  check (exported w == finalGraph && (← queueBytes w) == finalImage) "Undo coarse centreline failed"
  let undo ← settle ctx (← keys ctx w "<c-z>")
  check (exported undo == baseGraph && (← queueBytes undo) == baseImage) "Undo clearance did not restore exact graph"
  let w ← settle ctx (← keys ctx undo "<c-s-z>")
  check (exported w == finalGraph && (← queueBytes w) == finalImage) "Redo clearance did not restore exact graph"
  let saved ← settle ctx (← keys ctx w "<c-s> <enter>")
  let .ok raw ← files.read "untitled.gid" | throw (IO.userError "Clearance Save did not write")
  check (raw == finalGraph && !saved.m.dirty) "Clearance Save lost exact graph"
  let reopened ← settle ctx (← keys ctx saved "<c-n> <c-o> untitled.gid <enter>")
  check (exported reopened == finalGraph && !reopened.m.dirty && reopened.m.undo.isEmpty &&
    (← queueBytes reopened) == finalImage) "Clearance ordinary reopen lost exact process and nominal geometry"
  let _ ← checkClearanceLayer rt reopened 4 true
  snapshot out "reopened" reopened
  IO.println s!"Native clearance: queue {first}→{queued}; selected hatch intersections {active.intrusions}→{changed.intrusions}; independent unchanged nominal/outer/hatch and non-target layers, ideal tangent radius, band move/rejection, undo/redo/save/open passed."
end Progred.SlicingEditorCheck

unsafe def main (args : List String) : IO Unit :=
  if args.head? == some "clearance" then
    Progred.SlicingEditorCheck.runClearance (System.FilePath.mk (args[1]?.getD ".lake/build/clearance-evidence"))
  else if args.head? == some "region" then
    Progred.SlicingEditorCheck.runRegion (System.FilePath.mk (args[1]?.getD ".lake/build/region-evidence"))
  else if args.head? == some "strategy" then
    Progred.SlicingEditorCheck.runStrategy (System.FilePath.mk (args[1]?.getD ".lake/build/strategy-evidence"))
  else if args.head? == some "adaptive" then
    Progred.SlicingEditorCheck.runAdaptive (System.FilePath.mk (args[1]?.getD ".lake/build/adaptive-evidence"))
  else Progred.SlicingEditorCheck.run (args.head?.getD ".lake/build/additive-evidence")
