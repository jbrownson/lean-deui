import Progred.Builtin
import Progred.Occ
import Progred.CAD
import Progred.Toolpaths
import Progred.CamReview
import Progred.RasterReview
import Progred.MaterialReview
import Progred.Slicing
import Progred.Symbolic
import Progred.ColumnSpecialization
import Progred.LeanSequence

/-!
Skinny's prelude: what a document's code is run against, besides Lean's
own library. It's loaded into the environment the code is elaborated in,
and it's in this program too, so the values the code gives are this
program's values. A layout is a value: a call of a layout function, the
same whether a document holds it or a function gives it.
-/

namespace Progred.Prelude

open Progred Builtin

/-- A call of a function, as a value. -/
def call (function : CellId) (args : List (CellId × Value)) : Value :=
  Value.ofKind Kinds.call ((Kinds.function, .cell function) :: args)

/-- A list, as a value. -/
def items (vs : List Value) : Value := Value.listOf vs

/-- A pure typed request: no native resource or renderer is part of the
notebook value, and the same field also contains its verified Lean reference. -/
structure AnalyticFieldRequest where
  field : Symbolic.Field
  size : Float
  material : String
  resolution : Nat

/-- A pure description of the independent, indexed base raster. It has no
knurling paths, native handle, or mutable cache. The document may still guard
it with any authored validity predicate. -/
structure MachiningPreviewRequest where
  field : Symbolic.Field
  setup : CAD.Setup
  faceNumber : Nat

/-- Stock drawings with fixed base lattices and an independently chosen image
resolution for the six-face view. The timeline opts into a view-local query. -/
inductive StockView where
  | passes
  | sixFace (resolution : Nat)
  | timeline (resolution : Nat)
  deriving Inhabited

def StockView.gridSize : StockView → Nat
  | .passes => 36
  | .sixFace _ | .timeline _ => 64

/-- Pure request, retaining the entire actual field and authored path answer.
Reusable sampled data belongs to the outside evaluator, never to the authored request. -/
structure StockPreviewRequest where
  field : Symbolic.Field
  size : Float
  radius : Float
  material : String
  paths : CAD.PathAnswer
  view : StockView

/-- Ideal volumetric finishing, independent of the sampled stock view.
Pure typed field plus ordinary authored independent path rows. -/
structure IdealSweepRequest where
  field : Symbolic.Field
  size : Float
  radius : Float
  material : String
  paths : CAD.PathAnswer
  resolution : Nat

/-- General world-space subtractive ideal preview. A completed segment
cursor is view-local, never a parameter of the authored geometry. -/
structure IdealTimelineRequest where
  field : Symbolic.Field
  size : Float
  material : String
  program : CamReview.Program
  resolution : Nat

def IdealTimelineRequest.groups (r : IdealTimelineRequest) : List CAD.SweepGroupAnswer := r.program.groups

inductive LayerOutput where
  | graphics (values : List Value)
  /-- An ephemeral computed drawing output; never part of persisted Value. -/
  | compact (shapes : List Graphic)
  | analytic (request : AnalyticFieldRequest)
  | machining (request : MachiningPreviewRequest)
  | stock (request : StockPreviewRequest)
  | idealSweep (request : IdealSweepRequest)
  | idealTimeline (request : IdealTimelineRequest)
  deriving Inhabited

class ToLayer (α : Type) where
  output : α → LayerOutput

instance : ToLayer (List Value) := ⟨LayerOutput.graphics⟩
instance : ToLayer (List Graphic) := ⟨LayerOutput.compact⟩
instance : ToLayer AnalyticFieldRequest := ⟨LayerOutput.analytic⟩
instance : ToLayer LayerOutput := ⟨id⟩

/-- Explicit alternatives in authored code may return graphics or a typed
request. In particular the invalid guard retains its ordinary label. -/
def drawingLayer (graphics : List Value) : LayerOutput := .graphics graphics

def machiningPreviewRequest (f : Symbolic.Field)
    (stock radius stepover stepdown floor allowance clearance : Float)
    (faceNumber : Nat) : LayerOutput :=
  .machining ⟨f,⟨stock,radius,stepover,stepdown,floor,allowance,clearance⟩,faceNumber⟩

/-- Explicit request primitives avoid changing the generic scalar-function
preview API. Authored guards can still return ordinary drawing values. -/
def knurlPreviewRequest (f : Symbolic.Field) (size radius : Float) (material : String)
    (paths : CAD.PathAnswer) : LayerOutput :=
  .stock ⟨f,size,radius,material,paths,.passes⟩

def knurledStockPreviewRequest (f : Symbolic.Field) (size radius : Float)
    (material : String) (paths : CAD.PathAnswer) (resolution : Nat) : LayerOutput :=
  .stock ⟨f,size,radius,material,paths,.sixFace resolution⟩

/-- Explicit composable view over the existing sampled stock representation.
Ordinary six-face preview remains available without any timeline controls.
The completed segment cursor is supplied by the view, not by authored data. -/
def stockTimelineRequest (f : Symbolic.Field) (size radius : Float)
    (material : String) (paths : CAD.PathAnswer) (resolution : Nat) : LayerOutput :=
  .stock ⟨f,size,radius,material,paths,.timeline resolution⟩

def idealSweptSurfacePreview (f : Symbolic.Field) (size radius : Float)
    (material : String) (paths : CAD.PathAnswer) (resolution : Nat) : LayerOutput :=
  .idealSweep ⟨f,size,radius,material,paths,resolution⟩

def idealTimelineRequest (f : Symbolic.Field) (size : Float)
    (material : String) (groups : List CAD.SweepGroupAnswer) (resolution : Nat) : LayerOutput :=
  .idealTimeline ⟨f,size,material,.flat groups,resolution⟩

def groupedIdealTimelineRequest (initial : Symbolic.Field) (size : Float)
    (material : String) (tree : CamReview.AuthoredTree) (resolution : Nat) : LayerOutput :=
  .idealTimeline ⟨initial,size,material,.grouped tree,resolution⟩

def materialSampling (times : List Float) (offsets : List CAD.Point) : CAD.MaterialReview.Sampling :=
  ⟨times,offsets⟩

def plainMaterialStage (tree : CamReview.AuthoredTree) : CAD.MaterialReview.StageResult :=
  .ok (.plain tree)

/-- An explicit observed graph expression returns a checked observation.
Preserve its actual compiler-supplied source when sequencing the result. -/
def witnessMaterialStage (label : String)
    (batch : Producer.Observed (Except String CAD.MaterialReview.RestBatch))
    (selection : CAD.MaterialReview.Selection) : CAD.MaterialReview.StageResult := do
  let b ← batch.value
  return .witness label ⟨b,batch.source⟩ selection

/-- Reuse the ordinary grouped preview; the rendered initial stock is
the exact same field that supplied the material observations. -/
def materialReviewPreview (answer : CAD.MaterialReview.Answer) (size : Float)
    (material : String) (resolution : Nat) : LayerOutput :=
  match answer with
  | .error e => .compact [.label (12*16) (30*16) e 12 0xde5746]
  | .ok plan => groupedIdealTimelineRequest plan.initial size material plan.tree resolution

def materialWitnessNotice : String :=
  "Finite sampled material witnesses only. No witness is not an empty-space or machine-safety proof."

private def materialGroupReport (g : CAD.MaterialReview.GroupEvidence) : String :=
  let n := g.rows.foldl (fun acc e => acc+e.tested) 0
  let hits := g.rows.foldl (fun acc e => acc+e.witnessed) 0
  let rows := (g.rows.filter (fun e => decide (e.witnessed > 0))).length
  s!"  Candidate {g.ordinal}: {g.label} · {rows}/{g.rows.length} rows witnessed · {hits}/{n} probes"

def materialReviewReport (answer : CAD.MaterialReview.Answer) : String :=
  match answer with
  | .error e => "Material review refused: " ++ e
  | .ok plan =>
    let lines := plan.trace.flatMap fun t =>
      let name := ((plan.prepared.spans.bind (·.at? [t.ordinal])).map ReviewTree.SpanTree.label).getD "Stage"
      let head := s!"{t.ordinal}: {name} · {t.span.count} sweeps after {t.span.first}"
      match t.batch, t.selection with
      | some b, some choice =>
        let policy := match choice with
          | .all => "Keep all candidate rows"
          | .witnessed => "Keep rows with sampled witnesses"
        [head,policy] ++ b.value.groups.map materialGroupReport
      | _,_ => [head]
    String.intercalate "\n" (materialWitnessNotice :: lines)

private def materialRowText (p : CAD.MaterialReview.Plan) (stage group row : Nat) :
    Except String String := do
  let some t := p.trace[stage]? | throw "No such material review stage"
  let some b := t.batch | throw "Stage has no material witness observation"
  let some g := b.value.groups[group]? | throw "No such candidate group"
  let some e := g.rows[row]? | throw "No such candidate row"
  let status := if e.witnessed == 0 then "No material observed at these samples" else
    s!"{e.witnessed}/{e.tested} probes witnessed material"
  let first := match e.firstWitness with
    | none => ""
    | some w => s!"\nFirst witness: segment {w.segmentIndex}, time {w.timeIndex}, offset {w.offsetIndex}, point ({w.point.x}, {w.point.y}, {w.point.z})"
  return s!"Stage {stage}, candidate {g.ordinal}, row {e.ordinal}: {status} ({e.tested} tested){first}\n{materialWitnessNotice}"

def materialRowEvidence (answer : CAD.MaterialReview.Answer) (stage group row : Nat) : String :=
  match answer.bind (fun p => materialRowText p stage group row) with
  | .ok text => text
  | .error e => "Material row evidence unavailable: " ++ e

def layerOutput [ToLayer α] (v : α) : LayerOutput := ToLayer.output v

def analyticFieldPreview (f : Symbolic.Field) (size : Float)
    (material : String) (resolution : Nat) : AnalyticFieldRequest :=
  ⟨f,size,material,resolution⟩


def row (children : List Value) : Value := call Layout.row [(Layout.rowChildren, items children)]
def column (children : List Value) : Value := call Layout.column [(Layout.columnChildren, items children)]
def indent (child : Value) : Value := call Layout.indent [(Layout.indentChild, child)]
def either (children : List Value) : Value := call Layout.either [(Layout.eitherChildren, items children)]
def words (content : String) : Value := call Layout.words [(Layout.wordsContent, Value.text content)]
def faint (content : String) : Value := call Layout.faint [(Layout.faintContent, Value.text content)]

/-- A disclosure of generated presentation only. Contents with editable
parts are deliberately always shown. Its fold belongs to the host record. -/
def disclose (title : String) (body : Value) : Value :=
  call Layout.disclose [(Layout.discloseTitle, Value.text title), (Layout.discloseBody, body)]
def center (child : Value) : Value := call Layout.center [(Layout.centerChild, child)]
def rule : Value := call Layout.rule []
/-- Layout functions take Lean naturals. Leave an out-of-range argument
visible in the returned call instead of wrapping to an unrelated size or color. -/
private def layoutNumber (n : Nat) : Value :=
  if n < UInt64.size then Value.u64 n.toUInt64 else Value.text s!"{n} exceeds u64"

/-- Semantic headings of level 1 (title) or 2 (section). Styling is
chosen by the editor, rather than by the authored projection. -/
def heading (level : Nat) (content : String) : Value :=
  call Layout.heading [(Layout.headingLevel, layoutNumber level), (Layout.headingContent, Value.text content)]

def pad (amount : Nat) (child : Value) : Value :=
  call Layout.pad [(Layout.padAmount, layoutNumber amount), (Layout.padChild, child)]
def panes (left right : Value) : Value :=
  call Layout.panes [(Layout.panesLeft, left), (Layout.panesRight, right)]
def border (child : Value) : Value := call Layout.border [(Layout.borderChild, child)]

/-- The part of the record at a field, drawn in place, given the field's id. -/
def part (label : String) : Value := call Layout.part [(Layout.partField, .cell (cell! label))]

/-- A record's field, given the field's id: an empty record if it has none. -/
def field (v : Value) (label : String) : Value := (v.field? (cell! label)).getD (.record .nil)

/-- Whether a record holds a given field, by its id. -/
def hasField (v : Value) (label : String) : Bool := (v.field? (cell! label)).isSome

/-- Whether a value is a record of a given kind, by the kind's id. -/
def isKind (v : Value) (kind : String) : Bool := v.kind? == some (cell! kind)

/-- The elements of a GID list value (empty list for non-list values). -/
def elements (v : Value) : List Value :=
  match v with
  | .list items => items.toList.map (·.2)
  | _ => []

/-- A value as a number: 0 if it isn't one. -/
def number (v : Value) : Float :=
  match v.f64? with
  | some x => x
  | none => ((v.u64?).map (·.toFloat)).getD 0

/-- A value as a whole number: 0 if it isn't a number. -/
def count (v : Value) : Nat :=
  match v.u64? with
  | some n => n
  | none => ((v.f64?).map (·.toUInt64.toNat)).getD 0

/-- A value as text: empty if it isn't text. -/
def content (v : Value) : String := v.text?.getD ""

/-- SplitMix64's output function, as in Progred's random library. -/
private def mix (z : UInt64) : UInt64 :=
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

/-- Give each part of a drawing a reproducible key of its own. -/
def randomKey (key : Nat) (index : Float) : Nat :=
  (mix (key.toUInt64 ^^^ mix (index.toBits + 0x9e3779b97f4a7c15))).toNat

/-- Draw by key and index so changing one part leaves all other draws alone. -/
def randomBetween (key : Nat) (index low high : Float) : Float :=
  let bits := mix (key.toUInt64 ^^^ mix (index.toBits + 0x3c6ef372fe94f82a))
  low + (high - low) * ((bits >>> 11).toFloat / 9007199254740992)

/-- Give a color an alpha from 0 (transparent) to 255 (opaque). The high
byte stores transparency so ordinary RGB colors stay opaque. -/
def opacity (color alpha : Nat) : Nat :=
  ((255 - alpha) <<< 24) ||| (color &&& 0xffffff)

/-- Pack `(r, g, b)` channels (`0..255`) into an `0xRRGGBB` color. -/
def rgb (r g b : Nat) : Nat :=
  ((min r 255) <<< 16) ||| ((min g 255) <<< 8) ||| (min b 255)

/-- Convert a non-negative `Float` to `Nat` (clamped at 0). -/
def toNat (x : Float) : Nat :=
  if x <= 0.0 then 0 else x.toUInt64.toNat

/-- A 2D drawing canvas of `width × height` logical units containing `shapes`. -/
def drawing (width height : Nat) (shapes : List Value) : Value :=
  call Layout.drawing
    [(Layout.drawingWidth, layoutNumber width),
     (Layout.drawingHeight, layoutNumber height),
     (Layout.drawingShapes, items shapes)]

def line (x1 y1 x2 y2 thick : Float) (color : Nat) : Value :=
  call Layout.line
    [(Layout.lineX1, Value.f64 x1), (Layout.lineY1, Value.f64 y1),
     (Layout.lineX2, Value.f64 x2), (Layout.lineY2, Value.f64 y2),
     (Layout.lineThick, Value.f64 thick), (Layout.lineColor, layoutNumber color)]

def circle (x y r : Float) (color : Nat) : Value :=
  call Layout.circle
    [(Layout.circleX, Value.f64 x), (Layout.circleY, Value.f64 y),
     (Layout.circleRadius, Value.f64 r), (Layout.circleColor, layoutNumber color)]

def rect (x y width height : Float) (color : Nat) : Value :=
  call Layout.rect
    [(Layout.rectX, Value.f64 x), (Layout.rectY, Value.f64 y),
     (Layout.rectW, Value.f64 width), (Layout.rectH, Value.f64 height),
     (Layout.rectColor, layoutNumber color)]

def point (x y : Float) : Value :=
  call Layout.point [(Layout.pointX, Value.f64 x), (Layout.pointY, Value.f64 y)]

def polygon (points : List Value) (color : Nat) : Value :=
  call Layout.polygon [(Layout.polygonPoints, items points), (Layout.polygonColor, layoutNumber color)]

def polyline (points : List Value) (thick : Float) (color : Nat) : Value :=
  call Layout.polyline
    [(Layout.polylinePoints, items points), (Layout.polylineThick, Value.f64 thick),
     (Layout.polylineColor, layoutNumber color)]

def label (x y : Float) (text : String) (size color : Nat) : Value :=
  call Layout.label
    [(Layout.labelX, Value.f64 x), (Layout.labelY, Value.f64 y),
     (Layout.labelText, Value.text text), (Layout.labelSize, layoutNumber size),
     (Layout.labelColor, layoutNumber color)]

/-- A checked, ephemeral image in logical units. Unlike the ordinary
`rasterBytes` layout constructor, this compact layer never becomes GID data.
Coordinates use the same fixed-point convention as Graphic.read. -/
def compactRaster (x y width height : Float) (columns rows : Nat) (rgba : ByteArray) :
    Option Graphic := do
  if ![x,y,width,height].all CAD.finite then none else
    let image ← Deui.RasterSource.makeBytes? columns rows rgba
    let coord := fun n : Float => (Float.round (n*16)).toInt64.toInt
    let extent := fun n : Float => if n ≤ 0 then 0 else (Float.round (n*16)).toUInt64.toNat
    return .raster (coord x) (coord y) (extent width) (extent height) image

/-- A compact straight-RGBA raster in a logical drawing rectangle. -/
def rasterBytes (x y width height : Float) (columns rows : Nat) (rgba : ByteArray) : Value :=
  call Layout.raster [(Layout.rasterX, Value.f64 x), (Layout.rasterY, Value.f64 y),
    (Layout.rasterW, Value.f64 width), (Layout.rasterH, Value.f64 height),
    (Layout.rasterColumns, layoutNumber columns), (Layout.rasterRows, layoutNumber rows),
    (Layout.rasterBytes, .blob rgba.toList)]

/-- The projection language can construct images using a list of byte values.
Invalid samples remain invalid instead of silently wrapping channels. -/
def raster (x y width height : Float) (columns rows : Nat) (rgba : List Nat) : Value :=
  if rgba.all (· ≤ 255) then
    rasterBytes x y width height columns rows (rgba.map Nat.toUInt8).toByteArray
  else Value.text "Raster channels must be 0–255"

/-- Attach a source cell link to a 2D drawing shape so hovering/Command-clicking
links between the drawing and the cell in the document. -/
def linked (target : String) (shape : Value) : Value :=
  call Layout.linked [(Layout.linkedTarget, .cell (cell! target)), (Layout.linkedShape, shape)]

/-- A field label as data. It is not the value of that field or a reference followed to its definition. -/
def fieldKey (label : String) : Value := .cell (cell! label)

/-- Choices can be existing GID values, or ordinary Skinny scalar values that have
an exact representation in GID. Non-representable values do not create a control. -/
class ChoiceValue (α : Type) where
  encode : α → Option Value

instance : ChoiceValue Value := ⟨some⟩
instance : ChoiceValue Nat := ⟨fun n => if n < UInt64.size then some (Value.u64 n.toUInt64) else none⟩
instance : ChoiceValue String := ⟨some ∘ Value.text⟩
instance : ChoiceValue Float := ⟨some ∘ Value.f64⟩
instance : ChoiceValue Bool := ⟨fun b => some (Value.literal Kinds.bool [if b then 1 else 0])⟩

/-- Give a drawing shape an explicit finite edit of a stored field. The keys
are a nonempty path into the projected record; the values are data, not
actions or inverses of the projection. Plain presses cycle through them.
A shape without a valid choice remains an ordinary drawing. -/
def choice [ChoiceValue α] (fields : List Value) (values : List α) (shape : Value) : Value :=
  match values.mapM ChoiceValue.encode with
  | none => shape
  | some vs => call Layout.choice [(Layout.choiceFields, items fields),
      (Layout.choiceValues, items vs), (Layout.choiceShape, shape)]

/-- Declare a structural list append on a shape. Only an actual computed
record projection may bind the relative field path. The item is ordinary
GID data; no callback or imperative effect runs in the projection. -/
def appendItem [ChoiceValue α] (fields : List Value) (item : α) (shape : Value) : Value :=
  match ChoiceValue.encode item with
  | none => shape
  | some v => call Layout.appendItem [(Layout.appendItemFields, items fields),
      (Layout.appendItemValue, v), (Layout.appendItemShape, shape)]

/-- Append one straight RGBA sample without changing the sampled geometry. -/
private def appendRGBA (bytes : ByteArray) (color : Nat) (alpha : UInt8 := 255) : ByteArray :=
  bytes.push ((color / 65536) % 256).toUInt8 |>.push ((color / 256) % 256).toUInt8
    |>.push (color % 256).toUInt8 |>.push alpha

/-- Shared pure reference pixels, regardless of their eventual projection
as persisted-style values or compact ephemeral graphics. -/
def implicitRGBA (f : CAD.Field) (size : Float) (material : String) (resolution : Nat) :
    Option ByteArray :=
  let pixels := CAD.render f size material resolution
  if pixels.isEmpty then none
  else some (pixels.foldl (fun bytes color => appendRGBA bytes (color.getD 0x151d2c)) ByteArray.empty)

/-- Rasterize a pure implicit function into ordinary editable-editor drawing
shapes. A graph value keeps its existing list-backed blob semantics. -/
def implicitPreview (f : CAD.Field) (size : Float) (material : String) (resolution : Nat) : List Value :=
  match implicitRGBA f size material resolution with
  | none => [label 18 32 "Invalid model bounds or resolution" 15 0xde5746]
  | some rgba => [rasterBytes 0 0 360 360 resolution resolution rgba]

/-- Same pixels, directly as a compact ephemeral projection layer. This
also serves as the pure-reference fallback for the native renderer. -/
def implicitPreviewCompact (f : CAD.Field) (size : Float) (material : String)
    (resolution : Nat) : List Graphic :=
  match (implicitRGBA f size material resolution).bind
      (compactRaster 0 0 360 360 resolution resolution) with
  | some image => [image]
  | none => [.label (18*16) (32*16) "Invalid model bounds or resolution" 15 0xde5746]

/-- Shared drawing of the checked sampled finishing plan. The generic
field and the explicitly reified request share these exact shapes; neither
a plan nor a machine instruction is recovered from a drawing. -/
def machiningPlanPreview (planned : Except String CAD.Plan) (stock floor : Float)
    (face : CAD.Face) : List Value := Id.run do
  match planned with
  | .error msg => return [label 12 32 msg 12 0xde5746]
  | .ok plan =>
    let scale := 198/stock
    let toPoint := fun p : CAD.Point => point (180+p.x*scale) (111-p.y*scale)
    let mut shapes := #[rect 0 0 360 250 0x131d29, rect 81 12 198 198 0x263d4d]
    for row in plan.rows do
      let average := (row.foldl (fun sum p => sum+p.z) 0)/row.length.toFloat
      let t := max 0 (min 1 ((average-floor)/(stock/2-floor)))
      let color := rgb (toNat (73+115*t)) (toNat (172+50*t)) (toNat (193+28*t))
      shapes := shapes.push (polyline (row.map toPoint) 1.05 color)
    shapes := shapes.push (label 12 229 s!"{face.name}  •  {plan.rows.length} rows  •  {plan.levels} depth levels" 12 0xd6e7ee)
    return shapes.toList

/-- Arbitrary scalar functions retain the original checked reference sampler. -/
def machiningPreview (f : CAD.Field) (stock radius stepover stepdown floor allowance clearance : Float)
    (faceNumber : Nat) : List Value :=
  match CAD.Face.ofNat? faceNumber with
  | none => [label 16 32 "Face must be 0..5" 14 0xde5746]
  | some face =>
    let setup : CAD.Setup := ⟨stock,radius,stepover,stepdown,floor,allowance,clearance⟩
    machiningPlanPreview (CAD.plan f setup face) stock floor face

/-- Only a typed request with an explicit symbolic graph takes the exact
specialized column route. The original generic checked planner remains
the review/export path. No lower-quality or native approximation here. -/
def machiningPreviewSymbolic (r : MachiningPreviewRequest) : List Value :=
  match CAD.Face.ofNat? r.faceNumber with
  | none => [label 16 32 "Face must be 0..5" 14 0xde5746]
  | some face =>
    let setup := r.setup
    let grid := Symbolic.sampleGridFrozen r.field setup face
    machiningPlanPreview (CAD.planFromGrid grid setup) setup.stockSize setup.floor face

/-- G-code is an explicit pure result, never a direct machine action. A
postprocessor emits one local three-axis setup for review and simulation. -/
def machiningCode (f : CAD.Field) (stock radius stepover stepdown floor allowance clearance : Float)
    (faceNumber : Nat) (feed plunge : Float) (rpm : Nat) : String :=
  match CAD.Face.ofNat? faceNumber with
  | none => "ERROR: face must be 0..5"
  | some face =>
    match CAD.gcode f ⟨stock,radius,stepover,stepdown,floor,allowance,clearance⟩ face ⟨feed,plunge,rpm⟩ with
    | .ok code => code
    | .error msg => "ERROR: " ++ msg

/-- A path output is independent of the cut preview or postprocessor. -/
def diagonalPaths (surface normal : CAD.Surface) (density samples : Nat) (radius engagement : Float) :
    Except String (List CAD.Row) :=
  CAD.crosshatch surface normal density samples radius engagement

/-- Shared drawing of authored rows and an already sampled cut grid.
The original labels, shading and exact raster geometry remain here. -/
def knurlPreviewWithGrid (size : Float) (material : String)
    (paths : CAD.PathAnswer) (gridFor : List CAD.Row → Array (Option Float)) :
    List Value := Id.run do
  match paths with
  | .error msg => return [label 12 25 msg 12 0xde5746]
  | .ok rows =>
    let n := 36
    let heights := gridFor rows
    let at_ := fun x y => (heights[y*n+x]?).join
    let mut shapes := #[rect 0 0 360 260 0x131d29]
    let mut rgba := ByteArray.empty
    let base := CAD.materialColor material
    for j in [:n] do
      for i in [:n] do
        if let some h := at_ i j then
          let dx := (at_ (min (n-1) (i+1)) j).getD h - (at_ (i-1) j).getD h
          let dy := (at_ i (min (n-1) (j+1))).getD h - (at_ i (j-1)).getD h
          let normal := (CAD.Point.mk (-dx) (-dy) (2*size/n.toFloat)).normalized
          let diffuse := max 0 (normal.dot (CAD.Point.mk (-0.6) 0.4 0.8).normalized)
          let color := CAD.packColor (base.scale (0.25+0.75*diffuse))
          rgba := appendRGBA rgba color
        else
          rgba := appendRGBA rgba 0 0
    shapes := shapes.push (rasterBytes 70 9 220 220 n n rgba)
    let scale := 220/size
    for row in rows do
      shapes := shapes.push (polyline (row.map fun p => point (180+p.x*scale) (119+p.y*scale)) 0.5 0x9bd9c1)
    shapes := shapes.push (label 12 248 s!"{rows.length} diagonal passes  •  sampled cut stock" 12 0xd6e7ee)
    return shapes.toList

def knurlPreview (f : CAD.Field) (size radius : Float) (material : String)
    (paths : CAD.PathAnswer) : List Value :=
  knurlPreviewWithGrid size material paths fun rows => CAD.stockPreview f size radius rows 36

/-- Same six-face drawing, with either a fresh or already sampled cut grid.
Empty rows still render the original field directly, and path errors retain
their original labelled drawing. -/
def knurledStockPreviewWithGrid (f : CAD.Field) (size : Float) (material : String)
    (paths : CAD.PathAnswer) (resolution : Nat)
    (gridFor : List CAD.Row → Array (Option Float)) : List Value :=
  match paths with
  | .error msg => [label 12 30 msg 12 0xde5746]
  | .ok rows =>
    if rows.isEmpty then implicitPreview f size material resolution
    else
      let stock := CAD.symmetricStockFromGrid size 64 (gridFor rows)
      implicitPreview stock.field size material resolution

def knurledStockPreview (f : CAD.Field) (size radius : Float) (material : String)
    (paths : CAD.PathAnswer) (resolution : Nat) : List Value :=
  knurledStockPreviewWithGrid f size material paths resolution
    fun rows => CAD.stockPreview f size radius rows 64

/-- Fulfill a typed request using the original drawing. A retained base is not
a retained cut: each use stamps the current radius and authored rows. -/
def stockPreviewValues (r : StockPreviewRequest)
    (base : Option (Array (Option Float)) := none) : List Value :=
  let gridFor := fun rows =>
    match base with
    | none => CAD.stockPreview r.field.run r.size r.radius rows r.view.gridSize
    | some grid => CAD.stampStockGrid grid r.size r.radius rows r.view.gridSize
  match r.view with
  | .passes => knurlPreviewWithGrid r.size r.material r.paths gridFor
  | .sixFace resolution | .timeline resolution =>
    knurledStockPreviewWithGrid r.field.run r.size r.material r.paths resolution gridFor

def machiningCodeWithKnurl (f : CAD.Field) (stock radius stepover stepdown floor allowance clearance : Float)
    (faceNumber : Nat) (feed plunge : Float) (rpm : Nat)
    (paths : Except String (List CAD.Row)) : String :=
  match CAD.Face.ofNat? faceNumber with
  | none => "ERROR: face must be 0..5"
  | some face =>
    match CAD.gcodeWithKnurl f ⟨stock,radius,stepover,stepdown,floor,allowance,clearance⟩ face ⟨feed,plunge,rpm⟩ paths with
    | .ok code => code
    | .error msg => "ERROR: " ++ msg

/-- A general monospaced text run, without the quoting of a text literal.
Projections supply its tone, not a hardcoded language lexer in the GUI. -/
def mono (content tone : String) : Value :=
  call Layout.mono [(Layout.monoContent,Value.text content),(Layout.monoTone,Value.text tone)]

/-- A literal address in an owner's graph, not an instruction to write.
    Invalid or stale addresses are rendered as ordinary mono text. -/
def linkedMono (content tone : String) (address : Value) : Value :=
  call Layout.linkedMono [(Layout.monoContent,Value.text content),
    (Layout.monoTone,Value.text tone),(Layout.monoAddress,address)]

def leanTone (category text : String) : String :=
  if category == "comment" || category == "trivia" || text.startsWith "/-" || text.startsWith "--" then "comment"
  else if category == "identifier" then "name"
  else if text.startsWith "\"" then "string"
  else if text.toList.head?.any Char.isDigit then "number"
  else if ["def","theorem","lemma","example","axiom","opaque","abbrev","structure",
    "inductive","class","instance","namespace","section","end","import","open",
    "variable","let","in","fun","match","with","if","then","else","by",
    "where","do","return","private","partial","unsafe","mutual","deriving",
    "forall","∀","Π","λ","→",":=","=>"].contains text then "keyword"
  else "ink"

/-- Reading styles change the typographic role of complete rows, not
spelling, keyboard stops or the original source address of a run. -/
inductive SourceStyle where
  | standard | leading | statement | proof
  deriving DecidableEq, Inhabited

private structure LineRun where
  text : String
  tone : String
  origin : Option TextAddress

private def inked (run : LineRun) : Bool := run.text.toList.any (!·.isWhitespace)

private def sourceRow (runs : List LineRun) (style : SourceStyle) (headed : Bool) :
    Bool × Bool × Value :=
  let visible := runs.any inked
  let commentary := visible && runs.all (fun r => !inked r || r.tone == "comment")
  let declaration := runs.any fun run => run.tone == "keyword" &&
    ["def", "theorem", "lemma", "abbrev", "opaque", "axiom", "structure", "inductive",
      "class", "instance", "example"].contains run.text
  let heading := visible && !commentary && (style == .statement || (style == .leading && !headed && declaration))
  let shown := runs.map fun run =>
    let tone := if commentary then "source-note"
      else if heading then
        if run.tone == "keyword" then "source-heading-keyword"
        else if run.tone == "name" then "source-heading-name"
        else "source-heading"
      else if style == .proof then "source-proof"
      else run.tone
    -- Link eligibility follows the original parser/lexical role, not
    -- the typographic palette. Only an intact run retains its address.
    if run.tone == "number" || run.tone == "name" then
      match run.origin with
      | some origin => linkedMono run.text tone origin.encode
      | none => mono run.text tone
    else mono run.text tone
  (visible, heading, row (if shown.isEmpty then [mono " " "ink"] else shown))

/-- Render the exact spelling from structured parser leaves. Entire lines
use consistent metrics, so source whitespace and indentation still align. -/
def addressedSourceLines (runs : List LeanData.SourceRun) (style : SourceStyle := .standard) : List Value := Id.run do
  let mut result : Array (Bool × Value) := #[]
  let mut current : Array LineRun := #[]
  let mut headed := false
  for run in runs do
    let pieces := (run.spelling.splitOn "\n").toArray
    let tone := leanTone run.tag run.spelling
    for i in [:pieces.size] do
      if i > 0 then
        let (visible, heading, value) := sourceRow current.toList style headed
        result := result.push (visible,value)
        headed := headed || heading
        current := #[]
      let part := pieces[i]!
      if !part.isEmpty then
        current := current.push ⟨part,tone,if pieces.size == 1 then run.origin else none⟩
  if !current.isEmpty then
    let (visible, _, value) := sourceRow current.toList style headed
    result := result.push (visible,value)
  -- Declaration spacing belongs to the projection; exact outer trivia
  -- remains in the graph and appears on export.
  return ((result.toList.dropWhile (!·.1)).reverse.dropWhile (!·.1)).reverse.map Prod.snd

def sourceLines (runs : List (String × String)) : List Value :=
  addressedSourceLines (runs.map fun (tag,text) => ⟨tag,text,none⟩)

private def trimCaseRuns (runs : List LeanData.SourceRun) : List LeanData.SourceRun :=
  let blank := fun (r : LeanData.SourceRun) =>
    r.tag == "trivia" && r.spelling.toList.all Char.isWhitespace
  ((runs.dropWhile blank).reverse.dropWhile blank).reverse

private def wrappedRuns (ps : List LeanData.Piece) (style : SourceStyle) : Value :=
  column (addressedSourceLines (trimCaseRuns (LeanData.readingPiecesRuns ps)) style)

private def wrappedTermPart (read : LeanData.Piece → Value) (ps : List LeanData.Piece)
    (style : SourceStyle) : Value :=
  match ps.filter (!LeanSequence.white ·) with
  | [p] => read p
  | _ => wrappedRuns ps style

/-- A bounded responsive alternative over actual direct parser regions.
    No viewport mode or token fragmentation; an unsupported atom keeps
    the original reading and ordinary horizontal pan. -/
private def wrappedTerm : Nat → SourceStyle → LeanData.Piece → Value
  | 0,style,p => wrappedRuns [p] style
  | n+1,style,p =>
    let compact := wrappedRuns [p] style
    if p.bytes.length < 36 || p.bytes.length > 1024 then compact
    else
      match LeanSequence.termWrap? p with
      | none => compact
      | some plan =>
        let read := wrappedTerm n style
        let part := fun ps => wrappedTermPart read ps style
        let stacked := match plan with
          | [a,b,c] =>
            if a.role == .flow && b.role == .inline_ && c.role == .nested then
              -- Binary notation: preserve its actual order and token; the
              -- operator introduces the next complete operand.
              let op := wrappedRuns b.parts style
              let operand := part c.parts
              let separate := column [part a.parts, either [row [op,mono " " "ink",operand],
                column [op,indent operand]]]
              -- A short relation subject belongs beside its original
              -- operator, not on an isolated line. Keep the entire
              -- recursively responsive right operand under that row.
              if ["«term_∈_»","«term_=_»"].contains p.category &&
                  (LeanData.piecesBytes a.parts).length < 36 then
                column [row [part a.parts,mono " " "ink",op],indent operand]
              else if p.category == "«term_∧_»" then
                -- A conjunction with a directly checked forall RHS
                -- introduces that clause together with its binder header.
                -- These are the same original parser regions, without
                -- rewriting or splitting either's owned leaves.
                match c.parts.filter (!LeanSequence.white ·) with
                | [q] =>
                  if ["Lean.Parser.Term.forall","Lean.Parser.Term.«forall»"].contains q.category then
                    match LeanSequence.termWrap? q with
                    | some [intro,body] =>
                      if intro.role == .inline_ && body.role == .nested &&
                          (LeanData.piecesBytes intro.parts).length < 96 then
                        column [part a.parts,row [op,mono " " "ink",wrappedRuns intro.parts style],
                          indent (part body.parts)]
                      else separate
                    | _ => separate
                  else separate
                | _ => separate
              else separate
            else column (plan.filterMap fun r =>
              if r.parts.all LeanSequence.white then none else
              some (match r.role with
                | .inline_ | .binding => wrappedRuns r.parts style
                | .flow => part r.parts
                | .nested => indent (part r.parts)))
          | _ => column (plan.filterMap fun r =>
            if r.parts.all LeanSequence.white then none else
            some (match r.role with
              | .inline_ | .binding => wrappedRuns r.parts style
              | .flow => part r.parts
              | .nested => indent (part r.parts)))
        either [compact,stacked]

/-- A long theorem reads as a declaration prefix, ordered binder cluster,
and conclusion. Only parser structure and whitespace-only boundaries
permit this reflow. Implicit binders still have their original spelling. -/
def theoremStatement (statement : List LeanData.Piece) : Value :=
  let fallback := column (addressedSourceLines (LeanData.readingPiecesRuns statement) .leading)
  match LeanData.theoremSignature? statement with
  | some sig =>
    match LeanData.signatureBinderNodes? sig.binders, LeanData.signatureConclusionTerm? sig.conclusion with
    | some binders, some conclusion =>
      let compact := column (addressedSourceLines (LeanData.readingPiecesRuns sig.binders))
      let stacked := column (binders.map fun binder => column (addressedSourceLines binder.readingRuns))
      column [column (addressedSourceLines (LeanData.readingPiecesRuns sig.opening) .leading),
        indent (either [compact, stacked]),
        indent (row [mono ": " "source-heading", wrappedTerm 8 .statement conclusion])]
    | _, some conclusion =>
      if LeanData.signatureWithoutBinders sig then
        match LeanData.dependentArrowParts? conclusion with
        | some (domain, result) =>
          column [column (addressedSourceLines (LeanData.readingPiecesRuns sig.opening) .leading),
            indent (row [mono ": " "source-heading", column (addressedSourceLines (LeanData.readingPiecesRuns domain) .statement)]),
            indent (indent (column (addressedSourceLines (LeanData.readingPiecesRuns result) .statement)))]
        | none => fallback
      else fallback
    | _, _ => fallback
  | none => fallback

/-- Proof reading operates on the same original addressed parser runs.
    Only a whitespace boundary at a checked plan may disappear visually. -/
private def proofLines (ps : List LeanData.Piece) : List Value :=
  addressedSourceLines (trimCaseRuns (LeanData.readingPiecesRuns ps)) .proof

private def proofRaw (ps : List LeanData.Piece) : Value :=
  column (proofLines ps)

private def proofFlow (read : LeanData.Piece → Value) (ps : List LeanData.Piece) : List Value :=
  ps.filterMap fun p =>
    if LeanSequence.white p || p.bytes.isEmpty then none
    else some (if p.category == "trivia" then proofRaw [p] else read p)

private def proofRows (read : LeanData.Piece → Value) (rs : List LeanSequence.Region) : List Value :=
  rs.flatMap fun r =>
    match r.role with
    | .inline_ => addressedSourceLines (trimCaseRuns (LeanData.readingPiecesRuns r.parts)) .statement
    | .binding => proofLines r.parts
    | .flow => proofFlow read r.parts
    | .nested => [indent (column (proofFlow read r.parts))]

/-- A short, already single-line proof may remain inline. Do not build a
    second giant raw projection of long proofs just to choose a layout. -/
private def compactProof (ps : List LeanData.Piece) (stacked : Value) : Value :=
  if (LeanData.piecesBytes ps).length ≤ 180 then
    let runs := trimCaseRuns (LeanData.readingPiecesRuns ps)
    if runs.all (fun r => !r.spelling.contains '\n') then
      match addressedSourceLines runs .proof with
      | [line] => either [line,stacked]
      | _ => stacked
    else stacked
  else stacked

private def proofPiece : Nat → LeanData.Piece → Value
  | 0,p => proofRaw [p]
  | n+1,p =>
    match LeanSequence.proofTacticPlan? p with
    | some plan =>
      let stacked := column (proofRows (proofPiece n) plan)
      if p.category == "Lean.Parser.Term.byTactic" then compactProof [p] stacked
      else stacked
    | none =>
      match LeanSequence.simpWrap? p with
      | some plan => either [proofRaw [p], column (plan.map fun r =>
          if r.role == .nested then indent (proofRaw r.parts) else proofRaw r.parts)]
      | none => proofRaw [p]

private def proofReading (ps : List LeanData.Piece) : Value :=
  match LeanSequence.proofBody? ps with
  | some plan => compactProof ps (column (proofRows (proofPiece 32) plan))
  | none => column (addressedSourceLines (LeanData.readingPiecesRuns ps) .proof)

private def equationProofReading (ps : List LeanData.Piece) : Value :=
  match ps.filter (!LeanSequence.white ·) with
  | [p] => if p.category == "Lean.Parser.Term.byTactic" then proofPiece 32 p else proofRaw ps
  | _ => proofRaw ps

private def patternWidth (c : LeanData.EquationClause) : Nat :=
  let text := String.intercalate "" ((trimCaseRuns (LeanData.readingPiecesRuns c.pattern)).map (·.spelling))
  -- The column is only a display convenience; long or multiline patterns
  -- use the ordinary responsive stacked alternative, not huge padding.
  if text.contains '\n' || text.contains '\t' then 0 else text.length

/-- Each equation is one actual parser case. At wide widths align the
short patterns with their separators, and at narrow widths place the RHS
below its own pattern. Both alternatives retain intact linked token runs.
No case is invented, reordered, or flattened into the adjacent one. -/
private def equationCase (c : LeanData.EquationClause) (align : Nat) (proof : Bool) : Value :=
  let left := addressedSourceLines (trimCaseRuns (LeanData.readingPiecesRuns c.pattern))
  let arrow := addressedSourceLines c.arrow.readingRuns
  let rhs := if proof then equationProofReading c.rhs else
    column (addressedSourceLines (trimCaseRuns (LeanData.readingPiecesRuns c.rhs)))
  let last := left.getLast?
  let head := column (left.dropLast ++ [row (last.toList ++ [mono " " "ink", column arrow])])
  let stacked := column [head, indent rhs]
  if left.length == 1 && c.rhs.any (!LeanSequence.white ·) && arrow.length == 1 then
    let gap := max 1 (align - patternWidth c + 1)
    either [row [column left, mono ("".pushn ' ' gap) "ink",
      column arrow, mono " " "ink", rhs], stacked]
  else stacked

private def equationBody (d : LeanData.EquationDeclaration) : Value :=
  let widest := d.equations.foldl (fun widest i =>
    match i with | .clause c => max widest (patternWidth c) | .trivia _ => widest) 0
  let align := if widest ≤ 34 then widest else 0
  column ((d.equations.flatMap fun i =>
    match i with
    | .trivia p => addressedSourceLines p.readingRuns
    | .clause c => [equationCase c align d.proof]) ++
      addressedSourceLines (LeanData.readingPiecesRuns d.trailing))

def equationDeclaration (d : LeanData.EquationDeclaration) : Value :=
  column [theoremStatement d.signature,
    indent (if d.proof then disclose "Proof cases" (equationBody d) else equationBody d)]

/-- The exact source partition's trivial outer whitespace belongs to
the layout, not a second text file. Internal whitespace, comments and
original editable addresses remain in the actual Piece runs. -/
private def regionLines (ps : List LeanData.Piece) (style : SourceStyle := .standard) : List Value :=
  addressedSourceLines (trimCaseRuns (LeanData.readingPiecesRuns ps)) style

private def regionReading (ps : List LeanData.Piece) (style : SourceStyle := .standard) : Value :=
  column (regionLines ps style)

private def regionFlow (read : LeanData.Piece → Value) (ps : List LeanData.Piece) : List Value :=
  ps.filterMap fun p =>
    if LeanSequence.white p then none
    else some (if p.category == "trivia" then regionReading [p] else read p)

private def bindingReading (read : LeanData.Piece → Value) (ps : List LeanData.Piece) : Value :=
  let compact := regionReading ps
  match LeanSequence.binding? ps with
  | some [left,right] =>
    let rhs := match right.parts.filter (!LeanSequence.white ·) with
      | [term] => read term
      | _ => regionReading right.parts
    either [compact,column [regionReading left.parts,indent rhs]]
  | _ => compact

/-- Direct actual child sequence rows have independent reading layouts.
A one-line branch may stay inline when it fits, or expand beneath its
own real heading. Never align a branch by guessed source indentation. -/
private def commentFree (ps : List LeanData.Piece) : Bool :=
  (LeanData.readingPiecesRuns ps).all (fun r =>
    r.tag != "comment" && (r.tag != "trivia" || r.spelling.toList.all Char.isWhitespace))

private def semanticRows (read : LeanData.Piece → Value) : List LeanSequence.Region → List Value
  | a :: b :: rest =>
    if a.role == .inline_ && b.role == .nested && !((regionLines a.parts).isEmpty) then
      let head := regionLines a.parts
      let inner := column (regionFlow read b.parts)
      let stacked := column [column head,indent inner]
      -- Avoid constructing a second giant raw layout for a nested block.
      -- A compact branch is useful only when its actual text is one line.
      let single := (trimCaseRuns (LeanData.readingPiecesRuns b.parts)).all
        (fun r => !r.spelling.contains '\n')
      let combined := if head.length == 1 && single && commentFree (a.parts++b.parts) then
        let flat := regionLines b.parts
        if flat.length == 1 then either [row [column head,mono " " "ink",column flat],stacked]
        else stacked
      else stacked
      combined :: semanticRows read rest
    else
      let rendered := match a.role with
        | .inline_ => regionLines a.parts
        | .binding => [bindingReading read a.parts]
        | .nested => [indent (column (regionFlow read a.parts))]
        | .flow => regionFlow read a.parts
      rendered ++ semanticRows read (b :: rest)
  | [a] => match a.role with
    | .inline_ => regionLines a.parts
    | .binding => [bindingReading read a.parts]
    | .nested => [indent (column (regionFlow read a.parts))]
    | .flow => regionFlow read a.parts
  | [] => []

/-- Bounded recursive reading through genuine parser partitions only. A
custom/malformed node and a long unknown expression keep ordinary source
runs, not a guessed visual syntax or a separate editable AST. -/
private def semanticPiece : Nat → LeanData.Piece → Value
  | 0,p => regionReading [p]
  | n+1,p =>
    let read := semanticPiece n
    match LeanSequence.plan? p with
    | some plan => column (semanticRows read plan)
    | none =>
      if ["Lean.Parser.Term.doLet","Lean.Parser.Term.doLetArrow"].contains p.category then
        bindingReading read [p]
      else regionReading [p]

/-- A genuine ordinary function signature is one compact row when it
fits; the alternative exposes the original ordered telescope and actual
type/assignment suffix as distinct typographic regions. -/
private def definitionSignature (signature : List LeanData.Piece) : Value :=
  let compact := column (addressedSourceLines (LeanData.readingPiecesRuns signature) .leading)
  match LeanSequence.telescope? signature with
  | some [opening,binders,suffix] =>
    let lines := (binders.parts.filter (!LeanSequence.white ·)).map (fun p => regionReading [p])
    either [compact,column [regionReading opening.parts .leading,indent (column lines),
      indent (regionReading suffix.parts .statement)]]
  | _ => compact

private def definitionReading (signature body : List LeanData.Piece) : Value :=
  match LeanSequence.body? body with
  | some [before,{ parts := [term], .. },after] =>
    let read := semanticPiece 32
    -- A real := do belongs to the declaration's header, followed by
    -- actual ordered statements. Do not duplicate the keyword as a title.
    match LeanSequence.headedDo? term with
    | some [head,inner,tail] =>
      column ([definitionSignature (signature++before.parts++head.parts),
        indent (column (regionFlow read inner.parts))] ++ regionLines (tail.parts++after.parts))
    | _ => column ([definitionSignature signature,indent (read term)] ++ regionLines after.parts)
  | _ => column [definitionSignature signature,
      indent (column (addressedSourceLines (LeanData.readingPiecesRuns body)))]

/-- A source declaration projects the actual code first. The independent
outline label and syntax tree are ordinary selectable fields in the quiet
footer: neither masquerades as the declaration's heading. -/
def leanSourceProjection (v : Value) : Value :=
  match LeanData.blockPiece? v with
  | none => column [words "Malformed Lean syntax",part LeanData.syntaxTree.hex]
  | some tree =>
    let refs := if (v.field? LeanData.references).isSome then
      [row [faint "Uses at import: ", part LeanData.references.hex]] else []
    let label := part Kinds.name.hex
    let syntaxField := part LeanData.syntaxTree.hex
    let related := if refs.isEmpty then [] else faint "   ·   " :: refs
    let tools := either [row ([label, faint "   ·   ", syntaxField] ++ related),
      column ([label, syntaxField] ++ refs)]
    let source := match LeanData.theoremParts? tree with
      | some (statement, proof) =>
        column [theoremStatement statement,
          indent (disclose "Proof body" (proofReading proof))]
      | none =>
        match LeanData.equationDeclaration? tree with
        | some equations => equationDeclaration equations
        | none =>
          match LeanData.definitionParts? tree with
          | some (signature, body) => definitionReading signature body
          | none => column (addressedSourceLines tree.readingRuns
              (if tree.category == "Lean.Parser.Command.declaration" then .leading else .standard))
    column [source, indent tools]

def indexedMachiningProgram (f : CAD.Field) (stock radius stepover stepdown floor allowance clearance : Float)
    (faceNumber : Nat) (feed plunge : Float) (rpm : Nat) (paths : CAD.PathAnswer) : CAD.ProgramResult := do
  let some face := CAD.Face.ofNat? faceNumber | throw "Face must be 0..5"
  CAD.reviewProgram f ⟨stock,radius,stepover,stepdown,floor,allowance,clearance⟩ face ⟨feed,plunge,rpm⟩ paths

def invalidMachiningProgram (message : String) : CAD.ProgramResult := .error message


/-- A review list comes from actual editable GID list elements. Unlike
count, this does not coerce a malformed item, negative float or text to zero. -/
def reviewLayerIndices (queue : Value) : Except String (List Nat) := do
  let .list items := queue | throw "Review queue must be a list."
  if items.size > 16 then throw "Review queue limited to 16 entries."
  items.toList.mapM fun (_, item) =>
    match item.u64? with
    | some n => .ok n
    | none => .error "Review queue needs whole-number layer indices."

/-- Reusable strategy function over an explicitly authored review queue. -/
def reviewLayerPaths (total : Nat) (queue : Value) (strategy : Nat → CAD.PathAnswer) :
    CAD.PathAnswer := do
  Additive.orderedLayerPaths total (← reviewLayerIndices queue) strategy

private def additiveErrorMessage (r : Except String α) : String :=
  match r with | .error e => e | .ok _ => ""

/-- A selected sampled layer; outlines and hatch paths come from the
document's independent strategy functions. -/
def slicePathPreview (slice : Additive.SliceResult) (outline hatch : CAD.PathAnswer) :
    List Value := Id.run do
  let .ok s := slice | return [label 10 26 (additiveErrorMessage slice) 12 0xde5746]
  let .ok contours := outline | return [label 10 26 (additiveErrorMessage outline) 12 0xde5746]
  let .ok filling := hatch | return [label 10 26 (additiveErrorMessage hatch) 12 0xde5746]
  let gx := s.grid.xMax-s.grid.xMin
  let gy := s.grid.yMax-s.grid.yMin
  let scale := 248/max gx gy
  let centerX := (s.grid.xMin+s.grid.xMax)/2
  let centerY := (s.grid.yMin+s.grid.yMax)/2
  let uv := fun (p : CAD.Point) =>
    point (180+(p.x-centerX)*scale) (132-(p.y-centerY)*scale)
  let mut shapes := #[rect 0 0 360 304 0x151d2c,
    rect (180-gx*scale/2) (132-gy*scale/2) (gx*scale) (gy*scale) 0x263547]
  for row in filling do
    shapes := shapes.push (polyline (row.map uv) 1.1 0x7ccdc6)
  for row in contours do
    shapes := shapes.push (polyline (row.map uv) 1.6 0xeaf3f9)
  shapes := shapes.push (label 12 281
    s!"z {s.grid.z} mm  ·  {contours.length} contours  ·  {filling.length} hatch paths"
    12 0xcadce9)
  if s.touchesBoundary then
    shapes := shapes.push (label 12 297 "Clipped sample window" 11 0xde5746)
  return shapes.toList

/-- Display the exact contours by authored field-level order and one
independently chosen hatch result. Colours identify the level indices,
not physical shells or offsets; a failed hatch is labeled, never replaced
by a plausible alternative. -/
def levelPathPreview (levels : Additive.LevelSlicesResult) (hatchIndex : Nat)
    (hatch : CAD.PathAnswer) : List Value := Id.run do
  let .ok layers := levels | return [label 10 26 (additiveErrorMessage levels) 12 0xde5746]
  let some first := layers.head? | return [label 10 26 "No contour levels in this review." 12 0xcadce9]
  let g := first.sample.grid
  let gx := g.xMax-g.xMin
  let gy := g.yMax-g.yMin
  let scale := 248/max gx gy
  let centerX := (g.xMin+g.xMax)/2
  let centerY := (g.yMin+g.yMax)/2
  let uv := fun (p : CAD.Point) => point (180+(p.x-centerX)*scale) (132-(p.y-centerY)*scale)
  let colors := #[0xeaf3f9,0xeba861,0xb6a7eb,0x90b6e3]
  let mut shapes := #[rect 0 0 360 400 0x151d2c,
    rect (180-gx*scale/2) (132-gy*scale/2) (gx*scale) (gy*scale) 0x263547]
  for row in hatch.toOption.getD [] do
    shapes := shapes.push (polyline (row.map uv) 1.1 0x7ccdc6)
  for (layer,i) in layers.zipIdx do
    let color := colors[i % colors.size]!
    for row in layer.sample.contours.rows do
      shapes := shapes.push (polyline (row.map uv) 1.5 color)
    let x := 12+(i%4).toFloat*84
    let y := 300+(i/4).toFloat*19
    let flagged := layer.sample.touchesBoundary || !layer.sample.contours.closed
    shapes := shapes.push (rect x (y-8) 9 6 color)
    shapes := shapes.push (label (x+13) y
      (s!"{i}: {layer.sample.contours.paths.length}" ++ if flagged then " !" else "") 11 0xcadce9)
  shapes := shapes.push (label 12 281
    s!"z {g.z} mm  ·  {layers.length} field levels  ·  hatch index {hatchIndex}" 12 0xcadce9)
  let noteY := 301+((layers.length+3)/4).toFloat*19
  shapes := shapes.push (label 12 noteY "Observed contour rows by index; ! = open/clipped/branch." 11 0x9fb5c7)
  shapes := shapes.push (label 12 (noteY+16) "Field level values are not metric offsets." 11 0x9fb5c7)
  if let .error e := hatch then shapes := shapes.push (label 12 (noteY+32) e 11 0xde5746)
  return shapes.toList

/-- A view of the actual immutable layer observation: the same contour
set and hatch answer used for ordered paths, plus the active authored
strategy values. A rejected hatch is visible alongside observed contours. -/
def observedLayerPreview (observation : Additive.LayerObservationResult) : List Value :=
  match observation with
  | .error e => [label 10 26 e 12 0xde5746]
  | .ok layer =>
    match layer.hatchPaths, Additive.observedLayerPaths (.ok layer) with
    | .ok _, .error e => [label 10 26 e 12 0xde5746]
    | _, _ =>
      let s := layer.strategy
      levelPathPreview (.ok layer.levels) s.hatchIndex layer.hatchPaths ++
        [rect 0 400 360 60 0x263547,
         label 12 417 s!"Slab [{layer.slab.lower}, {layer.slab.upper}] mm" 12 0xcadce9,
         label 12 434 s!"Spacing {s.hatch.spacing} mm · phase {s.hatch.phase} mm" 12 0xcadce9,
         label 12 451 s!"Angle {s.hatch.angle} rad · grid {s.intervals}" 12 0xcadce9]

/-- Draw the exact ordered, named planar path groups. Colors identify
their position in this authored sequence. No automatic clipping,
joining, deduplication or overlap/safety inference is performed. -/
def planarPathGroupsPreview (groups : List CAD.PathAnswer) (names : List String)
    (halfExtent : Float) : List Value := Id.run do
  let checked := Additive.checkedPlanarGroups halfExtent groups
  let .ok paths := checked | return [label 10 26 (additiveErrorMessage checked) 12 0xde5746]
  if names.length != paths.length || !names.all (fun n => !n.isEmpty && n.length ≤ 24) then
    return [label 10 26 "Name each ordered path group (1..24 characters)." 12 0xde5746]
  let scale := 124/halfExtent
  let uv := fun (p : CAD.Point) => point (180+p.x*scale) (132-p.y*scale)
  let colors := #[0xeaf3f9,0x7ccdc6,0xeba861,0xb6a7eb,0x90b6e3,0xde8e9d,0xc8d19b,0xa5b6c8]
  let footer := 312+paths.length.toFloat*18
  let mut shapes := #[rect 0 0 360 (footer+12) 0x151d2c, rect 56 8 248 248 0x263547]
  for ((name,rows),i) in (names.zip paths).zipIdx do
    let color := colors[i]!
    for row in rows do
      shapes := shapes.push (polyline (row.map uv) 1.4 color)
    let y := 302+i.toFloat*18
    shapes := shapes.push (rect 12 (y-8) 9 6 color)
    shapes := shapes.push (label 28 y s!"{i+1}. {name} · {rows.length} rows" 12 0xcadce9)
  let count := paths.foldl (fun n rows => n+rows.length) 0
  let zText := match paths.findSome? (fun rows => rows.findSome? List.head?) with
    | some p => s!"z {p.z} mm · "
    | none => "Empty plane · "
  shapes := shapes.push (label 12 281 (zText ++ s!"{paths.length} ordered groups · {count} rows") 12 0xcadce9)
  shapes := shapes.push (label 12 footer "Geometric XY review · no overlap or deposition claim." 10 0x9fb5c7)
  return shapes.toList

/-- Height-color projection of a true sampled ideal capsule union. The
radius is just the geometric envelope used for visualization; there is
no claim about actual extrusion, printability, bead widths or bonding. -/
def idealDepositPreview (paths : CAD.PathAnswer) (halfExtent radius : Float) (resolution : Nat) :
    List Value := Id.run do
  let .ok rows := paths | return [label 10 28 (additiveErrorMessage paths) 12 0xde5746]
  let result := Additive.depositHeightGrid rows halfExtent radius resolution
  let .ok heights := result | return [label 10 28 (additiveErrorMessage result) 12 0xde5746]
  let nonempty := heights.toList.filterMap id
  let lowest := nonempty.foldl min (1/0)
  let highest := nonempty.foldl max (-1/0)
  let span := max 0.001 (highest-lowest)
  let mut bytes := ByteArray.empty
  for j in [:resolution] do
    for i in [:resolution] do
      let sample := heights[(resolution-1-j)*resolution+i]!
      let color := match sample with
        | none => 0x151d2c
        | some height =>
          let t := max 0 (min 1 ((height-lowest)/span))
          rgb (toNat (42+160*t)) (toNat (112+100*t)) (toNat (141+70*t))
      bytes := bytes.push ((color/65536)%256).toUInt8 |>.push ((color/256)%256).toUInt8
        |>.push (color%256).toUInt8 |>.push 255
  return [rect 0 0 360 304 0x151d2c,
    rasterBytes 52 4 256 256 resolution resolution bytes,
    label 12 278 s!"{rows.length} independent paths · ideal capsule union" 12 0xcadce9,
    label 12 295 "Upper height only; not a printer or bead-flow simulation." 11 0x9fb5c7]


/-- Nominal geometry, authored centreline groups and their ideal round
projected envelope are distinct values. The hatch-circle intersection
count refers only to the displayed sample plane. This is a numerical
geometric fit study, never a physical printability result. -/
def circularClearancePreview (nominal outer inner hatch : CAD.PathAnswer)
    (targetRadius halfExtent envelope : Float) (resolution : Nat) : List Value := Id.run do
  let checked := Additive.checkedPlanarGroups halfExtent [nominal,outer,inner,hatch]
  let .ok [nominalRows,outerRows,innerRows,hatchRows] := checked |
    return [label 10 26 (additiveErrorMessage checked) 12 0xde5746]
  let checkedPaths := Additive.collectPaths [outer,inner,hatch]
  let image := idealDepositPreview checkedPaths halfExtent envelope resolution
  let some raster := image[1]? | return image
  let review := Additive.circleEnvelopeIntersections targetRadius envelope hatch
  let .ok intersections := review |
    return [label 10 26 (additiveErrorMessage review) 12 0xde5746]
  let intrusions := intersections.length
  let some first := (outerRows++innerRows).findSome? List.head? |
    return [label 10 26 "No circular centreline paths." 12 0xde5746]
  let target := Additive.circlePaths targetRadius first.z 128
  let .ok targetRows := target |
    return [label 10 26 (additiveErrorMessage target) 12 0xde5746]
  if targetRadius > halfExtent then return [label 10 26 "Target circle outside preview." 12 0xde5746]
  let uv := fun (p : CAD.Point) => point (180+p.x*128/halfExtent) (132-p.y*128/halfExtent)
  let mut shapes := #[rect 0 0 360 380 0x151d2c,raster]
  for row in nominalRows do
    shapes := shapes.push (polyline (row.map uv) 1.6 0xeaf3f9)
  for row in targetRows do
    shapes := shapes.push (polyline (row.map uv) 1.2 0xb6a7eb)
  for row in outerRows++innerRows do
    shapes := shapes.push (polyline (row.map uv) 1.4 0xeba861)
  for row in hatchRows do
    shapes := shapes.push (polyline (row.map uv) 1.0 0x7ccdc6)
  for segment in intersections do
    shapes := shapes.push (polyline [uv segment.start,uv segment.stop] 1.8 0xde5746)
  shapes := shapes.push (label 12 281 s!"z {first.z} mm · requested void radius {targetRadius} mm" 12 0xcadce9)
  shapes := shapes.push (rect 12 292 9 6 0xeaf3f9)
  shapes := shapes.push (label 28 300 "Nominal" 11 0xcadce9)
  shapes := shapes.push (rect 104 292 9 6 0xb6a7eb)
  shapes := shapes.push (label 120 300 "Target circle" 11 0xcadce9)
  shapes := shapes.push (rect 220 292 9 6 0xeba861)
  shapes := shapes.push (label 236 300 "Centrelines" 11 0xcadce9)
  shapes := shapes.push (label 12 321 s!"Ideal round envelope radius {envelope} mm" 12 0xcadce9)
  shapes := shapes.push (label 12 339 (if intrusions == 0 then "No hatch-circle interior intersection found."
    else s!"Hatch envelope intersects target: {intrusions} segments.")
      12 (if intrusions == 0 then 0x7ccdc6 else 0xde5746))
  shapes := shapes.push (label 12 357 "Selected plane only; numerical geometry, not actual fit." 10 0x9fb5c7)
  shapes := shapes.push (label 12 371 "Ideal envelope image is sampled; no printer calibration." 10 0x9fb5c7)
  return shapes.toList

/-- An ordered review and geometric upper-height union, with both derived
from the same authored list and path result. The union itself is independent
of order; repeated layers are inspection steps, not extra extrusion. -/
def layerQueuePreview (queue : Value) (paths : CAD.PathAnswer)
    (halfExtent radius : Float) (resolution : Nat) : List Value :=
  let image := idealDepositPreview paths halfExtent radius resolution
  let order := match reviewLayerIndices queue with
    | .error _ => []
    | .ok indices =>
      let line := fun xs => String.intercalate ", " (xs.map toString)
      [label 12 315 (if indices.isEmpty then "Review order: empty" else
        "Review order: " ++ line (indices.take 8)) 12 0xcadce9] ++
      (if indices.length > 8 then [label 12 332 (line (indices.drop 8)) 12 0xcadce9] else [])
  image ++ [rect 0 304 360 36 0x263547] ++ order

end Progred.Prelude
