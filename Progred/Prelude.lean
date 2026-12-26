import Progred.Builtin
import Progred.CAD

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

def row (children : List Value) : Value := call Layout.row [(Layout.rowChildren, items children)]
def column (children : List Value) : Value := call Layout.column [(Layout.columnChildren, items children)]
def indent (child : Value) : Value := call Layout.indent [(Layout.indentChild, child)]
def either (children : List Value) : Value := call Layout.either [(Layout.eitherChildren, items children)]
def words (content : String) : Value := call Layout.words [(Layout.wordsContent, Value.text content)]
def faint (content : String) : Value := call Layout.faint [(Layout.faintContent, Value.text content)]
def center (child : Value) : Value := call Layout.center [(Layout.centerChild, child)]
def rule : Value := call Layout.rule []
/-- Layout functions take Lean naturals. Leave an out-of-range argument
visible in the returned call instead of wrapping to an unrelated size or color. -/
private def layoutNumber (n : Nat) : Value :=
  if n < UInt64.size then Value.u64 n.toUInt64 else Value.text s!"{n} exceeds u64"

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

/-- Append one straight RGBA sample without changing the sampled geometry. -/
private def appendRGBA (bytes : ByteArray) (color : Nat) (alpha : UInt8 := 255) : ByteArray :=
  bytes.push ((color / 65536) % 256).toUInt8 |>.push ((color / 256) % 256).toUInt8
    |>.push (color % 256).toUInt8 |>.push alpha

/-- Rasterize a pure implicit function into ordinary editable-editor drawing
shapes. The face geometry is supplied by the notebook, not by the renderer. -/
def implicitPreview (f : CAD.Field) (size : Float) (material : String) (resolution : Nat) : List Value := Id.run do
  let pixels := CAD.render f size material resolution
  if pixels.isEmpty then return [label 18 32 "Invalid model bounds or resolution" 15 0xde5746]
  let rgba := pixels.foldl (fun bytes color => appendRGBA bytes (color.getD 0x151d2c)) ByteArray.empty
  return [rasterBytes 0 0 360 360 resolution resolution rgba]

/-- CAM operates on the same field as the CAD preview. Display finishing
target rows in the local indexed setup, not all repeated roughing moves. -/
def machiningPreview (f : CAD.Field) (stock radius stepover stepdown floor allowance clearance : Float)
    (faceNumber : Nat) : List Value := Id.run do
  let some face := CAD.Face.ofNat? faceNumber | return [label 16 32 "Face must be 0..5" 14 0xde5746]
  let setup : CAD.Setup := ⟨stock,radius,stepover,stepdown,floor,allowance,clearance⟩
  match CAD.plan f setup face with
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

/-- Display the same authored knurl output as a sampled stock surface and
optionally draw its cutter centerline projection. -/
def knurlPreview (f : CAD.Field) (size radius : Float) (material : String)
    (paths : Except String (List CAD.Row)) : List Value := Id.run do
  match paths with
  | .error msg => return [label 12 25 msg 12 0xde5746]
  | .ok rows =>
    let n := 36
    let heights := CAD.stockPreview f size radius rows n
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

/-- A three-quarter view of the sampled six-face stock. The model field
and the crosshatch path generator remain independently editable. -/
def knurledStockPreview (f : CAD.Field) (size radius : Float) (material : String)
    (paths : Except String (List CAD.Row)) (resolution : Nat) : List Value :=
  match paths with
  | .error msg => [label 12 30 msg 12 0xde5746]
  | .ok rows =>
    if rows.isEmpty then implicitPreview f size material resolution
    else
      let stock := CAD.symmetricStock f size radius rows
      implicitPreview stock.field size material resolution

def machiningCodeWithKnurl (f : CAD.Field) (stock radius stepover stepdown floor allowance clearance : Float)
    (faceNumber : Nat) (feed plunge : Float) (rpm : Nat)
    (paths : Except String (List CAD.Row)) : String :=
  match CAD.Face.ofNat? faceNumber with
  | none => "ERROR: face must be 0..5"
  | some face =>
    match CAD.gcodeWithKnurl f ⟨stock,radius,stepover,stepdown,floor,allowance,clearance⟩ face ⟨feed,plunge,rpm⟩ paths with
    | .ok code => code
    | .error msg => "ERROR: " ++ msg

end Progred.Prelude
