import Progred.NativeField

/-! Exercise the native raster boundary without requiring the optional
Fidget dynamic library. The injected backend produces actual packed
bytes, so no graph-value list conversion is part of the successful path. -/

open Progred Deui

def checkEffect (b : Bool) (message : String) : IO Unit :=
  unless b do throw (IO.userError message)

def fixtureBytes : ByteArray := Id.run do
  let mut bytes := ByteArray.emptyWithCapacity (8*8*4)
  for i in [:8*8*4] do bytes := bytes.push ((i*11)%256).toUInt8
  return bytes

def request : Prelude.AnalyticFieldRequest :=
  Prelude.analyticFieldPreview (Symbolic.reify (fun x _ _ => x)) 8 "Brass" 8

def main : IO Unit := do
  let called ← IO.mkRef false
  let render : NativeField.Renderer := fun _ resolution _ _ => do
    checkEffect (resolution == 8) "Wrong requested native raster resolution"
    called.set true
    pure fixtureBytes
  let actual ← NativeField.fulfillWith render request
  let some expected := Prelude.compactRaster 0 0 360 360 8 8 fixtureBytes
    | throw (IO.userError "Fixture invalid")
  checkEffect (decide (actual = [expected]) && (← called.get))
    "Native render output must retain exact packed bytes and logical geometry"
  let fallback ← NativeField.fulfillWith (fun _ _ _ _ => pure ByteArray.empty) request
  let ref := Prelude.implicitPreviewCompact request.field.run request.size request.material 8
  checkEffect (decide (fallback = ref ++ [.label (8*16) (345*16) "Pure Lean fallback" 12 0xd4e6f0]))
    "Wrong byte count must fall back to the same pure reference pixels"
  called.set false
  let invalid ← NativeField.fulfillWith render {request with resolution := 0}
  checkEffect (! (← called.get) && decide (invalid =
    [.label (12*16) (28*16) "Invalid analytic field view" 14 0xde5746]))
      "Invalid request must never invoke the backend"
  IO.println "Compact native boundary, malformed-byte fallback, invalid request rejection passed."
