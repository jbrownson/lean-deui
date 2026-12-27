import Progred.CamExport
import Lean.Data.Json

/-! Isolated browser-backend fixture. Read the actual authored analytic
request after genuine in-memory control edits. Never construct a second
field or involve the checked CAM export path. -/
namespace Progred.BrowserKernelExport
open Progred Lean

def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

def replaceControl (doc : Document) (name : String) (value : Value) : IO Document := do
  let some (id,v) := CamExport.namedCell doc name | throw (IO.userError s!"Missing {name}")
  let .record fields := v | throw (IO.userError "Expected control wrapper")
  let changed := Value.ofKind Kinds.valueWrapper
    ((fields.toList.filter fun (k,_) => k != Kinds.isa && k != Kinds.value) ++ [(Kinds.value,value)])
  return {doc with cells := doc.cells.insert id changed}

unsafe def request (rt : Run.Runtime) (doc : Document) (name : String) :
    IO Prelude.AnalyticFieldRequest :=
  CamExport.eval rt doc name [] Prelude.AnalyticFieldRequest (mkConst ``Prelude.AnalyticFieldRequest)

def descriptor (r : Prelude.AnalyticFieldRequest) : Json := Json.mkObj
  [("graph", toJson (Symbolic.exportExpr r.field.expression)),
   ("backend", toJson "exact-f64"), ("sizeBits", toJson (toString r.size.toBits.toNat)),
   ("material", toJson r.material), ("requestedResolution",toJson r.resolution),
   ("resolution", toJson (min r.resolution 96)),
   ("scaleBits",toJson (toString (r.size*0.8).toBits.toNat)),
   ("rgb",toJson (CAD.packColor (CAD.materialColor r.material)))]

def pushBits (b : ByteArray) (v : UInt64) : ByteArray := Id.run do
  let mut out := b
  for n in [:8] do
    out := out.push ((v >>> (8*n).toUInt64).toNat.toUInt8)
  return out

/-- For original accepted Lean resolutions only, independently compare the
packed Option Nat and actual projection RGBA. 512 is never passed to CAD.render. -/
def writeRaster (r : Prelude.AnalyticFieldRequest) (folder : System.FilePath) (n : Nat) : IO Unit := do
  let p := CAD.render r.field.run r.size r.material n
  check (p.size == n*n && p.any Option.isSome && p.any Option.isNone) "Malformed reference image"
  let mut raw := ByteArray.empty
  for x in p do
    raw := pushBits raw (x.getD 0x1000000).toUInt64
  IO.FS.writeBinFile (folder / s!"{n}-pixels.bin") raw
  let some rgba := Prelude.implicitRGBA r.field.run r.size r.material n
    | throw (IO.userError "Actual implicitRGBA failed")
  check (rgba.size == n*n*4) "Reference RGBA dimensions"
  IO.FS.writeBinFile (folder / s!"{n}-rgba.bin") rgba

def writeRequest (r : Prelude.AnalyticFieldRequest) (out : System.FilePath)
    (tag : String) (ns : List Nat) : IO Unit := do
  let folder := out / tag
  IO.FS.createDirAll folder
  IO.FS.writeFile (folder / "request.json") (descriptor r).compress
  IO.FS.writeFile (folder / "field.txt") (Symbolic.exportExpr r.field.expression)
  for n in ns do writeRaster r folder n

unsafe def run (rt : Run.Runtime) (doc orb : Document) (out : System.FilePath) : IO Unit := do
  let get := request rt
  let a ← get doc "analytic field view"
  let density ← replaceControl doc "knurl density" (.u64 8)
  let d ← get density "analytic field view"
  let depth ← replaceControl doc "control point depth · mm" (.f64 16)
  let b ← get depth "analytic field view"
  let larger ← replaceControl doc "size · mm" (.f64 36)
  let c ← get larger "analytic field view"
  let colored ← replaceControl doc "material" (Value.text "Brass C360")
  let m ← get colored "analytic field view"
  let field := fun (r : Prelude.AnalyticFieldRequest) => Symbolic.exportExpr r.field.expression
  check (a.size.toBits == (30 : Float).toBits && c.size.toBits == (36 : Float).toBits &&
    a.material == "Aluminum 6061" && m.material == "Brass C360" &&
    a.resolution == 512 && b.resolution == 512 && c.resolution == 512 &&
    field a == field d && a.size.toBits == d.size.toBits && a.material == d.material &&
    field a == field m && field a != field b && field a != field c) "Actual typed requests differ from fixture contract"
  writeRequest a out "default" [96,128,160]
  writeRequest d out "density8" [96]
  writeRequest b out "depth16" [96]
  writeRequest c out "size36" [96]
  writeRequest m out "brass" [96]
  let o ← get orb "analytic preview"
  check (((field o).splitOn "\n").any (fun l => l.startsWith "cos ")) "Expected actual unsupported orb cosine"
  writeRequest o out "orb" []
  IO.println "Actual typed analytic requests and exact Lean reference pixels exported."

end Progred.BrowserKernelExport

open Progred
unsafe def main (args : List String) : IO Unit := do
  let rt ← Run.Runtime.load
  let doc ← CamExport.readDoc "examples/fidget-cube.gid"
  let orb ← CamExport.readDoc "examples/woven-orb.gid"
  BrowserKernelExport.run rt doc orb (System.FilePath.mk (args.head?.getD "browser-evidence"))
