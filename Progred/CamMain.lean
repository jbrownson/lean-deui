import Progred.CamExport

open Progred

/-- One explicit face and output file per invocation. No overwrite by default. -/
unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | [path, index, output] =>
    let some face := index.toNat? | throw (IO.userError "Face must be an integer 0–5")
    if face ≥ 6 then throw (IO.userError "Face must be 0–5")
    if ← (System.FilePath.mk output).pathExists then
      throw (IO.userError "Output already exists; choose a new file")
    let doc ← CamExport.readDoc path
    let rt ← Run.Runtime.load
    let code ← CamExport.eval rt doc "machining program" [Value.u64 face.toUInt64]
      String (Lean.mkConst ``String)
    if !code.startsWith "(PROGRED - SAMPLED CAM" then throw (IO.userError code)
    IO.FS.writeFile output code
    IO.println s!"Wrote {output} for indexed setup {face}; review and simulate before use."
    return 0
  | _ =>
    IO.eprintln "Usage: progred_cam FILE.gid FACE(0–5) OUTPUT.nc"
    return 2
