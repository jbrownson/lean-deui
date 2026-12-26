import Progred.CamExport

open Progred

/-- One explicit face and output file per invocation. Select the source
cell by ID, or use the unique conventional display name as a convenience.
The document must return the typed review program, not NC source text. -/
unsafe def main (args : List String) : IO UInt32 := do
  let parsed := match args with
    | ["--cell", cellId, path, index, output] => some (some cellId, path, index, output)
    | [path, index, output] => some (none, path, index, output)
    | _ => none
  match parsed with
  | some (selector, path, index, output) =>
    let some faceIndex := index.toNat? | throw (IO.userError "Face must be an integer 0–5")
    let some face := CAD.Face.ofNat? faceIndex | throw (IO.userError "Face must be 0–5")
    if ← (System.FilePath.mk output).pathExists then
      throw (IO.userError "Output already exists; choose a new file")
    let doc ← CamExport.readDoc path
    let lib ← CamExport.readLibrary path doc
    let id ← match selector with
      | some text =>
        match CellId.ofHex? text with
        | some id => pure id
        | none => throw (IO.userError "Cell ID must be exactly 32 hexadecimal digits")
      | none =>
        match CamExport.uniqueNamedCell doc "machining program" with
        | .ok (id,_) => pure id
        | .error e => throw (IO.userError e)
    let result ← CamExport.evalAt (← Run.Runtime.load) doc id [Value.u64 faceIndex.toUInt64]
      CAD.ProgramResult (Lean.mkConst ``CAD.ProgramResult) lib
    let program ← match result with
      | .ok p => pure p
      | .error e => throw (IO.userError e)
    if program.face != face then
      throw (IO.userError "The selected function returned a different indexed face.")
    let code := program.gcode
    IO.FS.writeFile output code
    IO.println s!"Wrote {output} from cell {id.hex}, indexed setup {face.name}; review and independently simulate before use."
    return 0
  | none =>
    IO.eprintln "Usage: progred_cam [--cell ID] FILE.gid FACE(0–5) OUTPUT.nc"
    return 2
