import Progred.LeanImport

open Lean Progred

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | "import" :: input :: output :: opts =>
    if ← (System.FilePath.mk output).pathExists then
      throw (IO.userError "Output exists; choose a new filename")
    enableInitializersExecution
    initSearchPath (← findSysroot) [".lake/build/lib/lean"]
    let path : System.FilePath := input
    let bytes ← IO.FS.readBinFile path
    let result ← LeanImport.importSource path bytes (opts.contains "--elaborate")
    let doc ← LeanImport.asDocument input result
    let .ok restored := LeanData.exportBytes doc | throw (IO.userError "Source graph export failed")
    if restored != bytes.data.toList then throw (IO.userError "Source graph did not roundtrip")
    IO.FS.writeFile output (GidText.write doc Builtin.library)
    IO.println s!"Imported {result.blocks.length} structured source blocks; exact byte roundtrip verified."
    IO.println s!"{result.recoveredRegions} raw recovery blocks; {result.diagnostics.length} parser/elaboration messages; {result.refs.length} resolved reference occurrences."
    for msg in result.diagnostics.take 10 do IO.eprintln msg
    return 0
  | ["export", input, output] =>
    if ← (System.FilePath.mk output).pathExists then
      throw (IO.userError "Output exists; choose a new filename")
    let .ok doc ← GidText.parse (← IO.FS.readFile input)
      | throw (IO.userError "Input is not a valid GID document")
    let bytes ← match LeanData.exportBytes doc with
      | .ok b => pure b | .error e => throw (IO.userError e)
    IO.FS.writeBinFile output ⟨bytes.toArray⟩
    IO.println s!"Exported {bytes.length} exact source bytes to {output}."
    return 0
  | ["check", input, "--trusted"] =>
    -- Checking arbitrary Lean can execute its elaborators and #eval
    -- commands. The caller must explicitly opt into that trust boundary.
    let .ok doc ← GidText.parse (← IO.FS.readFile input)
      | throw (IO.userError "Input is not a valid GID document")
    let bytes ← match LeanData.exportBytes doc with
      | .ok b => pure b | .error e => throw (IO.userError e)
    enableInitializersExecution
    initSearchPath (← findSysroot) [".lake/build/lib/lean"]
    let result ← LeanImport.importSource (System.FilePath.mk input) ⟨bytes.toArray⟩ true
    for msg in result.diagnostics do IO.eprintln msg
    if result.hasErrors then
      IO.eprintln "The current graph does not elaborate."
      return 1
    IO.println s!"Current graph elaborates: {result.blocks.length} source blocks, {result.refs.length} resolved reference occurrences."
    return 0
  | _ =>
    IO.eprintln "Usage: progred_lean import INPUT.lean OUTPUT.gid [--elaborate] | export INPUT.gid OUTPUT.lean | check INPUT.gid --trusted"
    return 2
