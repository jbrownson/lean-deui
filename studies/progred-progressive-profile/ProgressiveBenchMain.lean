import Progred.ProgressiveBench
open Progred Lean
unsafe def main (args : List String) : IO Unit := do
  let doc ← CamExport.readDoc (args.head?.getD "examples/fidget-cube.gid")
  let rt ← Run.Runtime.load
  IO.println (← ProgressiveBench.run rt doc).compress
