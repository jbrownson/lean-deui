import Progred.ColumnBench

open Progred
unsafe def main (args : List String) : IO Unit := do
  let doc ← CamExport.readDoc (args.head?.getD "examples/fidget-cube.gid")
  let rt ← Run.Runtime.load
  let result ← ColumnBench.run rt doc
  IO.println result.compress
