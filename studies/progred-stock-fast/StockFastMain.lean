import Progred.StockFast
open Progred Lean
unsafe def main (args : List String) : IO Unit := do
  let doc ← CamExport.readDoc (args.head?.getD "examples/fidget-cube.gid")
  let rt ← Run.Runtime.load
  IO.println (← StockFast.run rt doc).compress
