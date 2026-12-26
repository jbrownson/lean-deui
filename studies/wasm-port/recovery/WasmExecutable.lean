import Progred.WasmSession
open Lean
@[export progred_start]
unsafe def progredStart (source : String) : IO Unit := Progred.WasmSession.startSlim source
@[export progred_step]
unsafe def progredStep (packet : String) : IO Unit := Progred.WasmSession.step packet
def main : IO Unit := pure ()
