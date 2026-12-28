import Progred.GidText.Selective
open Progred Progred.GidText

private def checked {α : Type} (r : Except String α) : IO α :=
  match r with | .ok x => pure x | .error e => throw (IO.userError e)

private def same (a b : Document) : Bool :=
  equal a.root b.root && a.cells.toList == b.cells.toList

@[noinline] private def timing (action : Unit → IO α) : IO (α × Nat) := do
  let t ← IO.monoMsNow
  let x ← action ()
  pure (x,(← IO.monoMsNow)-t)

private def bench (input out : String) : IO Unit := do
  let raw ← IO.FS.readFile input
  let (doc,inputMs) ← timing (fun _ => GidText.parse raw >>= checked)
  IO.println s!"INPUT {input}: {raw.utf8ByteSize} bytes, {doc.cells.size} cells, parse {inputMs}ms"
  let (freq,frequencyMs) ← timing (fun _ => pure (frequencies doc))
  IO.println s!"Frequency: {frequencyMs}ms, {freq.length} IDs repeated at least 3 times; top 20 {(freq.take 20).map (·.2)}"
  for cap in [0,4,8,12,16,24,32,48,64] do
    let (serialized,writeMs) ← timing <| fun _ => pure (if cap == 0 then writeCompactIds doc else writeSelective doc cap)
    let (restored,readMs) ← timing (fun _ => GidText.parse serialized >>= checked)
    unless same doc restored do throw (IO.userError "Exact graph changed")
    unless !serialized.toList.contains '\x00' do throw (IO.userError "Raw NUL")
    IO.FS.writeFile (out ++ s!"/cap{cap}.gid") serialized
    IO.println s!"CAP {cap}: bytes={serialized.utf8ByteSize} write={writeMs}ms read={readMs}ms"
  IO.println "Exact graph and identities verified for all caps."

private def single (input : String) (cap : Nat) : IO Unit := do
  let raw ← IO.FS.readFile input
  let (doc,inputMs) ← timing (fun _ => GidText.parse raw >>= checked)
  let (text,writeMs) ← timing (fun _ => pure (if cap == 0 then writeCompactIds doc else writeSelective doc cap))
  let (restored,readMs) ← timing (fun _ => GidText.parse text >>= checked)
  unless same doc restored do throw (IO.userError "Changed exact graph")
  IO.println s!"CAP {cap}: bytes={text.utf8ByteSize} input={inputMs}ms write={writeMs}ms read={readMs}ms"

/-- Contrast rank-local aliases with ID-local names when just one actual
    hot reference is added to a real production graph. The extra cell is
    unreferenced; no existing source/command/anchor or value is changed. -/
private def editChurn (input out : String) : IO Unit := do
  IO.FS.createDirAll out
  let doc ← GidText.parse (← IO.FS.readFile input) >>= checked
  let fs := (frequencies doc).take 12
  let some ((_,count),(hot,_)) := (fs.zip fs.tail).find? (fun (a,b) => a.2 == b.2 && a.2 > 100) |
    throw (IO.userError "No tied hot schema keys in actual graph")
  let fresh : CellId := ⟨0,0⟩
  unless !doc.cells.contains fresh && !(doc.root.any (fun v => (mentions v).contains fresh)) &&
    !doc.cells.toList.any (fun (_,v) => (mentions v).contains fresh) do
    throw (IO.userError "Fresh contrast cell already used or referenced")
  let edited : Document := {doc with cells := doc.cells.insert fresh (.cell hot)}
  let rankWrite (d : Document) :=
    let table := ((frequencies d).take 12).zipIdx.map fun ((c,_),i) => (c,(if i < 10 then "r0" else "r") ++ toString i)
    if usable table then writeCompactWithNames d table else writeCompactIds d
  for (label,encode) in [("rank",rankWrite),("stable",writeCompactSelective)] do
    let before := encode doc
    let after := encode edited
    unless same doc (← GidText.parse before >>= checked) && same edited (← GidText.parse after >>= checked) do
      throw (IO.userError "Churn fixture failed exact inverse")
    IO.FS.writeFile (out ++ "/" ++ label ++ "-before.gid") before
    IO.FS.writeFile (out ++ "/" ++ label ++ "-after.gid") after
  IO.println s!"Added one unreferenced cell to existing graph; incrementing tied reference count {count} for {hot.hex}. Exact roundtrips."

def main (args : List String) : IO Unit := do
  match args with
  | ["--edit-churn",input,out] => editChurn input out
  | ["--one",input,cap] =>
    let some n := cap.toNat? | throw (IO.userError "Invalid cap")
    single input n
  | [input,out] =>
    IO.FS.createDirAll out
    bench input out
  | _ => throw (IO.userError "selective_gid_check INPUT.gid OUT_DIR or --one INPUT.gid CAP")
