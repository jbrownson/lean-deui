import Progred.ExampleSources
import Embedded.OddSquares
import Embedded.PlayFixtures

/-! Run from the repository root after building the library. The editor
itself never reads these files to open a bundled example; this test
compares its exact embedded source with the development inputs. -/

open Progred

def menuFiles : List (Example × String) := [
  (.tour, "tour.gid"), (.projections, "projections.gid"),
  (.tree, "iop-tree.gid"), (.fidgetCube, "fidget-cube.gid"),
  (.nonogram, "nonogram.gid"), (.evidence, "evidence.gid"),
  (.editorSource, "editor-source.gid"), (.programmableSlice, "programmable-slice.gid"), (.adaptiveSlice, "adaptive-slice.gid"), (.layerStrategy, "layer-strategy.gid"), (.regionStrategy, "region-strategy.gid"), (.clearanceStudy, "clearance-study.gid"),
  (.wovenOrb, "woven-orb.gid"), (.idealTimeline, "fidget-cube-ideal-timeline.gid"), (.materialReview, "material-review.gid")]

def fixtureFiles : List (String × String) := [
  ("odd-squares.gid", Embedded.oddSquares),
  ("observatory.gid", Embedded.observatory),
  ("print-shop.gid", Embedded.printShop)]

def main : IO Unit := do
  let examples := (Menu.all.flatMap Menu.commands).filterMap fun c =>
    match c with | .example which => some which | _ => none
  unless examples.length == menuFiles.length &&
      examples.all (fun which => menuFiles.any (fun (e,_) => e == which)) do
    throw (IO.userError "Update the embedded-source check for the Examples menu.")
  let all := menuFiles.map (fun (which,path) => (path,which.source)) ++ fixtureFiles
  for (path,embedded) in all do
    let actual ← IO.FS.readFile ("examples/" ++ path)
    unless embedded == actual do
      throw (IO.userError s!"Embedded source stale or mismatched: {path}")
  IO.println s!"{all.length} embedded sources exactly match their inputs."
