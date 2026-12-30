import Progred.Menu
import Embedded.Examples

/-! Map menu entries to their exact bundled document text. This depends
on the assets, not on the pure file/clipboard protocol or its laws. -/

/-- Each example travels with the editor. Opening one never reads a path
relative to the working directory. -/
def Progred.Example.source : Progred.Example → String
  | .tour => Progred.Embedded.tour
  | .projections => Progred.Embedded.projections
  | .tree => Progred.Embedded.tree
  | .fidgetCube => Progred.Embedded.fidgetCube
  | .nonogram => Progred.Embedded.nonogram
  | .evidence => Progred.Embedded.evidence
  | .editorSource => Progred.Embedded.editorSource
  | .programmableSlice => Progred.Embedded.programmableSlice
  | .adaptiveSlice => Progred.Embedded.adaptiveSlice
  | .layerStrategy => Progred.Embedded.layerStrategy
  | .regionStrategy => Progred.Embedded.regionStrategy
  | .clearanceStudy => Progred.Embedded.clearanceStudy
  | .idealTimeline => Progred.Embedded.idealTimeline
  | .materialReview => Progred.Embedded.materialReview
  | .wovenOrb => Progred.Embedded.wovenOrb
