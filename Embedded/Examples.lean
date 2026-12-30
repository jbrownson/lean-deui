/-! Exact GID sources bundled into the Examples menu. This intentionally
has no imports from the editor or its laws. Keep its file list in sync
with `menuExampleFiles` in lakefile.lean. -/

namespace Progred.Embedded

def tour : String := include_str "../examples/tour.gid"
def projections : String := include_str "../examples/projections.gid"
def tree : String := include_str "../examples/iop-tree.gid"
def fidgetCube : String := include_str "../examples/fidget-cube.gid"
def nonogram : String := include_str "../examples/nonogram.gid"
def evidence : String := include_str "../examples/evidence.gid"
def editorSource : String := include_str "../examples/editor-source.gid"
def programmableSlice : String := include_str "../examples/programmable-slice.gid"
def adaptiveSlice : String := include_str "../examples/adaptive-slice.gid"
def layerStrategy : String := include_str "../examples/layer-strategy.gid"
def regionStrategy : String := include_str "../examples/region-strategy.gid"
def clearanceStudy : String := include_str "../examples/clearance-study.gid"
def idealTimeline : String := include_str "../examples/fidget-cube-ideal-timeline.gid"
def materialReview : String := include_str "../examples/material-review.gid"
def wovenOrb : String := include_str "../examples/woven-orb.gid"

end Progred.Embedded
