import Deui.Column
import Deui.Drawn
import Deui.Scroll
import Deui.App
import Deui.Under
import Deui.Tree
import Deui.Field
import Deui.Breaks
import Deui.Box
import Deui.Placed
import Deui.Rows
import Deui.Stops
import Deui.Nested
import Deui.Read

/-! Every law's axioms, checked by `lake build`: it fails on a `sorry` or a
new axiom. -/

/-- info: 'Deui.Scene.hit_clip' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.Scene.hit_clip

/-- info: 'Deui.compose_ok' does not depend on any axioms -/
#guard_msgs in #print axioms Deui.compose_ok

/-- info: 'Deui.cached_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.cached_ok

/-- info: 'Deui.Column.inc_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Column.inc_ok

/-- info: 'Deui.Lists.map_inc_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.Lists.map_inc_ok

/-- info: 'Deui.App.play_shows' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.App.play_shows

/-- info: 'Deui.App.batches_events' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.App.batches_events

/-- info: 'Deui.App.turns_edits' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.App.turns_edits

/-- info: 'Deui.Lists.Scrolled.view_inc_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Lists.Scrolled.view_inc_ok

/-- info: 'Deui.Drawing.inc_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.Drawing.inc_ok

/-- info: 'Deui.Cached.second_ok' does not depend on any axioms -/
#guard_msgs in #print axioms Deui.Cached.second_ok

/-- info: 'Deui.layers_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.layers_ok

/-- info: 'Deui.keyed_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.keyed_ok

/-- info: 'Deui.App.applied_shows' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.App.applied_shows

/-- info: 'Deui.App.applied_keeps' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.App.applied_keeps

/-- info: 'Deui.App.play_keeps' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.App.play_keeps

/-- info: 'Deui.Lists.mapUnder_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Lists.mapUnder_ok

/-- info: 'Deui.Lists.mapUnderAt_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Lists.mapUnderAt_ok

/-- info: 'Deui.Lists.mapUnderAtU_f' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Lists.mapUnderAtU_f

/-- info: 'Deui.Lists.mapUnderAtU_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Lists.mapUnderAtU_ok

/-- info: 'Deui.Tree.drawn_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Tree.drawn_ok

/-- info: 'Deui.Tree.reading_touched' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Tree.reading_touched

/-- info: 'Deui.Tree.reading2_touched' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Tree.reading2_touched

/-- info: 'Deui.Tree.Edit.note_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Tree.Edit.note_ok

/-- info: 'Deui.Tree.renote_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.Tree.renote_ok

/-- info: 'Deui.Tree.redrawn_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.Tree.redrawn_ok

/-- info: 'Deui.Tree.refreshGuided_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.Tree.refreshGuided_eq

/-- info: 'Deui.Cached.keeping_ok' does not depend on any axioms -/
#guard_msgs in #print axioms Deui.Cached.keeping_ok

/-- info: 'Deui.Field.to_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Field.to_ok

/-- info: 'Deui.Field.put_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Field.put_ok

/-- info: 'Deui.Field.put_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Field.put_text

/-- info: 'Deui.Field.put_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Field.put_selected

/-- info: 'Deui.Field.erase_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Field.erase_ok

/-- info: 'Deui.Field.pressed_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Field.pressed_ok

/-- info: 'Deui.Field.dragged_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Field.dragged_ok

/-- info: 'Deui.Field.pressed_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Field.pressed_word

/-- info: 'Deui.Field.pressed_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Field.pressed_all

/-- info: 'Deui.Field.dragged_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Field.dragged_word

/-- info: 'Deui.Field.dragged_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Field.dragged_reach


/-- info: 'Deui.Breaks.linePieces_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Breaks.linePieces_complete

/-- info: 'Deui.Breaks.prev_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Breaks.prev_lt

/-- info: 'Deui.Breaks.lt_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Breaks.lt_next

/-- info: 'Deui.Breaks.next_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Breaks.next_le


/-- info: 'Deui.Boxes.Box.choose_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Box.choose_first

/-- info: 'Deui.Boxes.Box.broken_flatten' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.Boxes.Box.broken_flatten

/-- info: 'Deui.Boxes.Box.choose_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Box.choose_fits

/-- info: 'Deui.Boxes.Box.choose_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Box.choose_same

/-- info: 'Deui.Boxes.Box.choose_settled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Box.choose_settled

/-- info: 'Deui.Boxes.Box.place_guarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Box.place_guarded

/-- info: 'Deui.Boxes.Chosen.place_guarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Chosen.place_guarded

/-- info: 'Deui.Boxes.Box.least_le_natural' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Box.least_le_natural

/-- info: 'Deui.Boxes.Box.first_natural' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.Boxes.Box.first_natural

/-- info: 'Deui.Font.ascent_descent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Font.ascent_descent

/-- info: 'Deui.Density.px_one' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.Density.px_one

/-- info: 'Deui.Shape.moved_moved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Shape.moved_moved

/-- info: 'Deui.Boxes.Placed.marksAt_rooms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Placed.marksAt_rooms

/-- info: 'Deui.Boxes.revealed_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.revealed_same

/-- info: 'Deui.Boxes.revealed_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.revealed_shows

/-- info: 'Deui.Boxes.Chosen.stops_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Chosen.stops_all

/-- info: 'Deui.Boxes.arrowsAtFirst_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.arrowsAtFirst_eq

/-- info: 'Deui.Boxes.arrowsBetween_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.arrowsBetween_eq

/-- info: 'Deui.Boxes.Lines.firstRow_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.Boxes.Lines.firstRow_eq

/-- info: 'Deui.Boxes.Lines.lastRow_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.Boxes.Lines.lastRow_eq

/-- info: 'Deui.Boxes.Lines.arrowsAtFirst_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.Boxes.Lines.arrowsAtFirst_append

/-- info: 'Deui.Boxes.Lines.search_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Lines.search_eq

/-- info: 'Deui.Boxes.Lines.between_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Lines.between_eq

/-- info: 'Deui.Boxes.Lines.arrows_reading' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Lines.arrows_reading

/-- info: 'Deui.Boxes.Lines.arrows_lines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Lines.arrows_lines

/-- info: 'Deui.Tree.map_run' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.Tree.map_run

/-- info: 'Deui.Tree.mapped_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.Tree.mapped_ok

/-- info: 'Deui.Tree.Edit.refoldRun_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Tree.Edit.refoldRun_run

/-- info: 'Deui.Tree.Edit.fold_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Tree.Edit.fold_ok

/-- info: 'Deui.Tree.Edit.trim_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Tree.Edit.trim_ok

/-- info: 'Deui.Tree.folded_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Tree.folded_ok

/-- info: 'Deui.Cached.aside_ok' does not depend on any axioms -/
#guard_msgs in #print axioms Deui.Cached.aside_ok

/-- info: 'Deui.Tree.induct' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.Tree.induct

/-- info: 'Deui.Boxes.Box.fill_natural' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Box.fill_natural

/-- info: 'Deui.Boxes.Box.fill_least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Box.fill_least

/-- info: 'Deui.Boxes.Box.chooseBy_fill' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Box.chooseBy_fill

/-- info: 'Deui.Boxes.Box.chooseBy_kids' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.Boxes.Box.chooseBy_kids

/-- info: 'Deui.Boxes.Box.placeBy_fill' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Box.placeBy_fill

/-- info: 'Deui.Boxes.Box.placeBy_kids' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.Boxes.Box.placeBy_kids

/-- info: 'Deui.Boxes.sizes_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.sizes_whole

/-- info: 'Deui.Boxes.Fit.of_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Fit.of_whole

/-- info: 'Deui.Boxes.Chose.of_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Chose.of_full

/-- info: 'Deui.Boxes.Chose.of_extent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Chose.of_extent

/-- info: 'Deui.Boxes.Put.of_placed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Put.of_placed

/-- info: 'Deui.Boxes.Put.again_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Put.again_of

/-- info: 'Deui.Boxes.Origin.Tracks.run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Origin.Tracks.run

/-- info: 'Deui.Boxes.Hint.kids_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Hint.kids_sound

/-- info: 'Deui.Boxes.Fit.again_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Fit.again_of

/-- info: 'Deui.Boxes.fitted_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.fitted_ok

/-- info: 'Deui.Boxes.fitted_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.fitted_of

/-- info: 'Deui.run_latest' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.run_latest

/-- info: 'Deui.Boxes.Box.place_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.Boxes.Box.place_sound

/-- info: 'Deui.Boxes.Placed.roomAt_rooms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Placed.roomAt_rooms

/-- info: 'Deui.Boxes.Placed.roomsAt_rooms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Placed.roomsAt_rooms

/-- info: 'Deui.Boxes.Placed.cut_rooms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Placed.cut_rooms

/-- info: 'Deui.Boxes.Placed.cut_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Placed.cut_leaves

/-- info: 'Deui.Boxes.Box.stopsEachBy_fill' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.Boxes.Box.stopsEachBy_fill

/-- info: 'Deui.Boxes.Box.stopsBy_fill' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Box.stopsBy_fill

/-- info: 'Deui.Boxes.Choice.lines_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.Boxes.Choice.lines_eq

/-- info: 'Deui.Boxes.Laid.stops_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.Boxes.Laid.stops_eq

/-- info: 'Deui.Boxes.Box.marks_fill' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.Boxes.Box.marks_fill

/-- info: 'Deui.Boxes.Box.place_marks' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.Boxes.Box.place_marks

/-- info: 'Deui.Boxes.Chose.first_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Chose.first_marks

/-- info: 'Deui.Boxes.Chose.last_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Chose.last_marks

/-- info: 'Deui.Boxes.Laid.of_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Laid.of_reads

/-- info: 'Deui.Boxes.firstFrom_findIdx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.firstFrom_findIdx

/-- info: 'Deui.Boxes.findIdx_with' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.findIdx_with

/-- info: 'Deui.Rows.edits_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.Rows.edits_ok

/-- info: 'Deui.Boxes.Box.choose_le_natural' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Box.choose_le_natural

/-- info: 'Deui.Boxes.Box.choose_cap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Box.choose_cap

/-- info: 'Deui.Boxes.Box.placeBy_ignoresGiven' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.Boxes.Box.placeBy_ignoresGiven

/-- info: 'Deui.Boxes.Box.place_rooms_vertical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deui.Boxes.Box.place_rooms_vertical

/-- info: 'Deui.Raster.byte_count' does not depend on any axioms -/
#guard_msgs in #print axioms Deui.Raster.byte_count

/-- info: 'Deui.Raster.grid_bounded' does not depend on any axioms -/
#guard_msgs in #print axioms Deui.Raster.grid_bounded

/-- info: 'Deui.rasterByteDecEq' does not depend on any axioms -/
#guard_msgs in #print axioms Deui.rasterByteDecEq

/-- info: 'Deui.instDecidableEqRasterSource' does not depend on any axioms -/
#guard_msgs in #print axioms Deui.instDecidableEqRasterSource

/-- info: 'Deui.RasterSource.toRaster_size' does not depend on any axioms -/
#guard_msgs in #print axioms Deui.RasterSource.toRaster_size

/-- info: 'Deui.RasterSource.toRaster_bytes' does not depend on any axioms -/
#guard_msgs in #print axioms Deui.RasterSource.toRaster_bytes

/-- info: 'Deui.RasterSource.makeBytes_preserves' does not depend on any axioms -/
#guard_msgs in #print axioms Deui.RasterSource.makeBytes_preserves

/-- info: 'Deui.RasterSource.make_preserves' depends on axioms: [propext] -/
#guard_msgs in #print axioms Deui.RasterSource.make_preserves
