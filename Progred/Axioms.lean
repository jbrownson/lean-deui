import Progred.LeanEquationEditLaws
import Progred.GidText.CompactPositions
import Progred.Toolpaths
import Progred.RasterReview
import Progred.MaterialReview
import Progred.Slicing
import Progred.StockTimeline
import Progred.IdealTimelineRender
import Progred.IdealLocality
import Progred.CAD
import Progred.Completion
import Progred.Editor
import Progred.Derived.Part
import Progred.Laid
import Progred.Window
import Progred.Spec
import Progred.LibraryAttach
import Progred.StaticLibraryCheck
import Progred.Protocol
import Progred.SavedOpen

/-! Progred's laws' axioms, checked by `lake build`: it fails on a `sorry`
or a new axiom. -/

/-! ## Integrity at construction, import and input boundaries -/

/-- info: 'Progred.Value.listOf_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Value.listOf_values

/-- info: 'Progred.Spec.insert_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.insert_preserves

/-- info: 'Progred.Ordered.toList_ofList' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.Ordered.toList_ofList

/-- info: 'Progred.Position.between_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Position.between_strict

/-- info: 'Progred.Position.spread_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Position.spread_ordered

/-- info: 'Progred.Position.spread_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.Position.spread_length

/-- info: 'Progred.Value.word8_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.Value.word8_size

/-- info: 'Progred.Value.literal_sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Value.literal_sizes

/-- info: 'Progred.Value.word8_bytes8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.Value.word8_bytes8

/-- info: 'Progred.GidText.no_trailing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.GidText.no_trailing

/-- info: 'Progred.GidText.one_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.GidText.one_root

/-- info: 'Progred.GidText.write_no_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.GidText.write_no_null

/-- info: 'Progred.GidText.writeCompact_no_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.GidText.writeCompact_no_null

/-- info: 'Progred.GidText.load_writeCompactIds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.GidText.load_writeCompactIds

/-- info: 'Progred.GidText.load_writeCompactSelective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.GidText.load_writeCompactSelective

/-- info: 'Progred.GidText.writeCompactSelective_no_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.GidText.writeCompactSelective_no_null

/-- info: 'Progred.GidText.CompactPositions.load_writeImplicitPositions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Progred.GidText.CompactPositions.load_writeImplicitPositions

/-- info: 'Progred.GidText.CompactPositions.writeImplicitPositions_no_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Progred.GidText.CompactPositions.writeImplicitPositions_no_null

/-- info: 'Progred.GidText.writeCompactIds_no_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.GidText.writeCompactIds_no_null

/-- info: 'Progred.Protocol.paste_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Protocol.paste_plain

/-- info: 'Progred.Protocol.paste_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Protocol.paste_invalid

/-- info: 'Progred.Protocol.paste_structure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Protocol.paste_structure

/-- info: 'Progred.Boxed.Window.focus_lost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Window.focus_lost

/-- info: 'Progred.Boxed.menu_choice_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.menu_choice_visible

/-- info: 'Progred.Boxed.menu_choice_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.menu_choice_kept

/-- info: 'Progred.Boxed.Window.prompt_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Window.prompt_visible

/-- info: 'Progred.Boxed.Window.kept_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Window.kept_visible

/-- info: 'Progred.Boxed.Window.wheel_over_offers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Window.wheel_over_offers

/-- info: 'Progred.Model.withFresh_supply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.withFresh_supply

/-- info: 'Progred.Boxed.Window.preedit_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Window.preedit_model

/-- info: 'Progred.Boxed.Window.composing_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Window.composing_key

/-- info: 'Progred.Boxed.Window.commit_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Window.commit_text

/-- info: 'Progred.Spec.position_import' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.position_import

/-- info: 'Progred.Spec.duplicate_binder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.duplicate_binder

/-! ## Product Specification Laws (`Progred/Spec.lean`) -/

/-- info: 'Progred.Spec.undo_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.undo_history

/-- info: 'Progred.Spec.redo_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.redo_history

/-- info: 'Progred.Spec.current_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.current_eval

/-- info: 'Progred.Spec.drawing_room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.drawing_room

/-- info: 'Progred.Spec.drawing_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.drawing_order

/-- info: 'Progred.Spec.evaluation_reuse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.evaluation_reuse

/-- info: 'Progred.Spec.tab_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.tab_progress

/-- info: 'Progred.Boxed.Piece.seek_nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Piece.seek_nearest

/-- info: 'Progred.Spec.close_dirty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.close_dirty

/-- info: 'Progred.Spec.save_snapshot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.save_snapshot

/-- info: 'Progred.Spec.field_value_keeps_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.field_value_keeps_key

/-- info: 'Progred.Spec.reference_no_caret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.reference_no_caret

/-- info: 'Progred.Spec.rename_preserves_references' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.rename_preserves_references

/-- info: 'Progred.Spec.write_here' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.write_here

/-- info: 'Progred.Spec.write_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.write_apart

/-- info: 'Progred.Spec.typed_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.typed_text

/-- info: 'Progred.Spec.superseded_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.superseded_eval

/-- info: 'Progred.Model.past_undo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.past_undo

/-- info: 'Progred.Model.future_redo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.future_redo

/-- info: 'Progred.Model.future_undo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.future_undo

/-- info: 'Progred.Model.past_redo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.past_redo

/-- info: 'Progred.Model.enact_past' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.enact_past

/-- info: 'Progred.Model.joined_past' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.joined_past

/-- info: 'Progred.Derived.target_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Derived.target_fold

/-- info: 'Progred.Derived.lookup_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Derived.lookup_eq

/-- info: 'Progred.Boxed.own_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.own_shape

/-- info: 'Progred.Boxed.partForms_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.partForms_eq

/-- info: 'Progred.Document.written_here' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Document.written_here

/-- info: 'Progred.Document.written_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Document.written_apart

/-- info: 'Progred.Spec.clipping_roundTrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.clipping_roundTrip

/-- info: 'Progred.Spec.all_covers_commands' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.Spec.all_covers_commands

/-- info: 'Progred.Spec.keyed_shortcut' does not depend on any axioms -/
#guard_msgs in #print axioms Progred.Spec.keyed_shortcut

/-- info: 'Progred.Spec.key_command_perform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.key_command_perform

/-- info: 'Progred.Spec.example_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.example_clean

/-- info: 'Progred.Spec.example_dirty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.example_dirty

/-- info: 'Progred.Spec.example_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.example_copy

/-- info: 'Progred.Spec.example_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.example_error

/-- info: 'Progred.Spec.menuTaken_disabled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.menuTaken_disabled

/-- info: 'Progred.Spec.toggleProjection_perform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.toggleProjection_perform

/-- info: 'Progred.Spec.select_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.select_parent

/-- info: 'Progred.Spec.preset_perform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.preset_perform

/-- info: 'Progred.Spec.back_skips_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.back_skips_missing

/-- info: 'Progred.Spec.definition_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.definition_back

/-- info: 'Progred.Spec.back_keeps_edits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.back_keeps_edits

/-- info: 'Progred.Spec.browse_no_edit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.browse_no_edit

/-- info: 'Progred.Spec.browser_choice_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.browser_choice_visible

/-- info: 'Progred.Spec.reference_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.reference_choice

/-- info: 'Progred.Spec.reference_targets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.reference_targets

/-- info: 'Progred.Spec.browsed_definition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.browsed_definition

/-- info: 'Progred.Spec.open_beside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.open_beside

/-- info: 'Progred.Spec.open_kind_beside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.open_kind_beside

/-- info: 'Progred.Spec.focused_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.focused_value

/-- info: 'Progred.Spec.pane_folds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.pane_folds

/-- info: 'Progred.Spec.splitPane_perform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.splitPane_perform

/-- info: 'Progred.Spec.switchPane_perform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.switchPane_perform

/-- info: 'Progred.Spec.split_other_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.split_other_eq

/-- info: 'Progred.Derived.ordered_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Derived.ordered_perm

/-- info: 'Progred.Spec.controlReturn_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.controlReturn_field

/-- info: 'Progred.ProjectionFields.projected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.ProjectionFields.projected

/-- info: 'Progred.ProjectionFields.notebook' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.ProjectionFields.notebook

/-- info: 'Progred.Spec.custom_field_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.custom_field_visible

/-- info: 'Progred.Spec.notebook_field_edit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.notebook_field_edit

/-- info: 'Progred.Spec.notebook_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.notebook_fields

/-- info: 'Progred.Entries.fields_after_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Entries.fields_after_entry

/-- info: 'Progred.Entries.fieldEdit_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Entries.fieldEdit_ok

/-- info: 'Progred.Spec.custom_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.custom_projection

/-- info: 'Progred.ViewLaws.authored_projection_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.ViewLaws.authored_projection_first

/-- info: 'Progred.Spec.projection_except' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.projection_except

/-- info: 'Progred.Spec.projected_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.projected_fields

/-- info: 'Progred.Spec.drawn_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.drawn_raw

/-- info: 'Progred.Spec.raw_cell_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.raw_cell_id

/-- info: 'Progred.Spec.drawn_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.drawn_plain

/-- info: 'Progred.Spec.projected_page' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.projected_page

/-- info: 'Progred.Spec.elements_alt_stops' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.Spec.elements_alt_stops

/-- info: 'Progred.Spec.hug_alt_stops' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.Spec.hug_alt_stops

/-- info: 'Progred.Spec.diagnostic_press' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.diagnostic_press

/-- info: 'Progred.Spec.diagnostic_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.diagnostic_complete

/-- info: 'Progred.Spec.wrapped_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.wrapped_line

/-- info: 'Progred.Spec.evaluation_alt_stops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.evaluation_alt_stops

/-- info: 'Progred.Spec.lambda_alt_stops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.lambda_alt_stops

/-- info: 'Progred.Spec.let_alt_stops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.let_alt_stops

/-- info: 'Progred.Spec.braced_alt_stops' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.Spec.braced_alt_stops

/-- info: 'Progred.Spec.choose_stopMarks_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.choose_stopMarks_eq

/-- info: 'Progred.Spec.pane_stops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.pane_stops

/-- info: 'Progred.Spec.pane_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.pane_position

/-- info: 'Progred.Spec.pane_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.pane_marks

/-- info: 'Progred.Boxed.Page.presented_room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Page.presented_room

/-- info: 'Progred.Boxed.pinPanes_marks' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.Boxed.pinPanes_marks

/-- info: 'Progred.Boxed.pinChildren_marks' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.Boxed.pinChildren_marks

/-- info: 'Progred.Spec.pane_pinned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.pane_pinned

/-- info: 'Progred.Spec.reveal_across' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.reveal_across

/-- info: 'Progred.Spec.reveal_wide_caret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.reveal_wide_caret

/-- info: 'Progred.Boxed.Window.moves_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Window.moves_ok

/-- info: 'Progred.Boxed.Window.scrub_moves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Window.scrub_moves

/-- info: 'Progred.Boxed.Window.wheels_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Window.wheels_ok

/-- info: 'Progred.Spec.drawing_link_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.drawing_link_at

/-- info: 'Progred.Spec.drawing_link_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.drawing_link_overlap

/-- info: 'Progred.Spec.drawing_box_stops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.drawing_box_stops

/-- info: 'Progred.Spec.indexOfLineCol_lineColOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.indexOfLineCol_lineColOf

/-- info: 'Progred.Spec.shiftReturn_newline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.shiftReturn_newline

/-- info: 'Progred.Spec.picker_edits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.picker_edits

/-- info: 'Progred.Spec.return_chosen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.return_chosen

/-- info: 'Progred.Completion.resume_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Completion.resume_ok

/-- info: 'Progred.Completion.indexed_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Completion.indexed_ok

/-- info: 'Progred.PickerHints.answers_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.PickerHints.answers_ok

/-- info: 'Progred.PickerHints.checking_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.PickerHints.checking_site

/-- info: 'Progred.Model.rankedOffers_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.rankedOffers_perm

/-- info: 'Progred.Model.rankedOffers_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.rankedOffers_typed

/-- info: 'Progred.Model.rankedOffers_unknown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.rankedOffers_unknown

/-- info: 'Progred.Model.rankedOffers_blank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.rankedOffers_blank

/-- info: 'Progred.Spec.start_offers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.start_offers

/-- info: 'Progred.Spec.start_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.start_return

/-- info: 'Progred.Spec.leave_empty_notebook' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.leave_empty_notebook

/-- info: 'Progred.Spec.library_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.library_start

/-- info: 'Progred.Spec.template_taken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.template_taken

/-- info: 'Progred.Spec.root_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.root_search

/-- info: 'Progred.Spec.exact_offers_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.exact_offers_first

/-- info: 'Progred.Spec.abbreviation_found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.abbreviation_found

/-- info: 'Progred.Model.searchOffers_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.searchOffers_eq

/-- info: 'Progred.Spec.records_before_definitions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.records_before_definitions

/-- info: 'Progred.Model.mem_exactOffers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.mem_exactOffers

/-- info: 'Progred.Spec.local_reference_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.local_reference_first

/-- info: 'Progred.Spec.tab_opens_picker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.tab_opens_picker

/-- info: 'Progred.Spec.change_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.change_operator

/-- info: 'Progred.Spec.customOffers_included' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.customOffers_included

/-- info: 'Progred.Spec.open_libraries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.open_libraries

/-- info: 'Progred.Spec.library_merge_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.library_merge_lookup

/-- info: 'Progred.Spec.accounted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.accounted

/-- info: 'Progred.Spec.run_joins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.run_joins

/-- info: 'Progred.Spec.moving_doc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.moving_doc

/-- info: 'Progred.Spec.undo_redo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.undo_redo

/-- info: 'Progred.Spec.settled_doc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.settled_doc

/-- info: 'Progred.Spec.asked_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.asked_first

/-- info: 'Progred.Spec.blob_spelling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.blob_spelling

/-- info: 'Progred.Spec.blob_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.blob_incomplete

/-- info: 'Progred.Spec.integer_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.integer_range

/-- info: 'Progred.Spec.decimal_edit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.decimal_edit

/-- info: 'Progred.Spec.begin_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.begin_field

/-- info: 'Progred.Spec.text_written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.text_written

/-- info: 'Progred.Spec.one_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.one_open

/-- info: 'Progred.Spec.writable_set_library' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.writable_set_library

/-- info: 'Progred.Spec.writable_delete_library' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.writable_delete_library

/-- info: 'Progred.Spec.press_selects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.press_selects

/-- info: 'Progred.Spec.hover_selects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.hover_selects

/-- info: 'Progred.Spec.container_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.container_space

/-- info: 'Progred.Spec.select_all_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.select_all_text

/-- info: 'Progred.Spec.select_all_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.select_all_root

/-- info: 'Progred.Spec.section_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.section_space

/-- info: 'Progred.Spec.section_revealed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.section_revealed

/-- info: 'Progred.Spec.section_stops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.section_stops

/-- info: 'Progred.Spec.section_press' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.section_press

/-- info: 'Progred.Spec.offers_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.offers_visible

/-- info: 'Progred.Spec.caption_no_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.caption_no_target

/-- info: 'Progred.Spec.heading_no_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.heading_no_target

/-- info: 'Progred.Spec.whitespace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.whitespace

/-- info: 'Progred.Spec.press_nothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.press_nothing

/-- info: 'Progred.Spec.escape_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.escape_leaves

/-- info: 'Progred.Spec.scroll_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.scroll_within

/-- info: 'Progred.Spec.reset_panes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.reset_panes

/-- info: 'Progred.Spec.key_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.key_shows

/-- info: 'Progred.Spec.text_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.text_shows

/-- info: 'Progred.Spec.reveal_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.reveal_stays

/-- info: 'Progred.Spec.scrub_vertical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.scrub_vertical

/-- info: 'Progred.Spec.scrub_batches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.scrub_batches

/-- info: 'Progred.Spec.scrub_drag_single_undo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.scrub_drag_single_undo

/-- info: 'Progred.Spec.link_press_selects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.link_press_selects

/-- info: 'Progred.Spec.copied_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.copied_reads

/-- info: 'Progred.Spec.pasted_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.pasted_value

/-- info: 'Progred.Spec.paste_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.paste_query

/-- info: 'Progred.Spec.paste_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.paste_empty

/-- info: 'Progred.Spec.paste_same_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.paste_same_text

/-- info: 'Progred.Spec.pasted_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.pasted_line

/-- info: 'Progred.Spec.paste_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.paste_text

/-- info: 'Progred.Spec.save_then_open_doc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.save_then_open_doc

/-- info: 'Progred.Spec.save_ok_clears_dirty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.save_ok_clears_dirty

/-- info: 'Progred.Spec.undo_after_save' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.undo_after_save

/-- info: 'Progred.Spec.save_err_keeps_dirty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.save_err_keeps_dirty

/-- info: 'Progred.Spec.open_err_keeps_doc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.open_err_keeps_doc

/-- info: 'Progred.Spec.history_hole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.history_hole

/-- info: 'Progred.Spec.copy_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.copy_refused

/-- info: 'Progred.Spec.cut_then_paste_restores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.cut_then_paste_restores

/-! ## Core Product & Engine Laws -/

/-- info: 'Progred.Model.defined_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.defined_other

/-- info: 'Progred.Entries.edits_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Entries.edits_ok

/-- info: 'Progred.Editor.source_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Editor.source_ok

/-- info: 'Progred.Model.back_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.back_ok

/-- info: 'Progred.Model.back_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.back_cells

/-- info: 'Progred.Value.written_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Value.written_back

/-- info: 'Progred.Value.written_written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Value.written_written

/-- info: 'Progred.Value.put_lands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Value.put_lands

/-- info: 'Progred.Document.split_path' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.Document.split_path

/-- info: 'Progred.Document.location_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Document.location_value

/-- info: 'Progred.Document.written_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Document.written_back

/-- info: 'Progred.Document.written_written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Document.written_written

/-- info: 'Progred.Document.setAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Document.setAt_eq

/-- info: 'Progred.Document.deleteAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Document.deleteAt_eq

/-- info: 'Progred.Model.Write.place_made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.Write.place_made

/-- info: 'Progred.Model.write_doc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.write_doc

/-- info: 'Progred.Model.covers_sameDoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.covers_sameDoc

/-- info: 'Progred.Derived.rewrite_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Derived.rewrite_ok

/-- info: 'Progred.Derived.treed_df_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Derived.treed_df_ok

/-- info: 'Progred.Derived.missed_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Derived.missed_node

/-- info: 'Progred.Model.write_undone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.write_undone

/-- info: 'Progred.Model.undone_redone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.undone_redone

/-- info: 'Progred.Model.redone_undone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.redone_undone

/-- info: 'Progred.Model.opened_doc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.opened_doc

/-- info: 'Progred.Model.typedIn_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.typedIn_line

/-- info: 'Progred.Model.typedIn_line_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.typedIn_line_ok

/-- info: 'Progred.Model.retype_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.retype_typed

/-- info: 'Progred.Editor.emitted_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Editor.emitted_all

/-- info: 'Progred.Model.enact_joined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.enact_joined

/-- info: 'Progred.Hex.ofHex?_hex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Hex.ofHex?_hex

/-- info: 'Progred.Hex.bytes?_bytesChars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Hex.bytes?_bytesChars

/-- info: 'Progred.GidText.lex_spell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.GidText.lex_spell

/-- info: 'Progred.GidText.File.read_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.GidText.File.read_pieces

/-- info: 'Progred.GidText.File.document_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.GidText.File.document_of

/-- info: 'Progred.GidText.load_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.GidText.load_write

/-- info: 'Progred.GidText.compact_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.GidText.compact_tokens

/-- info: 'Progred.GidText.load_writeCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.GidText.load_writeCompact

/-- info: 'Progred.GidText.Syn.itemsValue_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.GidText.Syn.itemsValue_order

/-- info: 'Progred.Ordered.ascending' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.Ordered.ascending

/-- info: 'Progred.Ordered.toList_inj' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.Ordered.toList_inj

/-- info: 'Progred.Ordered.toList_set' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.Ordered.toList_set

/-- info: 'Progred.Ordered.toList_erase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.Ordered.toList_erase

/-- info: 'Progred.Ordered.get?_set_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.Ordered.get?_set_same

/-- info: 'Progred.Sorted.landing_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.Sorted.landing_ok

/-- info: 'Progred.Derived.owned_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Derived.owned_ok

/-- info: 'Progred.Derived.partOf_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Derived.partOf_ok

/-- info: 'Progred.Form.same_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.Form.same_sound

/-- info: 'Progred.Boxed.forms_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.forms_ok

/-- info: 'Progred.Boxed.laid_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.laid_ok

/-- info: 'Progred.Boxed.formed_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.formed_ok

/-- info: 'Progred.Boxed.paged_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.paged_ok

/-- info: 'Progred.Boxed.paged_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.paged_pieces

/-- info: 'Progred.Boxed.Kept.pieces_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Kept.pieces_eq

/-- info: 'Progred.Boxed.Kept.height_eq_page' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Kept.height_eq_page

/-- info: 'Progred.Boxed.Page.betweenFrom_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Page.betweenFrom_eq

/-- info: 'Progred.Boxed.Page.pieceAtFrom_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Page.pieceAtFrom_eq

/-- info: 'Progred.Boxed.Page.selectedRoomFrom_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.Boxed.Page.selectedRoomFrom_eq

/-- info: 'Progred.Boxed.Page.selectedTextFrom_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Page.selectedTextFrom_eq

/-- info: 'Progred.Form.box_fill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Form.box_fill

/-- info: 'Progred.Form.box_every' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Form.box_every

/-- info: 'Progred.Boxed.boxed_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.boxed_plain

/-- info: 'Progred.Boxed.fit_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.fit_ok

/-- info: 'Progred.Boxed.fit_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.fit_of

/-- info: 'Progred.Boxed.piece_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.piece_of

/-- info: 'Progred.Derived.ownedU_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Derived.ownedU_ok

/-- info: 'Progred.Derived.ownedU_miss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Derived.ownedU_miss

/-- info: 'Progred.Derived.partOfU_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Derived.partOfU_ok

/-- info: 'Progred.Boxed.pieceU_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.pieceU_ok

/-- info: 'Progred.Boxed.Page.pieces_selectedRoom_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Page.pieces_selectedRoom_bounds

/-- info: 'Progred.Boxed.holds_skips' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.holds_skips

/-- info: 'Progred.Boxed.tab_skips' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.Boxed.tab_skips

/-- info: 'Progred.Boxed.Fitted.of_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Fitted.of_true

/-- info: 'Progred.Boxed.Fitted.find_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Fitted.find_of

/-- info: 'Progred.Boxed.Fitted.roomAt_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Fitted.roomAt_of

/-- info: 'Progred.Boxed.Piece.of_drawn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Piece.of_drawn

/-- info: 'Progred.Boxed.Piece.lines_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Piece.lines_eq

/-- info: 'Progred.Boxed.Piece.arrows_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Piece.arrows_eq

/-- info: 'Progred.Boxed.Piece.of_room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Piece.of_room

/-- info: 'Progred.Boxed.Fitted.tab_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Fitted.tab_of

/-- info: 'Progred.Editor.run_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Editor.run_base

/-- info: 'Progred.Boxed.Window.pageFor_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Window.pageFor_eq

/-- info: 'Progred.Boxed.Window.settled_grounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Window.settled_grounded

/-- info: 'Progred.Boxed.Window.step_grounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Window.step_grounded

/-- info: 'Progred.Boxed.Window.play_grounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Window.play_grounded

/-- info: 'Progred.Boxed.Window.start_grounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Window.start_grounded

/-- info: 'Progred.Boxed.laidNext_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.laidNext_run

/-- info: 'Progred.Boxed.editRows_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.editRows_ok

/-- info: 'Progred.Boxed.parts_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.parts_ok

/-- info: 'Progred.Boxed.Window.step_follows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Window.step_follows

/-- info: 'Progred.Boxed.Window.frame_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Window.frame_ok

/-- info: 'Progred.Boxed.Window.play_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Window.play_frame

/-- info: 'Progred.Spec.container_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.container_direction

/-- info: 'Progred.Spec.menu_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.menu_ends

/-- info: 'Progred.Spec.menu_shortcut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.menu_shortcut

/-- info: 'Progred.Spec.authoring_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.authoring_lists

/-- info: 'Progred.Spec.authoring_choices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.authoring_choices

/-- info: 'Progred.Spec.projection_field_offer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.projection_field_offer

/-! ## Implicit CAD and sampled CAM movement laws -/

/-- info: 'Progred.CAD.meet_inside' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.CAD.meet_inside

/-- info: 'Progred.CAD.cut_subset' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.CAD.cut_subset

/-- info: 'Progred.CAD.cut_disjoint' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.CAD.cut_disjoint

/-- info: 'Progred.CAD.row_starts_retracted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.CAD.row_starts_retracted

/-- info: 'Progred.CAD.row_ends_retracted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.CAD.row_ends_retracted

/-- info: 'Progred.CAD.row_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.CAD.row_length

/-- info: 'Progred.CAD.diagonal_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.CAD.diagonal_count

/-- info: 'Progred.CAD.consecutive_count' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.CAD.consecutive_count

/-- info: 'Progred.CAD.paths_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.CAD.paths_append

/-! ## Lean source import boundary -/

/-- info: 'Progred.LeanData.checked_bytes' does not depend on any axioms -/
#guard_msgs in #print axioms Progred.LeanData.checked_bytes
/-- info: 'Progred.CAD.ReviewProgram.finish_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.CAD.ReviewProgram.finish_checked

/-- info: 'Progred.CAD.mapPaths_rows' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.CAD.mapPaths_rows

/-- info: 'Progred.CAD.mapPaths_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.CAD.mapPaths_append

/-- info: 'Progred.CAD.Face.inverse_inverse' does not depend on any axioms -/
#guard_msgs in #print axioms Progred.CAD.Face.inverse_inverse

/-- info: 'Progred.CAD.orientedSweeps_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.CAD.orientedSweeps_append

/-- info: 'Progred.Symbolic.reify_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Symbolic.reify_correct

/-! ## Explicit field choices in drawings -/

/-- info: 'Progred.ListAction.append_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.ListAction.append_prefix

/-- info: 'Progred.ListAction.append_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.ListAction.append_fresh

/-- info: 'Progred.ListAction.append_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.ListAction.append_grows

/-- info: 'Progred.Spec.append_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.append_relative

/-- info: 'Progred.Spec.choice_relative' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.Spec.choice_relative

/-- info: 'Progred.Spec.choice_writes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.choice_writes

/-- info: 'Progred.Spec.choice_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.choice_refuses

/-- info: 'Progred.Spec.choice_accounted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.choice_accounted

/-- info: 'Progred.Spec.choice_undo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.choice_undo

/-- info: 'Progred.Spec.outline_visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Spec.outline_visit

/-- info: 'Progred.Laws.focusTextLink_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Laws.focusTextLink_silent

/-- info: 'Progred.Laws.pressDocument_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Laws.pressDocument_valid


/-! ## Sampled stock time and view ownership -/

/-- info: 'Progred.StockTimeline.prefix_records' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.StockTimeline.prefix_records

/-- info: 'Progred.StockTimeline.local_records_reused' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.StockTimeline.local_records_reused

/-- info: 'Progred.Model.seekView_doc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.seekView_doc


/-! ## General oriented ideal volume time and bounded retained intervals -/

/-- info: 'Progred.CAD.IdealSweep.prefixRows_flatten' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.CAD.IdealSweep.prefixRows_flatten

/-- info: 'Progred.CAD.IdealSweep.SweepRows.prefix_sweeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.CAD.IdealSweep.SweepRows.prefix_sweeps

/-- info: 'Progred.IdealTimeline.classify_keeps_anchor' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.IdealTimeline.classify_keeps_anchor

/-- info: 'Progred.IdealTimeline.classify_constant' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.IdealTimeline.classify_constant

/-- info: 'Progred.IdealTimeline.insert_withinBudget' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.IdealTimeline.insert_withinBudget

/-- info: 'Progred.KindAuthoring.labels_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.KindAuthoring.labels_perm

/-- info: 'Progred.KindAuthoring.instance_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.KindAuthoring.instance_field

/-- info: 'Progred.KindAuthoring.instance_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.KindAuthoring.instance_kind

/-- info: 'Progred.KindAuthoring.definition_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.KindAuthoring.definition_fields

/-- info: 'Progred.KindAuthoring.definition_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.KindAuthoring.definition_kind

/-- info: 'Progred.KindAuthoring.preferParts_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.KindAuthoring.preferParts_mem

/-- info: 'Progred.Model.defineKind_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.defineKind_stale

/-- info: 'Progred.Model.defineKind_readOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.defineKind_readOnly


/-- info: 'Progred.Model.defineKind_retargeted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.defineKind_retargeted

/-! ## View-local orbit and retained model-space lookup -/

/-- info: 'Progred.OrbitCamera.of_home' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.OrbitCamera.of_home

/-- info: 'Progred.OrbitSurface.find_key' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.OrbitSurface.find_key

/-- info: 'Progred.Model.orbitView_doc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.orbitView_doc

/-- info: 'Progred.OrbitSurface.Surface.mesh_bytes' does not depend on any axioms -/
#guard_msgs in #print axioms Progred.OrbitSurface.Surface.mesh_bytes

/-- info: 'Progred.OrbitSurface.previousFor_key' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.OrbitSurface.previousFor_key

/-- info: 'Progred.StockRender.pairHeight_eq_of_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.StockRender.pairHeight_eq_of_support

/-- info: 'Progred.StockRender.PackedStock.field_eq_of_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.StockRender.PackedStock.field_eq_of_support


/-- info: 'Progred.IdealLocality.added_cannot_change' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.IdealLocality.added_cannot_change

/-- info: 'Progred.IdealLocality.removed_cannot_change' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.IdealLocality.removed_cannot_change

/-- info: 'Progred.Additive.validateLayerOrder_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Additive.validateLayerOrder_exact


/-- info: 'Progred.Additive.layerSlabsFromBoundaries_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Additive.layerSlabsFromBoundaries_exact

/-- info: 'Progred.Additive.sampleLevels_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Additive.sampleLevels_order

/-- info: 'Progred.ListReorder.Move.destination_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.ListReorder.Move.destination_valid

/-- info: 'Progred.ListReorder.Move.keeps_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.ListReorder.Move.keeps_other

/-- info: 'Progred.ListReorder.Move.untouched_order' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.ListReorder.Move.untouched_order

/-- info: 'Progred.ListReorder.Move.same_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.ListReorder.Move.same_length

/-- info: 'Progred.ListReorder.Move.at_destination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.ListReorder.Move.at_destination

/-- info: 'Progred.ListReorder.readdress_unaffected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.ListReorder.readdress_unaffected

/-- info: 'Progred.Model.contextEntries_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.contextEntries_legal

/-- info: 'Progred.Model.contextMenu_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.contextMenu_legal

/-- info: 'Progred.Model.contextEntries_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.contextEntries_complete

/-- info: 'Progred.Model.contextAvailable_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.contextAvailable_sound

/-- info: 'Progred.ProjectionStarter.declared_existing_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.ProjectionStarter.declared_existing_refused

/-- info: 'Progred.ProjectionStarter.slot_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.ProjectionStarter.slot_field

/-- info: 'Progred.ProjectionStarter.row_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.ProjectionStarter.row_children

/-- info: 'Progred.ProjectionStarter.layout_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.ProjectionStarter.layout_rows

/-- info: 'Progred.ProjectionStarter.ids_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.ProjectionStarter.ids_exact

/-- info: 'Progred.ProjectionStarter.declared_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.ProjectionStarter.declared_values

/-- info: 'Progred.ProjectionStarter.installed_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.ProjectionStarter.installed_other

/-- info: 'Progred.Model.starter_noTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.starter_noTarget

/-- info: 'Progred.Display.Hint.layoutColumn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Display.Hint.layoutColumn

/-- info: 'Progred.Display.Hint.layoutListItem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Display.Hint.layoutListItem

/-- info: 'Progred.Display.Hint.layoutListFollow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Display.Hint.layoutListFollow

/-- info: 'Progred.Boxed.layoutChildren_suppressed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.layoutChildren_suppressed

/-- info: 'Progred.Boxed.layoutSource_unknown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.layoutSource_unknown

/-- info: 'Progred.Boxed.layoutSource_wrongParams' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.layoutSource_wrongParams

/-! ## Local static library attachment and reload -/

/-- info: 'Progred.LibraryAttach.static_projection_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.LibraryAttach.static_projection_mem

/-- info: 'Progred.LibraryAttach.static_layout_no_requests' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.LibraryAttach.static_layout_no_requests

/-- info: 'Progred.Model.reload_keeps_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.reload_keeps_graph

/-- info: 'Progred.Model.attached_undo_snapshot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.attached_undo_snapshot

/-- info: 'Progred.Model.back_libraries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.back_libraries

/-- info: 'Progred.Protocol.attach_failed_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Protocol.attach_failed_preserves

/-- info: 'Progred.Protocol.reload_result_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Protocol.reload_result_preserves

/-- info: 'Progred.Protocol.reload_failed_cache' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Protocol.reload_failed_cache

/-- info: 'Progred.LibraryAttach.appended_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.LibraryAttach.appended_cells

/-- info: 'Progred.LibraryAttach.appended_other_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.LibraryAttach.appended_other_field

/-- info: 'Progred.Protocol.library_unrelated_reply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Protocol.library_unrelated_reply

/-- info: 'Progred.Protocol.reload_unrelated_reply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Protocol.reload_unrelated_reply

/-- info: 'Progred.Model.sourceListAllowed_unmarked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.sourceListAllowed_unmarked

/-- info: 'Progred.Model.sourceListAllowed_compilerRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.sourceListAllowed_compilerRoot

/-- info: 'Progred.Model.contextSwap_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.contextSwap_legal
/-- info: 'Progred.Additive.LayerStrategy.validate_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Additive.LayerStrategy.validate_exact

/-- info: 'Progred.Additive.makeLayerStrategy_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Additive.makeLayerStrategy_exact

/-- info: 'Progred.Additive.makeLayerStrategy_policy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Additive.makeLayerStrategy_policy

/-- info: 'Progred.Additive.observedLayerPaths_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Additive.observedLayerPaths_components

/-- info: 'Progred.Additive.bandAdjustment_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Additive.bandAdjustment_outside

/-- info: 'Progred.Additive.bandAdjustment_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Additive.bandAdjustment_inside

/-! ## Minimal self-contained static library export -/

/-- info: 'Progred.StaticLibrary.closure_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.StaticLibrary.closure_root

/-- info: 'Progred.StaticLibrary.closure_only_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.StaticLibrary.closure_only_local

/-- info: 'Progred.StaticLibrary.reach_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.StaticLibrary.reach_values

/-- info: 'Progred.StaticLibrary.reach_dependencies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.StaticLibrary.reach_dependencies

/-- info: 'Progred.StaticLibrary.export_is_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.StaticLibrary.export_is_closure

/-- info: 'Progred.StaticLibrary.export_payload_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.StaticLibrary.export_payload_roundtrip

/-- info: 'Progred.Protocol.exported_readOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Protocol.exported_readOnly

/-- info: 'Progred.Protocol.exported_preservesRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Protocol.exported_preservesRead

/-- info: 'Progred.SavedOpen.sameDocument_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.SavedOpen.sameDocument_iff

/-- info: 'Progred.SavedOpen.sameHistory_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.SavedOpen.sameHistory_iff

/-- info: 'Progred.SavedOpen.Snapshot.matches_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.SavedOpen.Snapshot.matches_sound

/-- info: 'Progred.SavedOpen.failed_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.SavedOpen.failed_keeps

/-- info: 'Progred.SavedOpen.Job.stale_inert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.SavedOpen.Job.stale_inert

/-- info: 'Progred.SavedOpen.Job.cancelled_inert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.SavedOpen.Job.cancelled_inert

/-- info: 'Progred.SavedOpen.loaded_installs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.SavedOpen.loaded_installs

/-- info: 'Progred.Boxed.PreparedPage.assemble_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.PreparedPage.assemble_exact

/-- info: 'Progred.Boxed.PreparedPage.projectionEdits_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.PreparedPage.projectionEdits_run

/-- info: 'Progred.SavedOpen.compatibleRead_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.SavedOpen.compatibleRead_sound

/-! ## Ordered authored CAM review scopes -/

/-- info: 'Progred.ReviewTree.weight_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.ReviewTree.weight_exact

/-- info: 'Progred.ReviewTree.annotate_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.ReviewTree.annotate_exact

/-- info: 'Progred.ReviewTree.locate_partition' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.ReviewTree.locate_partition

/-- info: 'Progred.ReviewTree.locate_focused_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.ReviewTree.locate_focused_prefix

/-- info: 'Progred.ReviewTree.annotated_span_matches' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.ReviewTree.annotated_span_matches

/-- info: 'Progred.CamReview.rowCount_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.CamReview.rowCount_exact

/-- info: 'Progred.CamReview.fromPreparedTree_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.CamReview.fromPreparedTree_world

/-- info: 'Progred.CamReview.fromPreparedTree_focused_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.CamReview.fromPreparedTree_focused_prefix

/-- info: 'Progred.Model.focusReviewGroup_doc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.focusReviewGroup_doc

/-! ## Sampled raster level composition -/

/-- info: 'Progred.CAD.RasterReview.levelRows_rowCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.CAD.RasterReview.levelRows_rowCount

/-- info: 'Progred.CAD.RasterReview.raisedPoint_xy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.CAD.RasterReview.raisedPoint_xy

/-- info: 'Progred.CAD.RasterReview.raisedPoint_z' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.CAD.RasterReview.raisedPoint_z

/-- info: 'Progred.CAD.RasterReview.raisedRow_pointCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.CAD.RasterReview.raisedRow_pointCount

/-- info: 'Progred.CAD.RasterReview.rowMoves_cut_targets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.CAD.RasterReview.rowMoves_cut_targets

/-- info: 'Progred.CAD.RasterReview.rowMoves_first_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.CAD.RasterReview.rowMoves_first_height

/-- info: 'Progred.CAD.RasterReview.levelPaths_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.CAD.RasterReview.levelPaths_exact

/-- info: 'Progred.CAD.RasterReview.checkedSelection_keeps' does not depend on any axioms -/
#guard_msgs in #print axioms Progred.CAD.RasterReview.checkedSelection_keeps

/-- info: 'Progred.CAD.RasterReview.checkedSelection_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.CAD.RasterReview.checkedSelection_limits

/-! ## Sequential material review: Boolean membership and row selection -/

/-- info: 'Progred.CAD.MaterialReview.remaining_empty' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.CAD.MaterialReview.remaining_empty

/-- info: 'Progred.CAD.MaterialReview.remaining_subset' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.CAD.MaterialReview.remaining_subset

/-- info: 'Progred.CAD.MaterialReview.remaining_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.CAD.MaterialReview.remaining_append

/-- info: 'Progred.CAD.MaterialReview.witnessedRows_length_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.CAD.MaterialReview.witnessedRows_length_le

/-- info: 'Progred.CAD.MaterialReview.GroupEvidence.all_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.CAD.MaterialReview.GroupEvidence.all_exact
