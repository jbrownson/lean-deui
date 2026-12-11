import Progred.Editor
import Progred.Derived.Part
import Progred.Laid

/-! Progred's laws' axioms, checked by `lake build`: it fails on a `sorry`
or a new axiom. -/

/-- info: 'Progred.Editor.view_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Editor.view_ok

/-- info: 'Progred.Editor.relaid_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Editor.relaid_view

/-- info: 'Progred.Editor.settle_grounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Editor.settle_grounded

/-- info: 'Progred.Editor.applied_grounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Editor.applied_grounded

/-- info: 'Progred.Editor.play_grounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Editor.play_grounded

/-- info: 'Progred.Editor.laidOf_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Editor.laidOf_view

/-- info: 'Progred.Display.reach_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.Display.reach_agree

/-- info: 'Progred.Model.defined_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.defined_other

/-- info: 'Progred.Display.input_of_not_touched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Display.input_of_not_touched

/-- info: 'Progred.Entries.edits_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Entries.edits_ok

/-- info: 'Progred.Editor.source_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Editor.source_ok

/-- info: 'Progred.Editor.part_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Editor.part_ok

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

/-- info: 'Progred.Derived.lines_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Derived.lines_ok

/-- info: 'Progred.Derived.treed_df_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Derived.treed_df_ok

/-- info: 'Progred.Derived.missed_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Derived.missed_node

/-- info: 'Progred.Derived.lines_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Derived.lines_inside

/-- info: 'Progred.Derived.part_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Derived.part_ok

/-- info: 'Progred.Model.write_undone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.write_undone

/-- info: 'Progred.Model.undone_redone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.undone_redone

/-- info: 'Progred.Model.redone_undone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.redone_undone

/-- info: 'Progred.Model.opened_doc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Model.opened_doc

/-- info: 'Progred.measure_width' does not depend on any axioms -/
#guard_msgs in #print axioms Progred.measure_width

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

/-- info: 'Progred.Form.box_fill' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.Form.box_fill

/-- info: 'Progred.Form.box_every' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Progred.Form.box_every

/-- info: 'Progred.Boxed.boxed_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.boxed_plain

/-- info: 'Progred.Boxed.fit_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.fit_ok

/-- info: 'Progred.Boxed.fit_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.fit_of

/-- info: 'Progred.Boxed.piece_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.piece_of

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

/-- info: 'Progred.Boxed.Piece.of_room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Piece.of_room

/-- info: 'Progred.Boxed.Fitted.tab_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Boxed.Fitted.tab_of
