import Progred.Window

/-! # Candidate laws

Laws the editor might be held to, as statements with no proofs: each is a
proposition with a name, and nothing here says any of them is true. Some
are known to be false as stated. `docs/laws.md` goes through them: what
each says in plain words, which were looked at and how often
(`progred_play … fuzz … candidates`), which failed and on what, and the
laws near them that are already proved.

They're stated of `Window.step`, the whole of what an event does, where
they can be, and of the model's handlers where the event goes through the
world outside (the clipboard). The numbers are the ones in
`docs/laws.md`. -/

open Progred Progred.Boxed Deui

namespace Candidates

/-! ## 1. The document, and undo -/

/-- An event that's one thing done: not several characters typed at once,
which are several steps of a run of typing. -/
def single : App.Event → Prop
  | .text t => t.length ≤ 1
  | _ => True

/-- What one event may have done to the document, as undo sees it, from the
model before (`a`) to the model after (`b`):

- `nothing`: the document is the same, and so are undo and redo;
- `step`: one new step to undo, nothing left to redo, and undoing it gives
  the document before;
- `joined`: a keystroke joined to the run of typing before it, so that
  one undo takes back the whole run;
- `undone`, `redone`: a step taken back, or made again, and the other
  gives the document before;
- `another`: another document (a new one, or one opened), with nothing to
  undo or redo, which only happens with no changes unsaved, or from a
  prompt that asked. -/
inductive Accounted (a b : Model) : Prop
  | nothing (doc : b.doc = a.doc) (undo : b.undo.length = a.undo.length) (redo : b.redo.length = a.redo.length)
  | step (undo : b.undo.length = a.undo.length + 1) (redo : b.redo = []) (back : b.undone.sameDoc a)
  | joined (run : a.typingRun = true) (undo : b.undo.length = a.undo.length) (back : b.undone.sameDoc a.undone)
  | undone (is : b.sameDoc a.undone) (again : b.redone.sameDoc a)
  | redone (is : b.sameDoc a.redone) (back : b.undone.sameDoc a)
  | another (undo : b.undo = []) (redo : b.redo = []) (asked : a.dirty = false ∨ a.prompt.isSome)

/-- 1.1 **Every event is accounted for**: whatever an event does to the
document, undo knows of it. -/
def accounted : Prop := ∀ (w : Window) (e : App.Event), single e → Accounted w.m (w.step e).m

/-- 1.1b **A run of typing has a step to join**: while typing is a run,
there's a step to undo. -/
def run_joins : Prop := ∀ (w : Window) (e : App.Event),
  (w.m.typingRun = true → w.m.undo ≠ []) → (w.step e).m.typingRun = true → (w.step e).m.undo ≠ []

/-- An event that only moves: the arrows, Home, End, Escape, the pointer
moved or let go, the wheel, the window's size and density. -/
def moves : App.Event → Bool
  | .key code true _ =>
    [Model.keyLeft, Model.keyRight, Model.keyUp, Model.keyDown, Model.keyHome, Model.keyEnd, Model.keyEscape].contains code
  | .move .. | .scroll .. | .leave | .resize .. | .density .. | .press _ _ _ false _ _ => true
  | _ => false

/-- 1.2 **Moving leaves the document.** -/
def moving_doc : Prop := ∀ (w : Window) (e : App.Event), moves e = true → (w.step e).m.doc = w.m.doc

/-- A window with no menu open and no prompt asking: keys go to the
document. -/
def quiet (w : Window) : Prop := w.m.menu = none ∧ w.m.prompt = none

/-- Ctrl and a letter, with Shift or not. -/
def ctrl (c : Char) (shift : Bool := false) : App.Event := .key c.toNat.toUInt32 true (if shift then 3 else 2)

/-- 1.3 **Undo, then redo, as keys, gives the document back.** -/
def undo_redo : Prop := ∀ w : Window, quiet w → w.m.undo ≠ [] →
  ((w.step (ctrl 'z')).step (ctrl 'z' true)).m.sameDoc w.m

/-- 1.4 **Settling leaves the document**: moving the selection to somewhere
drawn and scrolling to it write nothing. -/
def settled_doc : Prop := ∀ w : Window, w.settled.m.doc = w.m.doc

/-- 1.5 **The library's cells aren't written**, by any event. -/
def library_kept : Prop := ∀ (w : Window) (e : App.Event) (c : CellId),
  w.m.library.any (·.1 == c) = true → (w.step e).m.doc.cells[c]? = w.m.doc.cells[c]?

/-- 1.6 **A new cell's id is new**: the document doesn't define it. -/
def fresh_new : Prop := ∀ m : Model, m.doc.cells[m.fresh.1]? = none

/-- 1.7 **No quitting with changes, unasked**: with changes unsaved and no
prompt asking, no event quits. -/
def asked_first : Prop := ∀ (w : Window) (e : App.Event),
  w.m.dirty = true → w.m.prompt = none → w.m.quitAsked = false → (w.step e).m.quitAsked = false

/-! ## 2. Text -/

/-- 2.1 **A character typed, then Backspace, leaves the document**, with
the caret in a line and nothing of it selected. -/
def typed_back : Prop := ∀ (w : Window) (sel : Selection) (caret : Nat) (rested : Bool) (c : Char),
  quiet w → w.m.selection = some sel → sel.editing = some (.line caret caret rested) →
    ((w.step (.text c.toString)).step (.key Model.keyBackspace true 0)).m.doc = w.m.doc

/-- 2.2 **A text is written as typed**: a text that can be written, retyped,
is in the document as the text typed. -/
def text_written : Prop := ∀ (m : Model) (sel : Selection) (f : Deui.Field),
  ((m.at? sel.path).bind (·.text?)).isSome → m.doc.writable m.library sel.path = true →
    ((Model.retype m sel f).at? sel.path).bind (·.text?) = some f.text

/-! ## 3. The selection -/

/-- A selection that fits its document: resting, it's on a value; open for
a value, there's none there; open for a label, it's on a record; and a
caret is in a line. -/
structure Fits (m : Model) (sel : Selection) : Prop where
  edge : sel.stage = .edge → (m.at? sel.path).isSome
  pending : sel.stage = .pending → m.at? sel.path = none
  label : sel.stage = .label → ∃ fields, m.at? sel.path = some (.record fields)
  caret : (sel.editing.any fun e => !e.picker) = true → ((m.at? sel.path).bind Model.lineOf).isSome

/-- 3.1 **The selection fits the document**, after any event, if it did
before. -/
def fits : Prop := ∀ (w : Window) (e : App.Event),
  (∀ sel, w.m.selection = some sel → Fits w.m sel) →
    ∀ sel, (w.step e).m.selection = some sel → Fits (w.step e).m sel

/-- 3.1e **A menu and a prompt aren't both open.** -/
def one_open : Prop := ∀ (w : Window) (e : App.Event),
  (w.m.menu = none ∨ w.m.prompt = none) → ((w.step e).m.menu = none ∨ (w.step e).m.prompt = none)

/-- Where a selection is: its path and its stage. -/
def place (w : Window) : Option (Path × Stage) := w.m.selection.map fun s => (s.path, s.stage)

/-- A key with nothing held. -/
def arrow (code : UInt32) : App.Event := .key code true 0

/-- An arrow that moved the selection, then the arrow back, gives the place
it was. -/
def there_back (out back : UInt32) : Prop := ∀ w : Window, quiet w → (place w).isSome →
  (place (w.step (arrow out))).isSome → place (w.step (arrow out)) ≠ place w →
    place ((w.step (arrow out)).step (arrow back)) = place w

/-- 3.2 **Right, then Left, is where it was.** -/
def right_left : Prop := there_back Model.keyRight Model.keyLeft

/-- 3.2b **Left, then Right, is where it was.** -/
def left_right : Prop := there_back Model.keyLeft Model.keyRight

/-- The window after Tab, so many times. -/
def tabs (w : Window) : Nat → Window
  | 0 => w
  | n + 1 => (tabs w n).step (.key Model.keyTab true 0)

/-- The places Tab stops at that a window draws. -/
def stops (w : Window) : List Occ :=
  w.page.pieces.flatMap fun p => p.fitted.occs.filter fun o => Model.isTabStop o.kind

/-- 3.3 **Tab ends**: from nothing selected, Tab enough times comes to
nothing selected again. -/
def tab_ends : Prop := ∀ w : Window, quiet w → w.m.selection = none → ∃ n, 0 < n ∧ (tabs w n).m.selection = none

/-- 3.4 **Tab goes through every place** it stops at, from nothing
selected. -/
def tab_every : Prop := ∀ (w : Window) (o : Occ), quiet w → w.m.selection = none → o ∈ stops w → o.kind ≠ .entryPoint →
  ∃ n sel, (tabs w n).m.selection = some sel ∧ sel.path = o.path

/-- 3.5 **Tab, then Shift+Tab, is where it was**, from a place that's still
drawn once the selection has left it. -/
def tab_back : Prop := ∀ (w : Window) (sel : Selection), quiet w → w.m.selection = some sel →
  (∃ o ∈ stops (w.step (.key Model.keyTab true 0)), o.path = sel.path) →
    place ((w.step (.key Model.keyTab true 0)).step (.key Model.keyTab true 1)) = place w

/-- 3.6 **A press selects what's under it.** -/
def press_selects : Prop := ∀ (w : Window) (x y : Float) (at_ : Point) (piece : Piece) (o : Occ) (sel : Selection),
  quiet w → (w.laid.targetAt (App.pointAt x y)) = none →
  w.page.pieceAt (App.pointAt x y - w.origin) = some (at_, piece) →
  occAt piece (App.pointAt x y - w.origin - at_) = some o → o.kind ≠ .entryPoint → Model.selectionOf o = some sel →
    (w.step (.press x y 0 true 1 0)).m.selection.map (·.path) = some sel.path

/-- 3.6b **A press on nothing selects nothing.** -/
def press_nothing : Prop := ∀ (w : Window) (x y : Float),
  quiet w → (w.laid.targetAt (App.pointAt x y)) = none →
  ((w.page.pieceAt (App.pointAt x y - w.origin)).bind fun (at_, piece) =>
    occAt piece (App.pointAt x y - w.origin - at_)) = none →
    (w.step (.press x y 0 true 1 0)).m.selection = none

/-- 3.7 **Escape, four times, leaves everything**: nothing selected, no
menu, no prompt. -/
def escape_leaves : Prop := ∀ w : Window,
  let left := (List.replicate 4 (arrow Model.keyEscape)).foldl Window.step w
  left.m.selection = none ∧ left.m.menu = none ∧ left.m.prompt = none

/-- 3.8 **The scroll is within the page**, after any event, if it was
before. -/
def scroll_within : Prop := ∀ (w : Window) (e : App.Event),
  w.scroll = w.within w.page w.scroll → (w.step e).scroll = (w.step e).within (w.step e).page (w.step e).scroll

/-- A window that shows its selection, where there's room for the whole of
it: it's between the top of what's seen and the bottom. -/
def shows (w : Window) : Prop := ∀ at_ room, w.page.selectedRoom = some (at_, room) →
  let top : Offset := (w.margin : Offset) + at_.y - room.ascent
  let bottom : Offset := (w.margin : Offset) + at_.y + room.descent
  let view : Offset := ((w.height - w.bar : Pixels) : Offset)
  (bottom - top).count + 2 * ((w.d.px 8 : Pixels) : Offset).count ≤ view.count →
    w.scroll.count ≤ top.count ∧ bottom.count ≤ w.scroll.count + view.count

/-- 3.9 **After a key, the selection shows.** -/
def key_shows : Prop := ∀ (w : Window) (code mods : UInt32),
  quiet w → quiet (w.step (.key code true mods)) → shows (w.step (.key code true mods))

/-! ## 4. The clipboard

An event that copies or pastes goes through the world outside
(`Outside.edits`, in `IO`), so these are of the model's two halves: what's
put on the clipboard (`Model.clipping`), and what a text from it does
(`Model.pasted`). -/

/-- 4.1 **What's copied reads back**: the text a selected value is copied
as is a document whose root is that value. -/
def copied_reads : Prop := ∀ (m : Model) (sel : Selection) (v : Value) (others : List (String × CellId)),
  m.selection = some sel → m.at? sel.path = some v →
    ∃ text, Model.clipping m = some text ∧ (GidText.load others text).map (·.root) = .ok (some v)

/-- 4.2 **A value pasted in an empty place is there.** -/
def pasted_value : Prop := ∀ (m : Model) (sel : Selection) (text : String) (clip : Document) (v : Value),
  m.selection = some sel → sel.editing = none → sel.stage = .pending → clip.root = some v →
  (m.doc.set sel.path v).isSome →
    (Model.pasted m text (some clip)).at? sel.path = some v

/-- 4.4 **A copied line, pasted in a line, puts its text there**: a text, a
number or a name that was copied, pasted where the caret is, is typed
there. -/
def pasted_line : Prop := ∀ (m : Model) (sel : Selection) (caret : Nat) (rested : Bool) (text : String)
    (clip : Document) (v : Value) (s : String),
  m.selection = some sel → sel.editing = some (.line caret caret rested) →
  clip.root = some v → Model.lineOf v = some s → (∀ c ∈ s.toList, c ≠ '\n' ∧ c ≠ '\r') →
    let made := Model.pasted m text (some clip)
    (made.selection.bind fun now => now.editing.map (made.typedIn now)) =
      some ((m.typedIn sel (.line caret caret rested)).put s)

end Candidates
