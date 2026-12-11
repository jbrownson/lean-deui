import Progred.Moves
import Progred.Cards
import Progred.Laid

/-!
The editor in a window that's drawn as boxes: the document's page under
the menu bar, and over it the card of offers, the open menu and a prompt,
each placed from the room of what it's for. An event is answered by the
editor's own handlers (`Progred/Editing.lean`), which read what's drawn
through the boxes (`Boxed.reading`): what a key or a press does to the
document is theirs, and only where things are is read here.

The page is kept between events (`Progred/Laid.lean`): the window holds
it as a `Kept` of its own model and setting, and an edit of the model
moves it by the layout's derivative. What's over the document is laid
out again from the state at each event and each drawing.
-/

namespace Progred.Boxed

open Deui Deui.Boxes

/-- The margin round the page. -/
def marginAt (d : Density) : Pixels := d.px 20

/-- What the page is laid out for in a window: its density, the room
between its margins, and the ribbon. -/
def settingOf (d : Density) (width : Pixels) : Setting := ⟨d, width - marginAt d - marginAt d, d.px 720⟩

/-- The window: the editor's state, and what of the window isn't the
editor's, in pixels of the screen's; and the page, laid out, which by
its type is this model's for this window. The model is one taken up,
with nothing noted (`takenUp`), so the edits a handler's model comes to
say all the handler did to it (`Editor.emitted_all`). -/
structure Window where
  m : Model
  takenUp : m.base = m.toRead := by rfl
  d : Density
  width : Pixels
  height : Pixels
  /-- How far down the page, with its margins, the top of the room under
  the menu bar is. -/
  scroll : Offset := 0
  pointer : Option Point := none
  layout : Kept (settingOf d width) m := Kept.of _ _

namespace Window

def setting (w : Window) : Setting := settingOf w.d w.width

def look (w : Window) : Look := w.setting.look

def margin (w : Window) : Pixels := marginAt w.d

/-- The menu bar's height. -/
def bar (w : Window) : Pixels := w.d.px Model.bar

/-- The window's page. -/
def page (w : Window) : Page := ⟨w.layout.pieces⟩

/-- The window with its model edited: the page is moved by the layout's
derivative. -/
def edited (w : Window) (es : List Model.Edit) : Window :=
  { w with m := run Editor.edits es w.m, takenUp := Editor.run_base es w.m w.takenUp, layout := w.layout.moved _ es }

/-- The window at another size or density: the page is laid out for it. -/
def sized (w : Window) (d : Density) (width height : Pixels) : Window :=
  { w with d, width, height, layout := w.layout.moved (settingOf d width) [] }

/-- The page of a model an event is passing through: the edits the model
has come to since the window's are run through the layout's derivative,
and only what they touch is laid out. -/
def pageFor (w : Window) (m : Model) : Page := ⟨(w.layout.moved w.setting m.emitted).pieces⟩

/-- What the editor's handlers read of what's drawn, in this window. -/
def reading (w : Window) : Model.Reading := Boxed.reading w.pageFor

/-- Something over the document, placed: where its baseline starts from
the window's top left. -/
structure Over where
  at_ : Point
  placed : Boxes.Placed Target

/-- A box over the document placed with its top left at a point. -/
def over (left top : Offset) (box : Box Target) : Over :=
  let chosen := box.chosen box.natural.width box.natural.width
  ⟨⟨left, top + chosen.extent.ascent⟩, chosen.place⟩

/-- Everything the window draws, with its place. -/
structure Laid where
  page : Page
  /-- Where the page's top left is, from the window's. -/
  origin : Point
  /-- The menu bar, then what's over the document, the topmost last. -/
  overs : List Over

/-- How far `box`, with its left at `left`, is to move left to be all in
the window, if it can be. -/
def kept (w : Window) (left : Offset) (box : Box Target) : Offset :=
  let most : Offset := (w.width : Offset) - box.natural.width
  if most.count < left.count then (if most.count < 0 then 0 else most) else left

def laid (w : Window) : Laid :=
  let l := w.look
  let page := w.page
  let origin : Point := ⟨w.margin, ((w.bar + w.margin : Pixels) : Offset) - w.scroll⟩
  let bar := over 0 0 (menuBar l w.width w.m)
  -- The offers, under the caret of what's being typed.
  let offers : List Over :=
    match offersCard l w.m, typing w.m page with
    | some card, some (f, at_, room) =>
      let left : Offset := origin.x + at_.x + caretAlong l f.text f.caret
      [over (kept w left card) (origin.y + at_.y + room.descent + w.d.px 4) card]
    | _, _ => []
  -- The open menu, under its heading.
  let menu : List Over :=
    match w.m.menu with
    | some (i, cursor) =>
      match Menu.all[i]?, bar.placed.rooms.find? fun (mark, _, _) => mark == .menu i with
      | some menu, some (_, at_, _) =>
        [over (bar.at_.x + at_.x) w.bar (menuCard l menu cursor (Model.menuEnabled w.m i))]
      | _, _ => []
    | none => []
  -- A prompt, under the bar and across the window's middle.
  let prompt : List Over :=
    match w.m.prompt.bind (promptCard l w.width) with
    | some card => [over ((w.width - card.natural.width).half) (w.bar + w.d.px 48 : Pixels) card]
    | none => []
  ⟨page, origin, bar :: offers ++ menu ++ prompt⟩

/-- What of what's over the document a point is on: the topmost's,
innermost. -/
def Laid.targetAt (laid : Laid) (p : Point) : Option Target :=
  laid.overs.reverse.findSome? fun o => (o.placed.marksAt (p - o.at_)).head?

/-- Where a target is: the left end of its baseline from the window's top
left, and its room. -/
def Laid.roomOf (laid : Laid) (t : Target) : Option (Point × Extent) :=
  laid.overs.findSome? fun o =>
    (o.placed.rooms.find? fun (mark, _, _) => mark == t).map fun (_, at_, room) => (o.at_ + at_, room)

/-- A scroll kept within the page. -/
def within (w : Window) (page : Page) (scroll : Offset) : Offset :=
  let most : Int := (page.height + w.margin + w.margin).count - (w.height - w.bar).count
  .ofDevice (max 0 (min scroll.count most))

/-- The window scrolled so the selection shows, with a little room round
it. -/
def revealing (w : Window) : Window :=
  let page := w.page
  match page.selectedRoom with
  | none => w
  | some (at_, room) =>
    let spare : Offset := w.d.px 8
    let baseline : Offset := (w.margin : Offset) + at_.y
    let shown := revealed w.scroll (w.height - w.bar) (baseline - room.ascent - spare) (baseline + room.descent + spare)
    { w with scroll := within w page shown }

/-- The model a window settles on, and whether the window is to be
scrolled to its selection: a selection resting on a line has the caret
in it; a selection that isn't drawn rests on the nearest thing above it
that is, or else nothing's selected; and the selection is to be shown
where that was asked, or where it had to be moved. -/
def grounding (w : Window) : Model × Bool :=
  let r := w.reading
  let m := Model.caretIn w.m
  match m.selection with
  | some sel =>
    if r.drawn m then (m, m.reveal)
    else
      let rested := Model.restDrawn r m sel.path.dropLast
      (if r.drawn rested then rested else m.selecting none, true)
  | none => (m, false)

/-- A window scrolled as settling asks: to the top, for a document just
opened; to its selection, where that's to be shown; and no further than
its page goes. -/
def scrolledTo (w : Window) (top reveal : Bool) : Window :=
  let w := if top then { w with scroll := 0 } else w
  let w := if reveal then w.revealing else w
  { w with scroll := within w w.page w.scroll }

/-- A window whose model an event or the world outside has edited, or
whose size has changed, with what follows: the selection is somewhere
that's drawn, or nothing's selected (`grounding`, `settled_grounded`); a
document just opened is shown from its top; and where the selection was
asked to be shown, or had to be moved, the window is scrolled to it. -/
def settled (w : Window) : Window :=
  let made := w.grounding
  (w.edited ({ made.1 with reveal := false, toTop := false } : Model).emitted).scrolledTo made.1.toTop made.2

def pointAt (x y : Float) : Point := ⟨.ofDevice x.floor.toInt64.toInt, .ofDevice y.floor.toInt64.toInt⟩

/-- A path's field as a press or the pointer finds it: its carets, and
how far along the whole path a point is. -/
def pathAt (w : Window) (laid : Laid) (typed : Deui.Field) (p : Point) : Option (Array Nat × Nat) :=
  (laid.roomOf (.prompt Prompt.fieldTag)).map fun (at_, room) =>
    pathAlong w.look room.width typed (p.x - at_.x).count.toNat

/-- What an event does while a prompt is asking: the keys and what's typed
are the prompt's, and a press is on one of its buttons, in its path, or
does nothing. -/
def asked (w : Window) (laid : Laid) (p : Prompt) : App.Event → Option Model
  | .text t => some (Model.promptTyped w.m t)
  | .key code true mods => some (Model.promptKey w.m p code mods)
  | .press x y 0 true clicks mods =>
    match laid.targetAt (pointAt x y), p with
    | some (.prompt on), .path _ typed _ =>
      if on == Prompt.fieldTag then
        (pathAt w laid typed (pointAt x y)).map fun (carets, along) =>
          Model.promptFieldPressed w.m carets along clicks mods
      else some (Model.promptPressed w.m p on)
    | some (.prompt on), _ => some (Model.promptPressed w.m p on)
    | _, _ => none
  | .press _ _ 0 false _ _ => if w.m.drag.isSome then some { w.m with drag := none } else none
  | .move x y =>
    match p with
    | .path _ typed _ =>
      (pathAt w laid typed (pointAt x y)).bind fun (carets, along) => Model.promptFieldDragged w.m carets along
    | _ => none
  | _ => none

/-- What an event does with no prompt asking. While a menu is open the keys
and the pointer are its own: a press off it closes it, and does nothing
else. -/
def unasked (w : Window) (laid : Laid) : App.Event → Option Model
  | .text t =>
    match w.m.menu with
    | some (menu, cursor) =>
      -- Space takes the entry, as Return does.
      if t == " " then cursor.map fun entry => Model.menuTaken w.reading w.m menu entry else none
    | none => some { t.foldl (fun m c => Model.placed w.reading m (m.typed c)) w.m with reveal := true }
  | .key code true mods =>
    match Model.menuKey w.reading w.m code with
    | some made => some made
    | none => some { Model.key w.reading w.m code mods with reveal := true }
  | .press x y 0 true clicks mods =>
    match laid.targetAt (pointAt x y) with
    | some (.menu on) => some (Model.menuPressed w.reading w.m on)
    | some (.offer index) => some (if w.m.menu.isSome then Model.menuClosed w.m else Model.clickedOffer w.m index)
    | some (.prompt _) => none
    | none =>
      some (if w.m.menu.isSome then Model.menuClosed w.m
        else pressed w.look w.m laid.page (pointAt x y - laid.origin) clicks mods)
  | .press _ _ 0 false _ _ => if w.m.drag.isSome then some { w.m with drag := none } else none
  | .move x y =>
    -- The pointer held down in the text being typed: what's selected
    -- follows it.
    if w.m.drag.isSome then dragged w.look w.m laid.page (pointAt x y - laid.origin)
    else if w.m.menu.isNone then none
    else
      let on := match laid.targetAt (pointAt x y) with
        | some (.menu on) => some on
        | _ => none
      let moved := Model.menuMoved w.m on
      if moved.menu == w.m.menu then none else some moved
  | _ => none

/-- An event answered: the window with what's its own done, which is its
size and density, settled, since the page is laid out again for them;
where the pointer is; and the wheel, which scrolls the page while no
prompt is asking. And the model the editor's handlers make of the rest,
if they make one, before it's settled. -/
def respond (w : Window) : App.Event → Window × Option Model
  | .resize width height => ((w.sized w.d (.ofDevice width.toNat) (.ofDevice height.toNat)).settled, none)
  | .density d => ((w.sized d w.width w.height).settled, none)
  | .leave => ({ w with pointer := none }, none)
  | .scroll _ _ _ dy =>
    if w.m.prompt.isSome then (w, none)
    else
      let by_ : Offset := .ofDevice (dy * (w.d.px 40).count.toFloat).toInt64.toInt
      ({ w with scroll := within w w.page (w.scroll - by_) }, none)
  | e =>
    let w := match e with
      | .move x y => { w with pointer := some (pointAt x y) }
      | _ => w
    let laid := w.laid
    (w, match w.m.prompt with
      | some p => asked w laid p e
      | none => unasked w laid e)

/-- Whether a window's model has its selection where the window doesn't
draw it, for settling to land. A handler does better to leave it
somewhere itself. -/
def strands (w : Window) : Bool :=
  let m := Model.caretIn w.m
  m.selection.isSome && !w.reading.drawn m

/-- The window after an event: answered, its model edited as the handlers
say, and settled. -/
def step (w : Window) (e : App.Event) : Window :=
  match w.respond e with
  | (w, some m) => (w.edited m.emitted).settled
  | (w, none) => w

/-! ## The selection is somewhere drawn -/

/-- A window whose selection is drawn in its page, or with nothing
selected. -/
def Grounded (w : Window) : Prop := w.m.selection.isSome → w.page.drawn = true

/-- The page a handler reads for a model it has made of the window's is
that model's, laid out from nothing: the edits the model comes to say
all that was done to it, and the kept page moved by them is the page of
the model they make. -/
theorem pageFor_eq (w : Window) (m : Model) (h : m.base = w.m.toRead) :
    w.pageFor m = ⟨Boxed.pieces w.setting m.doc m.seen m.selection⟩ := by
  show (⟨(w.layout.moved w.setting m.emitted).pieces⟩ : Page) = _
  rw [Kept.pieces_eq, Editor.emitted_all w.m m h]
  rfl

/-- The model a window settles on is the window's, changed. -/
theorem grounding_base (w : Window) : w.grounding.1.base = w.m.toRead := by
  have caret : (Model.caretIn w.m).base = w.m.toRead := (Model.caretIn_base w.m).trans w.takenUp
  unfold grounding
  dsimp only
  split
  · split
    · exact caret
    · dsimp only
      split
      · exact (Model.restDrawn_base _ _ _).trans caret
      · exact caret
  · exact caret

/-- And its selection is drawn in the page read for it, or it has none. -/
theorem grounding_drawn (w : Window) : w.grounding.1.selection.isSome → (w.pageFor w.grounding.1).drawn = true := by
  unfold grounding
  dsimp only
  split
  · split
    · rename_i drawn
      exact fun _ => drawn
    · dsimp only
      split
      · rename_i drawn
        exact fun _ => drawn
      · intro some
        cases some
  · rename_i none
    intro some
    rw [none] at some
    cases some

/-- Scrolling to the selection leaves the window's model and its page. -/
theorem revealing_m (w : Window) : w.revealing.m = w.m := by
  unfold revealing
  dsimp only
  split <;> rfl

theorem revealing_page (w : Window) : w.revealing.page = w.page := by
  unfold revealing
  dsimp only
  split <;> rfl

/-- Scrolling a window leaves its model and its page. -/
theorem scrolledTo_m (w : Window) (top reveal : Bool) : (w.scrolledTo top reveal).m = w.m := by
  cases top <;> cases reveal
  · rfl
  · exact revealing_m w
  · rfl
  · exact revealing_m { w with scroll := 0 }

theorem scrolledTo_page (w : Window) (top reveal : Bool) : (w.scrolledTo top reveal).page = w.page := by
  cases top <;> cases reveal
  · rfl
  · exact revealing_page w
  · rfl
  · exact revealing_page { w with scroll := 0 }

/-- **A settled window's selection is somewhere that's drawn**, or
nothing's selected, whatever window is settled: the page it draws is the
page of its model laid out from nothing (`Kept.pieces_eq`), and the
selection is one that page draws. -/
theorem settled_grounded (w : Window) : w.settled.Grounded := by
  let made := w.grounding.1
  let quiet : Model := { made with reveal := false, toTop := false }
  have base : quiet.base = w.m.toRead := grounding_base w
  have page : w.pageFor quiet = w.pageFor made := by
    rw [pageFor_eq w quiet base, pageFor_eq w made (grounding_base w)]
    rfl
  have model : (w.edited quiet.emitted).m = quiet.taken := Editor.emitted_all w.m quiet base
  show ((w.edited quiet.emitted).scrolledTo made.toTop w.grounding.2).m.selection.isSome →
    ((w.edited quiet.emitted).scrolledTo made.toTop w.grounding.2).page.drawn = true
  rw [scrolledTo_m, scrolledTo_page, model]
  show made.selection.isSome → (w.pageFor quiet).drawn = true
  rw [page]
  exact grounding_drawn w

/-- What a window does itself for an event leaves its selection drawn, if
it was: a new size or density is settled, and the rest doesn't touch the
page or the model. -/
theorem respond_grounded (w : Window) (e : App.Event) (g : w.Grounded) : (w.respond e).1.Grounded := by
  cases e
  all_goals first
    | exact g
    | exact settled_grounded _
    | (unfold respond; dsimp only; split <;> exact g)

/-- **After any event the selection is somewhere that's drawn**, if it
was before it. -/
theorem step_grounded (w : Window) (e : App.Event) (g : w.Grounded) : (w.step e).Grounded := by
  have responded := respond_grounded w e g
  unfold step
  split
  · exact settled_grounded _
  · rename_i eq
    rw [eq] at responded
    exact responded

/-- And after any run of events. -/
theorem play_grounded (es : List App.Event) (w : Window) (g : w.Grounded) : (es.foldl step w).Grounded := by
  induction es generalizing w with
  | nil => exact g
  | cons e es ih => exact ih _ (step_grounded w e g)

/-- At launch it is, with nothing selected. -/
theorem start_grounded (w : Window) (none : w.m.selection = none) : w.Grounded := by
  intro some
  rw [none] at some
  cases some

/-! ## What's drawn -/

/-- What's selected, outlined: washed and ringed; or where it's being
typed in, ringed, to show where the text ends. -/
def selectedOutline (typing : Bool) : Outline :=
  { wash := if typing then none else some Editor.wash, ring := some Editor.accent, halves := 5 }

def hoverOutline : Outline := { wash := some Editor.hoverWash, ring := some Editor.hoverRing, halves := 3 }

/-- What the pointer is on, in the document, with where its room is from
the page's top left: nothing while a menu or a prompt is up, or the
pointer is over one of the cards or held down in a text, and nothing on
what's selected already. -/
def hovered (w : Window) (laid : Laid) : Option (Occ × Point × Extent) :=
  if w.m.menu.isSome || w.m.prompt.isSome || w.m.drag.isSome then none
  else
    w.pointer.bind fun p =>
      if (laid.targetAt p).isSome then none
      else
        (under laid.page (p - laid.origin)).bind fun (piece, o, at_, room) =>
          if piece.isSelected o then none else some (o, at_, room)

/-- The window's scene. Of the page, the pieces that show in the window
are drawn and no others, and of each what shows (`Placed.cut`). Under
them: what an evaluation's error is about, washed red; a fainter wash on
the other places the cell that's selected is, and the cell the pointer is
on; what the pointer is on, outlined; the selection's outline; and the
caret. Over them, the menu bar, and what's over the document. -/
def scene (w : Window) : Scene :=
  let l := w.look
  let laid := w.laid
  let hover := hovered w laid
  let chosen := w.m.selectedCell
  -- A little past the window's edges, for an outline of something just out of it.
  let spare : Offset := w.d.px 8
  let top : Offset := 0 - laid.origin.y - spare
  let bottom : Offset := (w.height : Offset) - laid.origin.y + spare
  -- Each piece that shows, where it is, and what of it shows with its marks' rooms.
  let shown : List (Point × Piece × Boxes.Placed Mark × List (Mark × Point × Extent)) :=
    (laid.page.between top bottom).map fun (at_, piece) =>
      let cut := piece.fitted.placed.cut (top - at_.y) (bottom - at_.y)
      (at_, piece, cut, cut.rooms)
  let caret := typing w.m laid.page
  let mistaken := shown.flatMap fun (at_, _, _, rooms) =>
    outlines { wash := some Editor.mistaken } w.d at_ rooms (·.failed)
  let same := shown.flatMap fun (at_, piece, _, rooms) =>
    if chosen.isSome then
      outlines { wash := some Editor.same } w.d at_ rooms fun o => cellOf o == chosen && !piece.isSelected o
    else []
  let alike := match hover with
    | some (h, _, _) =>
      shown.flatMap fun (at_, piece, _, rooms) =>
        outlines { wash := some Editor.hoverSame } w.d at_ rooms fun o =>
          h.cell.isSome && cellOf o == h.cell && h.cell != chosen && o != h && !piece.isSelected o
    | none => []
  let pointed := match hover with
    | some (_, at_, room) => hoverOutline.shapes w.d at_ room
    | none => []
  let selected := shown.flatMap fun (at_, piece, _, rooms) =>
    if piece.drawn then outlines (selectedOutline caret.isSome) w.d at_ rooms piece.isSelected else []
  let carets := match caret with
    | some (f, at_, room) => caretShapes l Editor.picked Editor.accent f at_ room
    | none => []
  let moved (at_ : Point) (s : Scene) : Scene := s.translate at_.x.count.toInt32 at_.y.count.toInt32
  .group 0 0 (
    moved laid.origin
        (.group 0 0 ((mistaken ++ same ++ alike ++ pointed ++ selected ++ carets).map .shape ++
          shown.map fun (at_, _, cut, _) => moved at_ cut.scene)) ::
      laid.overs.map fun o => moved o.at_ o.placed.scene)

end Window

end Progred.Boxed
