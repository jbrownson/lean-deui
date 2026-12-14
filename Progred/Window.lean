import Progred.Moves
import Progred.Cards
import Progred.Laid
import Progred.Shown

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

The screen keeps the page's parts between frames too. A window notes what
the screen is to do for its parts to be the ones it has (`pending`): each
way a window changes (`edited`, `sized`, `scrolled`) adds what the parts'
derivative (`Progred/Shown.lean`) makes of the change. What's drawn below
the parts and above the document is a few shapes and is drawn afresh each
frame. `play_frame` says that what's sent for a frame takes the scene on
the screen to the window's scene, drawn from nothing.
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
  /-- What the screen hasn't been told: the edits that take the parts it
  keeps to this window's. -/
  pending : List SceneEdit := []

namespace Window

def setting (w : Window) : Setting := settingOf w.d w.width

def look (w : Window) : Look := w.setting.look

def margin (w : Window) : Pixels := marginAt w.d

/-- The menu bar's height. -/
def bar (w : Window) : Pixels := w.d.px Model.bar

/-- The window's page. -/
def page (w : Window) : Page := ⟨w.layout.pieces⟩

/-- Where the page's top left is, from the window's. -/
def origin (w : Window) : Point := ⟨w.margin, ((w.bar + w.margin : Pixels) : Offset) - w.scroll⟩

/-- What of the page the window shows: what's in it, and a little past its
edges, for an outline of something just out of it. -/
def view (w : Window) : View :=
  let spare : Offset := w.d.px 8
  ⟨0 - w.origin.y - spare, (w.height : Offset) - w.origin.y + spare⟩

/-- The window's scene but for what's drawn below the parts and above the
document, which are given: the document where it is, and in it the page's
parts that show. -/
def framed (w : Window) (below above : Scene) : Scene :=
  .group ⟨0, 0⟩ [.group w.origin [below, parts.f (w.view, w.page.pieces)], above]

/-- What the screen is to do for the parts of `w` to be those of `next`,
whose pieces are `w`'s edited so: the document moves to where it is now,
and the parts' derivative says the rest. -/
def redraw (w next : Window) (es : Pieces.Edit) : List SceneEdit :=
  (if next.origin = w.origin then [] else [.update 0 (.translate (next.origin - w.origin))]) ++
    (parts.df (w.view, w.page.pieces) (next.view, es)).map fun e => .update 0 (.update 1 e)

/-- `next`, which `w` has become, with what the screen is to do for it
noted after what `w` had noted. -/
def noting (w next : Window) (es : Pieces.Edit) : Window := { next with pending := w.pending ++ redraw w next es }

/-- The window with its model edited: the page is moved by the layout's
derivative, and the parts on the screen by theirs. -/
def edited (w : Window) (es : List Model.Edit) : Window :=
  let made := w.layout.next (settingOf w.d w.width) es
  w.noting { w with m := run Editor.edits es w.m, takenUp := Editor.run_base es w.m w.takenUp, layout := made.1 } made.2

/-- The window at another size or density: the page is laid out for it. -/
def sized (w : Window) (d : Density) (width height : Pixels) : Window :=
  let made := w.layout.next (settingOf d width) []
  w.noting { w with d, width, height, layout := made.1 } made.2

/-- The window scrolled to so far down the page. -/
def scrolled (w : Window) (to : Offset) : Window :=
  if to = w.scroll then w else w.noting { w with scroll := to } []

/-- The window with the pointer somewhere, or nowhere. -/
def pointed (w : Window) (to : Option Point) : Window := { w with pointer := to }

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
  let origin := w.origin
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
    w.scrolled (within w page shown)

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
  let w := if top then w.scrolled 0 else w
  let w := if reveal then w.revealing else w
  w.scrolled (within w w.page w.scroll)

/-- A window whose model an event or the world outside has edited, or
whose size has changed, with what follows: the selection is somewhere
that's drawn, or nothing's selected (`grounding`, `settled_grounded`); a
document just opened is shown from its top; and where the selection was
asked to be shown, or had to be moved, the window is scrolled to it. -/
def settled (w : Window) : Window :=
  let made := w.grounding
  (w.edited ({ made.1 with reveal := false, toTop := false } : Model).emitted).scrolledTo made.1.toTop made.2


/-- A path's field as a press or the pointer finds it: its carets, and
how far along the whole path a point is. -/
def pathAt (w : Window) (laid : Laid) (typed : Deui.Field) (p : Point) : Option (Array Nat × Nat) :=
  (laid.roomOf (.prompt Prompt.fieldTag)).map fun (at_, room) =>
    pathAlong w.look room.width typed (p.x - at_.x).count.toNat

/-- What an event does while a prompt is asking: the keys and what's typed
are the prompt's, and a press is on one of its buttons, in its path, or
does nothing. -/
def asked (w : Window) (laid : Unit → Laid) (p : Prompt) : App.Event → Option Model
  | .text t => some (Model.promptTyped w.m t)
  | .key code true mods => some (Model.promptKey w.m p code mods)
  | .press x y 0 true clicks mods =>
    let laid := laid ()
    match laid.targetAt (App.pointAt x y), p with
    | some (.prompt on), .path _ typed _ =>
      if on == Prompt.fieldTag then
        (pathAt w laid typed (App.pointAt x y)).map fun (carets, along) =>
          Model.promptFieldPressed w.m carets along clicks mods
      else some (Model.promptPressed w.m p on)
    | some (.prompt on), _ => some (Model.promptPressed w.m p on)
    | _, _ => none
  | .press _ _ 0 false _ _ => if w.m.drag.isSome then some { w.m with drag := none } else none
  | .move x y =>
    match p with
    | .path _ typed _ =>
      (pathAt w (laid ()) typed (App.pointAt x y)).bind fun (carets, along) => Model.promptFieldDragged w.m carets along
    | _ => none
  | _ => none

/-- What an event does with no prompt asking. While a menu is open the keys
and the pointer are its own: a press off it closes it, and does nothing
else. -/
def unasked (w : Window) (laid : Unit → Laid) : App.Event → Option Model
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
    let laid := laid ()
    match laid.targetAt (App.pointAt x y) with
    | some (.menu on) => some (Model.menuPressed w.reading w.m on)
    | some (.offer index) => some (if w.m.menu.isSome then Model.menuClosed w.m else Model.clickedOffer w.m index)
    | some (.prompt _) => none
    | none =>
      some (if w.m.menu.isSome then Model.menuClosed w.m
        else pressed w.look w.m laid.page (App.pointAt x y - laid.origin) clicks mods)
  | .press _ _ 0 false _ _ => if w.m.drag.isSome then some { w.m with drag := none } else none
  | .move x y =>
    -- The pointer held down in the text being typed: what's selected
    -- follows it.
    if w.m.drag.isSome then dragged w.look w.m w.page (App.pointAt x y - w.origin)
    else if w.m.menu.isNone then none
    else
      let on := match (laid ()).targetAt (App.pointAt x y) with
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
  | .leave => (w.pointed none, none)
  | .scroll _ _ _ dy =>
    if w.m.prompt.isSome then (w, none)
    else
      let by_ : Offset := .ofDevice (dy * (w.d.px 40).count.toFloat).toInt64.toInt
      (w.scrolled (within w w.page (w.scroll - by_)), none)
  | e =>
    let w := match e with
      | .move x y => w.pointed (some (App.pointAt x y))
      | _ => w
    let laid (_ : Unit) := w.laid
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

/-- Scrolling a window leaves its model and its page. -/
theorem scrolled_m (w : Window) (to : Offset) : (w.scrolled to).m = w.m := by
  unfold scrolled
  split <;> rfl

theorem scrolled_page (w : Window) (to : Offset) : (w.scrolled to).page = w.page := by
  unfold scrolled
  split <;> rfl

/-- Scrolling to the selection leaves the window's model and its page. -/
theorem revealing_m (w : Window) : w.revealing.m = w.m := by
  unfold revealing
  dsimp only
  split
  · rfl
  · exact scrolled_m _ _

theorem revealing_page (w : Window) : w.revealing.page = w.page := by
  unfold revealing
  dsimp only
  split
  · rfl
  · exact scrolled_page _ _

theorem scrolledTo_m (w : Window) (top reveal : Bool) : (w.scrolledTo top reveal).m = w.m := by
  cases top <;> cases reveal <;> simp only [scrolledTo, scrolled_m, revealing_m, Bool.false_eq_true, ↓reduceIte]

theorem scrolledTo_page (w : Window) (top reveal : Bool) : (w.scrolledTo top reveal).page = w.page := by
  cases top <;> cases reveal <;>
    simp only [scrolledTo, scrolled_page, revealing_page, Bool.false_eq_true, ↓reduceIte]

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

theorem scrolled_grounded (w : Window) (to : Offset) (g : w.Grounded) : (w.scrolled to).Grounded := by
  unfold Grounded
  rw [scrolled_m, scrolled_page]
  exact g

/-- What a window does itself for an event leaves its selection drawn, if
it was: a new size or density is settled, and the rest doesn't touch the
page or the model. -/
theorem respond_grounded (w : Window) (e : App.Event) (g : w.Grounded) : (w.respond e).1.Grounded := by
  cases e
  all_goals first
    | exact g
    | exact settled_grounded _
    | (unfold respond; dsimp only; split <;> first | exact g | exact scrolled_grounded _ _ g)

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

/-- What's drawn below the page's parts, from the page's top left: what
an evaluation's error is about, washed red; a fainter wash on the other
places the cell that's selected is, and the cell the pointer is on; what
the pointer is on, outlined; the selection's outline; and the caret. It's
found of the parts that show, and of each of what shows of it. -/
def below (w : Window) (laid : Laid) : Scene :=
  let l := w.look
  let hover := hovered w laid
  let chosen := w.m.selectedCell
  let v := w.view
  -- Each piece that shows, where it is, and its marks' rooms that show.
  let shown : List (Point × Piece × List (Mark × Point × Extent)) :=
    (laid.page.between v.top v.bottom).map fun (at_, piece) =>
      (at_, piece, (piece.fitted.placed.cut (v.top - at_.y) (v.bottom - at_.y)).rooms)
  let caret := typing w.m laid.page
  let mistaken := shown.flatMap fun (at_, _, rooms) =>
    outlines { wash := some Editor.mistaken } w.d at_ rooms (·.failed)
  let same := shown.flatMap fun (at_, piece, rooms) =>
    if chosen.isSome then
      outlines { wash := some Editor.same } w.d at_ rooms fun o => cellOf o == chosen && !piece.isSelected o
    else []
  let alike := match hover with
    | some (h, _, _) =>
      shown.flatMap fun (at_, piece, rooms) =>
        outlines { wash := some Editor.hoverSame } w.d at_ rooms fun o =>
          h.cell.isSome && cellOf o == h.cell && h.cell != chosen && o != h && !piece.isSelected o
    | none => []
  let pointed := match hover with
    | some (_, at_, room) => hoverOutline.shapes w.d at_ room
    | none => []
  let selected := shown.flatMap fun (at_, piece, rooms) =>
    if piece.drawn then outlines (selectedOutline caret.isSome) w.d at_ rooms piece.isSelected else []
  let carets := match caret with
    | some (f, at_, room) => caretShapes l Editor.picked Editor.accent f at_ room
    | none => []
  .group ⟨0, 0⟩ ((mistaken ++ same ++ alike ++ pointed ++ selected ++ carets).map .shape)

/-- What's drawn above the document: the menu bar, and what's over the
document, the topmost last. -/
def above (laid : Laid) : Scene := .group ⟨0, 0⟩ (laid.overs.map fun o => o.placed.scene.translate o.at_)

/-- The window's scene, from nothing. The document, where the window is
scrolled to: the parts of the page that show and no others, and of each
what shows (`Progred/Shown.lean`), over what's drawn below them. And
above it the menu bar and the cards. -/
def scene (w : Window) : Scene :=
  let laid := w.laid
  w.framed (w.below laid) (above laid)

/-! ## The screen keeps the parts -/

/-- **What the screen is sent for a frame**: what the window has noted
for its parts, then what's below them and what's above the document,
afresh. -/
def frame (w : Window) : List SceneEdit :=
  let laid := w.laid
  w.pending ++ [.update 0 (.delete 0), .update 0 (.insert 0 (w.below laid)), .delete 1, .insert 1 (above laid)]

/-- The window once its frame is sent: nothing's pending. -/
def sent (w : Window) : Window := { w with pending := [] }

/-- A window whose frame is sent has the scene it had. -/
theorem sent_scene (w : Window) : w.sent.scene = w.scene := rfl

/-- `b` is `a` further on, as the screen is told it: what `b` has noted
since `a` takes the parts of `a` on the screen to the parts of `b`,
whatever is drawn below them and above the document. -/
def Follows (a b : Window) : Prop :=
  ∃ es, b.pending = a.pending ++ es ∧
    ∀ below above, run sceneEdits es (a.framed below above) = b.framed below above

theorem Follows.refl (w : Window) : w.Follows w := ⟨[], (List.append_nil _).symm, fun _ _ => rfl⟩

theorem Follows.trans {a b c : Window} (ab : a.Follows b) (bc : b.Follows c) : a.Follows c := by
  obtain ⟨es, noted, law⟩ := ab
  obtain ⟨fs, noted', law'⟩ := bc
  refine ⟨es ++ fs, by rw [noted', noted, List.append_assoc], fun below above => ?_⟩
  rw [Deui.run_append, law, law']

theorem updates_run (es : List SceneEdit) (a o : Point) (below parts above : Scene) :
    run sceneEdits (es.map fun e => .update 0 (.update 1 e)) (.group a [.group o [below, parts], above]) =
      .group a [.group o [below, run sceneEdits es parts], above] := by
  induction es generalizing parts with
  | nil => rfl
  | cons e es ih => exact ih _

/-- What's noted takes the parts on the screen to the next window's, if
its pieces are the window's edited as said. -/
theorem redraw_ok (w next : Window) (es : Pieces.Edit) (h : next.page.pieces = Pieces.apply es w.page.pieces)
    (below above : Scene) : run sceneEdits (redraw w next es) (w.framed below above) = next.framed below above := by
  have moved : ∀ a b : Point, a + (b - a) = b := by
    rintro ⟨ax, ay⟩ ⟨bx, by_⟩
    show Point.mk (ax + (bx - ax)) (ay + (by_ - ay)) = _
    congr 1 <;> (apply Offset.ext; simp <;> omega)
  have law := parts_ok (w.view, w.page.pieces) (next.view, es)
  have there : run sceneEdits (parts.df (w.view, w.page.pieces) (next.view, es)) (parts.f (w.view, w.page.pieces)) =
      parts.f (next.view, next.page.pieces) := by
    rw [h]
    exact law
  simp only [redraw, framed]
  rw [Deui.run_append]
  split
  · rename_i same
    show run sceneEdits _ (.group _ [.group w.origin [below, _], above]) = _
    rw [updates_run, there, same]
  · show run sceneEdits _ (.group _ [.group (w.origin + (next.origin - w.origin)) [below, _], above]) = _
    rw [updates_run, there, moved]

theorem noting_follows (w next : Window) (es : Pieces.Edit)
    (h : next.page.pieces = Pieces.apply es w.page.pieces) : w.Follows (w.noting next es) :=
  ⟨redraw w next es, rfl, fun below above => redraw_ok w next es h below above⟩

/-- Each way a window changes is followed on the screen. -/
theorem edited_follows (w : Window) (es : List Model.Edit) : w.Follows (w.edited es) :=
  noting_follows w _ _ (Kept.next_pieces w.layout _ es)

theorem sized_follows (w : Window) (d : Density) (width height : Pixels) : w.Follows (w.sized d width height) :=
  noting_follows w _ _ (Kept.next_pieces w.layout _ [])

theorem scrolled_follows (w : Window) (to : Offset) : w.Follows (w.scrolled to) := by
  unfold scrolled
  split
  · exact Follows.refl w
  · exact noting_follows w _ _ rfl

theorem pointed_follows (w : Window) (to : Option Point) : w.Follows (w.pointed to) :=
  ⟨[], (List.append_nil _).symm, fun _ _ => rfl⟩

theorem revealing_follows (w : Window) : w.Follows w.revealing := by
  unfold revealing
  dsimp only
  split
  · exact Follows.refl w
  · exact scrolled_follows _ _

theorem scrolledTo_follows (w : Window) (top reveal : Bool) : w.Follows (w.scrolledTo top reveal) := by
  cases top <;> cases reveal <;> simp only [scrolledTo, Bool.false_eq_true, ↓reduceIte]
  · exact scrolled_follows _ _
  · exact (revealing_follows w).trans (scrolled_follows _ _)
  · exact (scrolled_follows w 0).trans (scrolled_follows _ _)
  · exact ((scrolled_follows w 0).trans (revealing_follows _)).trans (scrolled_follows _ _)

theorem settled_follows (w : Window) : w.Follows w.settled :=
  (edited_follows w _).trans (scrolledTo_follows _ _ _)

theorem respond_follows (w : Window) (e : App.Event) : w.Follows (w.respond e).1 := by
  cases e
  all_goals first
    | exact Follows.refl w
    | exact pointed_follows w _
    | exact (sized_follows w _ _ _).trans (settled_follows _)
    | (unfold respond; dsimp only; split <;> first | exact Follows.refl w | exact scrolled_follows _ _)

/-- **An event is followed on the screen**: what the window notes for it
takes the parts on the screen to the parts of the window after it. -/
theorem step_follows (w : Window) (e : App.Event) : w.Follows (w.step e) := by
  have responded := respond_follows w e
  unfold step
  split
  · rename_i eq
    rw [eq] at responded
    exact responded.trans ((edited_follows _ _).trans (settled_follows _))
  · rename_i eq
    rw [eq] at responded
    exact responded

/-- And any run of events. -/
theorem play_follows (es : List App.Event) (w : Window) : w.Follows (es.foldl step w) := by
  induction es generalizing w with
  | nil => exact Follows.refl w
  | cons e es ih => exact (step_follows w e).trans (ih _)

/-- A window's frame takes the scene of a window it follows, with nothing
pending, to its own. -/
theorem frame_ok (a b : Window) (follows : a.Follows b) (clean : a.pending = []) :
    run sceneEdits b.frame a.scene = b.scene := by
  obtain ⟨es, noted, law⟩ := follows
  rw [clean, List.nil_append] at noted
  simp only [frame, scene, noted]
  rw [Deui.run_append, law]
  rfl

/-- **The scene on the screen is the window's.** After any events, what's
sent for the frame takes the scene that was on the screen, the window's
before them, to the scene of the window after them, drawn from
nothing. -/
theorem play_frame (es : List App.Event) (w : Window) (clean : w.pending = []) :
    run sceneEdits (es.foldl step w).frame w.scene = (es.foldl step w).scene :=
  frame_ok w _ (play_follows es w) clean

end Window

end Progred.Boxed
