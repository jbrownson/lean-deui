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

/-- The vertical clearance of the document from the window chrome. -/
def marginAt (d : Density) : Pixels := d.px 20

/-- A restrained reading gutter grows with its own pane, not the whole
window. Keep a short or split pane useful rather than enforcing desktop
margins on it. -/
def sideMarginAt (d : Density) (width : Pixels) : Pixels :=
  if width < d.px 640 then d.px 20
  else min (d.px 56) (width.part 5 100)

/-- What the page is laid out for in a window: its density, the room
between its margins, and the ribbon. -/
def settingOf (d : Density) (width : Pixels) : Setting :=
  let gutter := sideMarginAt d width
  ⟨d, width - gutter - gutter, d.px 720⟩

/-- The width of one pane: the whole window when unsplit, or half when split. -/
def paneWidth (width : Pixels) (split : Bool) : Pixels :=
  if split then width.half else width

/-- What a pane is laid out for in a window. -/
def paneSetting (d : Density) (width : Pixels) (split : Bool) : Setting :=
  settingOf d (paneWidth width split)

/-- The window: the editor's state, and what of the window isn't the
editor's, in pixels of the screen's; and the page, laid out, which by
its type is this model's for this window. When split side by side, `other`
holds the inactive pane's page for the same document under the other preset.
The model is one taken up, with nothing noted (`takenUp`), so the edits a
handler's model comes to say all the handler did to it (`Editor.emitted_all`). -/
structure Window where
  m : Model
  takenUp : m.base = m.toRead := by rfl
  d : Density
  width : Pixels
  height : Pixels
  /-- How far down the page, with its margins, the top of the room under
  the menu bar is. -/
  scroll : Offset := 0
  /-- Horizontal pan of the active page. -/
  across : Offset := 0
  /-- Scroll offset of the inactive pane when split. -/
  otherScroll : Offset := 0
  otherAcross : Offset := 0
  pointer : Option Point := none
  commandHeld : Bool := false
  /-- A manual scroll in the completion card. Keyboard navigation resumes
  following the selected offer. -/
  offerStart : Option Nat := none
  /-- A transient input-method preview, outside the document and history. -/
  composition : Option Deui.Field := none
  layout : Kept (paneSetting d width m.split.isSome) m := Kept.of _ _
  other : Option (Kept (paneSetting d width true) (Editor.otherModel m)) := none
  /-- What the screen hasn't been told: the edits that take the parts it
  keeps to this window's. -/
  pending : List SceneEdit := []

namespace Window

def setting (w : Window) : Setting := paneSetting w.d w.width w.m.split.isSome

def look (w : Window) : Look := w.setting.look

def margin (w : Window) : Pixels := marginAt w.d
def sideMargin (w : Window) : Pixels := sideMarginAt w.d (paneWidth w.width w.m.split.isSome)

/-- The menu bar's height. -/
def barUnits (w : Window) : Nat := if w.height < w.d.px 260 then 26 else Model.bar

def bar (w : Window) : Pixels := w.d.px w.barUnits

/-- The window's active page. -/
def page (w : Window) : Page := ⟨w.layout.pieces⟩

/-- The left x-coordinate of the active pane. -/
def activeX (w : Window) : Pixels :=
  match w.m.split with
  | some (_, true) => w.width.half
  | _ => 0

/-- The left x-coordinate of the inactive pane when split. -/
def otherX (w : Window) : Pixels :=
  match w.m.split with
  | some (_, true) => 0
  | _ => w.width.half

/-- Whether a window point falls in the inactive split pane. -/
def inOtherPane (w : Window) (p : Point) : Bool :=
  match w.m.split with
  | some (_, rightActive) =>
    let half : Offset := w.width.half
    if rightActive then p.x.count < half.count else half.count ≤ p.x.count
  | none => false

/-- Where the active page's top left is, from the window's. -/
def origin (w : Window) : Point :=
  ⟨((w.activeX + w.sideMargin : Pixels) : Offset) - w.across, ((w.bar + w.margin : Pixels) : Offset) - w.scroll⟩

/-- Where the inactive page's top left is, from the window's. -/
def otherOrigin (w : Window) : Point :=
  ⟨((w.otherX + w.sideMargin : Pixels) : Offset) - w.otherAcross, ((w.bar + w.margin : Pixels) : Offset) - w.otherScroll⟩

/-- What of a page at `orig` the window shows: what's in it, and a little past
its edges, for an outline of something just out of it. -/
def viewAt (w : Window) (orig : Point) : View :=
  let spare : Offset := w.d.px 8
  ⟨0 - orig.y - spare, (w.height : Offset) - orig.y + spare,
    ((w.bar + w.margin : Pixels) : Offset) - orig.y, w.height - w.bar - w.margin⟩

/-- What of the active page the window shows. -/
def view (w : Window) : View := w.viewAt w.origin

/-- The page with its pane contents where they are on screen. -/
def presented (w : Window) : Page := w.page.presented w.view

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

/-- What the screen is to do when the active pane's parts are swapped whole
(such as switching split panes). -/
def redrawReset (w next : Window) : List SceneEdit :=
  (if next.origin = w.origin then [] else [.update 0 (.translate (next.origin - w.origin))]) ++
    [.update 0 (.delete 1), .update 0 (.insert 1 (parts.f (next.view, next.page.pieces)))]

/-- `next`, which `w` has become, with what the screen is to do for it
noted after what `w` had noted. -/
def noting (w next : Window) (es : Pieces.Edit) : Window := { next with pending := w.pending ++ redraw w next es }

/-- `next`, with its active parts replaced on the screen. -/
def notingReset (w next : Window) : Window := { next with pending := w.pending ++ redrawReset w next }

private def castKept {s1 s2 : Setting} {m1 m2 : Model} (hs : s1 = s2) (hm : m1 = m2) (k : Kept s1 m1) : Kept s2 m2 :=
  hs ▸ hm ▸ k

/-- The window with its model edited: the active page (and inactive split pane,
if open) are moved by the layout's derivative, and the parts on the screen by
theirs. Switching panes swaps the two kept layouts without re-laying them out. -/
def edited (w : Window) (es : List Model.Edit) : Window :=
  let m' := run Editor.edits es w.m
  let offerStart := if m'.reveal || es.any (fun
    | .change (.select (some { editing := some (.query _ (some _)), .. })) => false
    | .change (.select _) | .change (.document ..) | .change (.libraryView ..) => true
    | _ => false) then none else w.offerStart
  let sSplit := paneSetting w.d w.width true
  let s' := paneSetting w.d w.width m'.split.isSome
  let switched : Bool :=
    match w.m.split, m'.split with
    | some (_, r), some (_, r') => r != r'
    | _, _ => false
  if hsw : switched = true ∧ !es.isEmpty = true then
    match hw : w.other with
    | some k =>
      have hne : es ≠ [] := by
        intro h; rw [h] at hsw; exact absurd hsw.2 (by decide)
      have hsplit : m'.split.isSome = true := by
        unfold switched at hsw
        cases h1 : w.m.split <;> cases h2 : m'.split <;> simp [h1, h2] at hsw
        rfl
      have hEq1 : run Editor.edits (Editor.retargetEdits es (Editor.otherModel w.m) m') (Editor.otherModel w.m) = m' :=
        Editor.retargetEdits_run es w.m (Editor.otherModel w.m) m'
          (by unfold Editor.otherModel; cases w.m.split <;> rfl)
          rfl
          (Editor.run_taken_of_ne_nil es w.m hne)
      have hEq2 : run Editor.edits (Editor.retargetEdits es w.m (Editor.otherModel m')) w.m = Editor.otherModel m' :=
        Editor.retargetEdits_run es w.m w.m (Editor.otherModel m')
          rfl
          (by unfold Editor.otherModel; cases m'.split <;> rfl)
          (Editor.otherModel_taken m')
      let layout' : Kept s' m' :=
        castKept (by simp [sSplit, s', hsplit]) hEq1
          (k.moved sSplit (Editor.retargetEdits es (Editor.otherModel w.m) m'))
      let other' : Kept sSplit (Editor.otherModel m') :=
        castKept rfl hEq2
          (w.layout.moved sSplit (Editor.retargetEdits es w.m (Editor.otherModel m')))
      w.notingReset { w with
        m := m', offerStart, takenUp := Editor.run_base es w.m w.takenUp,
        scroll := w.otherScroll, otherScroll := w.scroll, across := w.otherAcross, otherAcross := w.across,
        layout := layout', other := some other' }
    | none =>
      let made := w.layout.next s' es
      let other' := if m'.split.isSome then some (Kept.of sSplit (Editor.otherModel m')) else none
      w.noting { w with m := m', offerStart, takenUp := Editor.run_base es w.m w.takenUp, layout := made.1, other := other' } made.2
  else
    let made := w.layout.next s' es
    let other' : Option (Kept sSplit (Editor.otherModel m')) :=
      if m'.split.isSome then
        match w.other with
        | some k =>
          have hEq : run Editor.edits (Editor.retargetEdits es (Editor.otherModel w.m) (Editor.otherModel m'))
              (Editor.otherModel w.m) = Editor.otherModel m' :=
            Editor.retargetEdits_run es w.m (Editor.otherModel w.m) (Editor.otherModel m')
              (by unfold Editor.otherModel; cases w.m.split <;> rfl)
              (by unfold Editor.otherModel; cases m'.split <;> rfl)
              (Editor.otherModel_taken m')
          some (castKept rfl hEq
            (k.moved sSplit (Editor.retargetEdits es (Editor.otherModel w.m) (Editor.otherModel m'))))
        | none => some (Kept.of sSplit (Editor.otherModel m'))
      else none
    let refocused := decide (m'.otherFocus ≠ w.m.otherFocus)
    let otherScroll' := if refocused then 0 else
      if w.m.split.isNone && m'.split.isSome then w.scroll else w.otherScroll
    w.noting { w with
      m := m', offerStart, takenUp := Editor.run_base es w.m w.takenUp,
      otherScroll := otherScroll', otherAcross := if refocused then 0 else w.otherAcross,
      layout := made.1, other := other' } made.2

/-- The window at another size or density: the page is laid out for it. -/
private def fittedSize (w : Window) (d : Density) (width height : Pixels) : Window :=
  let made := w.layout.next (paneSetting d width w.m.split.isSome) []
  let other' := w.other.map fun k => k.moved (paneSetting d width true) []
  w.noting { w with d, width, height, offerStart := none, layout := made.1, other := other' } made.2

/-- Clamp the pan to the part of this page wider than its pane. -/
def withinWidth (w : Window) (x : Offset) (page : Page := w.page) : Offset :=
  if x.count ≤ 0 then 0
  else .ofDevice (min x.count (page.width - w.setting.room).count)

/-- The window scrolled to a point on the active page. -/
def scrolled (w : Window) (to : Offset) (across : Offset := w.across) : Window :=
  if to = w.scroll ∧ across = w.across then w else w.noting { w with scroll := to, across } []

/-- The inactive pane gets its own view of the shared document. -/
def scrolledOther (w : Window) (to across : Offset) : Window :=
  { w with otherScroll := to, otherAcross := across }

/-- The window with the pointer somewhere, or nowhere. -/
def pointed (w : Window) (to : Option Point) : Window := { w with pointer := to }

/-- The page of a model an event is passing through: the edits the model
has come to since the window's are run through the layout's derivative,
and only what they touch is laid out. -/
def pageFor (w : Window) (m : Model) : Page := ⟨(w.layout.moved w.setting m.emitted).pieces⟩

/-- What the editor's handlers read of what's drawn, in this window. -/
def reading (w : Window) : Model.Reading := Boxed.reading w.pageFor w.look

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

/-- A card anchored at `left`, brought inside both window edges. -/
def kept (w : Window) (left : Offset) (box : Box Target) : Offset :=
  .ofDevice (max 0 (min left.count (w.width - box.natural.width).count))

/-- An anchor outside either side of the viewport cannot pull a menu,
completion or input-method card past the edge if the card fits. -/
theorem kept_visible (w : Window) (left : Offset) (card : Box Target) (fits : card.natural.width ≤ w.width) :
    0 ≤ (kept w left card).count ∧ (kept w left card + card.natural.width).count ≤ w.width.count := by
  simp only [Pixels.le_def] at fits
  simp only [kept, Offset.count_add, Offset.count_ofDevice, Pixels.count_sub]
  omega

/-- Give a prompt its preferred clearance below the bar if there is room. -/
def promptTop (bar height clearance card : Pixels) : Pixels :=
  bar + min clearance (height - bar - card)

/-- Prompt buttons stay above the window bottom when the prompt fits
in the document area, including when only the clearance needs to shrink. -/
theorem prompt_visible (bar height clearance card : Pixels) (fits : bar + card ≤ height) :
    bar ≤ promptTop bar height clearance card ∧ promptTop bar height clearance card + card ≤ height := by
  simp only [Pixels.le_def, Pixels.count_add] at fits
  simp only [promptTop, Pixels.le_def, Pixels.count_add, Pixels.count_min, Pixels.count_sub]
  omega

/-- Prefer a completion list below the query. If it would run off the
bottom, put it above. Keep a short window's list within the document area. -/
def offerTop (bar height : Pixels) (above below : Offset) (card : Pixels) : Offset :=
  let last := (height : Offset) - card
  let top := if below.count ≤ last.count then below else above - card
  .ofDevice (max (bar.count : Int) (min top.count last.count))

private def fieldVisible (w : Window) (baseline : Offset) (room : Extent) : Bool :=
  (baseline + room.descent).count > w.bar.count && (baseline - room.ascent).count < w.height.count

/-- Fit whole offers on the roomier side, keeping the chosen offer in
the list. A query scrolled out of the window takes its card with it. -/
def completion (w : Window) (page : Page) : Option Over := do
  guard (w.m.selection.bind (·.editing) |>.any (!·.inLine))
  let (f, at_, room) ← typing w.m page
  let baseline := w.origin.y + at_.y
  guard (w.fieldVisible baseline room)
  let above := baseline - room.ascent - w.d.px 4
  let below := baseline + room.descent + w.d.px 4
  let space := max (above - w.bar).count ((w.height : Offset) - below).count
  let row := max (w.d.px Model.lineHeight) (Font.sans.ascent w.look.size + Font.sans.descent w.look.size)
  guard (space.toNat ≥ row.count + 2 * (w.d.px 1).count)
  let card ← offersCard w.look w.width w.m ((space.toNat - 2 * (w.d.px 1).count) / row.count) w.offerStart
  let left := w.origin.x + at_.x + caretAlong w.look f.text f.caret
  return over (kept w left card) (offerTop w.bar w.height above below card.natural.height) card

/-- The action chip is confined to the existing left gutter of the
active pane, not the selected text or another pane. Hide rather than
cover panned content or float a chip for an off-screen occurrence. -/
def contextOver (w : Window) (page : Page) : Option Over := do
  guard (w.m.prompt.isNone && w.across == 0 &&
    w.m.menu.all (fun menu => menu.1 == Menu.contextIndex))
  let (at_, room) ← page.selectedRoom
  guard w.m.contextAvailable
  let d := w.d
  let width := min (d.px 30) (w.sideMargin - d.px 4)
  guard (width ≥ d.px 16 && w.sideMargin ≤ paneWidth w.width w.m.split.isSome)
  let card := contextButton w.look width (w.m.menu.isSome)
  let top := w.origin.y + at_.y - room.ascent
  guard (w.bar.count ≤ top.count && (top + card.natural.height).count ≤ w.height.count)
  let left := (w.activeX : Offset) + (w.sideMargin - width).half
  return over left top card

def laid (w : Window) : Laid :=
  let l := w.look
  let page := w.presented
  let origin := w.origin
  let bar := over 0 0 (menuBar l w.width w.m w.barUnits)
  let context := (w.contextOver page).toList
  let offers := if w.m.menu.isSome || w.m.prompt.isSome then [] else (w.completion page).toList
  -- The open menu, under its heading.
  let menu : List Over :=
    match w.m.menu with
    | some (i, cursor) =>
      if i == Menu.contextIndex then
        match w.m.menuAt? i with
        | some menu =>
          let width := paneWidth w.width w.m.split.isSome
          let card := menuCard l width (w.height - w.bar) w.m menu cursor (Model.menuEnabled w.m i)
          let left := (w.activeX : Offset) + min w.sideMargin (width - card.natural.width)
          let bounds := context.head?.bind fun anchor =>
            (anchor.placed.rooms.find? fun (mark, _, _) => mark == .menu Menu.contextIndex).map
              fun (_, p, room) => (anchor.at_.y + p.y - room.ascent - w.d.px 2,
                anchor.at_.y + p.y + room.descent + w.d.px 2)
          let top := match bounds with
            | some (above, below) => offerTop w.bar w.height above below card.natural.height
            | none => (w.bar : Offset)
          [over left top card]
        | none => []
      else match w.m.menuAt? i, bar.placed.rooms.find? fun (mark, _, _) => mark == .menu i with
      | some menu, some (_, at_, _) =>
        let card := menuCard l w.width (w.height - w.bar) w.m menu cursor (Model.menuEnabled w.m i)
        [over (kept w (bar.at_.x + at_.x) card) w.bar card]
      | _, _ => []
    | none => []
  -- A prompt, under the bar and across the window's middle.
  let prompt : List Over :=
    match w.m.prompt.bind (promptCard l w.width (w.height - w.bar) w.m) with
    | some card =>
      let offset := match w.m.prompt with
        | some (.browse _) => w.d.px 8
        | _ => w.d.px 48
      [over ((w.width - card.natural.width).half) (promptTop w.bar w.height offset card.natural.height) card]
    | none => []
  ⟨page, origin, bar :: context ++ offers ++ menu ++ prompt⟩

/-- What of what's over the document a point is on: the topmost's,
innermost. -/
def Laid.targetAt (laid : Laid) (p : Point) : Option Target :=
  laid.overs.reverse.findSome? fun o => (o.placed.marksAt (p - o.at_)).head?

/-- Where a target is: the left end of its baseline from the window's top
left, and its room. -/
def Laid.roomOf (laid : Laid) (t : Target) : Option (Point × Extent) :=
  laid.overs.findSome? fun o =>
    (o.placed.rooms.find? fun (mark, _, _) => mark == t).map fun (_, at_, room) => (o.at_ + at_, room)

/-- A scroll kept within a page of total height `h`. -/
def withinHeight (w : Window) (h : Pixels) (scroll : Offset) : Offset :=
  let most : Int := (h + w.margin + w.margin).count - (w.height - w.bar).count
  .ofDevice (max 0 (min scroll.count most))

/-- A scroll kept within the page. -/
def within (w : Window) (page : Page) (scroll : Offset) : Offset :=
  w.withinHeight page.height scroll

theorem withinHeight_layout (w : Window) (scroll : Offset) :
    w.withinHeight w.layout.height scroll = w.within w.page scroll := by
  simp only [within, Kept.height_eq_page, page]

/-- Show the selected room across the page, favoring its start if it
cannot fit. For a text line wider than the page, follow its caret. -/
def revealAcross (w : Window) (at_ : Point) (room : Extent) : Offset :=
  let width := w.setting.room
  let (left, right) :=
    if width < room.width then
      match typing w.m w.page with
      | some (field, origin, _) =>
        let (row, col) := lineColOf field.text field.caret
        let line := (splitLines field.text).getD row ""
        let x := origin.x + (caretAlong w.look line col : Offset)
        (x - w.d.px 8, x + w.d.px 8)
      | none => (at_.x, at_.x + width)
    else (at_.x, at_.x + room.width)
  w.withinWidth (revealed w.across width left right)

/-- Reveal the whole selection when it fits. For taller text, follow
the row of the caret. An oversized value without a caret is shown
from its start, without alternating between opposite ends. -/
def revealDown (w : Window) (at_ : Point) (room : Extent) : Offset :=
  let view := w.height - w.bar
  let spare : Offset := w.d.px 8
  let baseline := (w.margin : Offset) + at_.y
  let top := baseline - room.ascent - spare
  let bottom := baseline + room.descent + spare
  if bottom.count - top.count ≤ view.count then
    revealed w.scroll view top bottom
  else
    match typing w.m w.page with
    | some (field, origin, _) =>
      let rows := textRows w.look origin
      let y := (w.margin : Offset) + rows.topAt (lineColOf field.text field.caret).1
      let pad := min (w.d.px 8) (view - rows.height).half
      if rows.height ≤ view then revealed w.scroll view (y - pad) (y + rows.height + pad) else y
    | none => top

/-- A pinned selection already fully visible at the current scroll.
Only consult the moved boxes when a vertical scroll is possible. -/
def pinnedVisible (w : Window) (at_ : Point) : Bool :=
  w.withinHeight w.layout.height w.scroll == w.scroll &&
  w.presented.selectedRoom.any fun (here, room) =>
    let y := (w.margin : Offset) + here.y
    at_.y != here.y && w.scroll.count ≤ (y - room.ascent).count &&
      (y + room.descent).count ≤ w.scroll.count + (w.height - w.bar).count

def revealTarget (w : Window) (at_ : Point) (room : Extent) : Offset :=
  let down := w.revealDown at_ room
  if down != w.scroll && w.pinnedVisible at_ then w.scroll else down

/-- Reveal in document coordinates unless a pane has already brought
the selection into view. Horizontal panning is independent. -/
def revealing (w : Window) : Window :=
  let page := w.page
  match page.selectedRoom with
  | none => w
  | some (at_, room) =>
    w.scrolled (w.withinHeight w.layout.height (w.revealTarget at_ room)) (w.revealAcross at_ room)

/-- A reading anchor is local to one resize, not document or selection
    state. A piece ordinal only bounds the search; the exact original
    mark must survive uniquely in that piece. -/
private structure ReadingAnchor where
  piece : Nat
  mark : Mark
  relativeY : Offset
  distance : Nat

private def readingMark (mark : Mark) : Bool :=
  match mark with
  | .textLink link => link.address.anchor.isSome
  | .occ o true => o.kind == .value && !o.path.isEmpty
  | .text path => !path.isEmpty
  | _ => false

/-- Find exactly one matching owned mark in the hinted piece. A huge or
    pinned piece, absent mark, or ambiguous repeated projection is not
    an excuse to guess another occurrence. -/
private def readingY? (w : Window) (index : Nat) (key : Mark) : Option Offset := do
  let p ← w.page.pieces[index]?
  guard (p.marks ≤ 8192 && !(Tree.top p.fitted.chose).note.panes)
  let [(_,at_,_)] := p.fitted.placed.rooms.filter (fun (m,_,_) => m == key) | none
  let top := (w.page.pieces.take index).foldl (fun (y : Offset) q => y + (q.height : Offset)) 0
  return w.origin.y + top + p.fitted.extent.ascent + at_.y - w.bar

/-- Choose an actual, fully visible owned baseline close to the reading
    line. Scan the viewport only, with the renderer's own clipped room
    coordinates; never use a label or the current selection as identity. -/
private def readingAnchor? (w : Window) : Option ReadingAnchor := Id.run do
  let line := w.bar + min (w.d.px 60) (w.height - w.bar).half
  let mut best : Option ReadingAnchor := none
  let mut top : Offset := 0
  let mut index := 0
  for p in w.page.pieces do
    let screenTop := w.origin.y + top
    if screenTop.count ≥ w.height.count then break
    if (screenTop + p.height).count > w.bar.count &&
        p.marks ≤ 8192 && !(Tree.top p.fitted.chose).note.panes then
      let base := screenTop + p.fitted.extent.ascent
      let cut := p.fitted.placed.cut ((w.bar : Offset)-base) ((w.height : Offset)-base)
      for (mark,at_,room) in cut.rooms do
        let y := base + at_.y
        let x := w.origin.x + at_.x
        if readingMark mark && room.height ≤ w.d.px 80 &&
            (y-room.ascent).count ≥ w.bar.count &&
            (y+room.descent).count ≤ w.height.count &&
            x.count ≥ w.activeX.count &&
            (x+room.width).count ≤ (w.activeX+paneWidth w.width w.m.split.isSome).count then
          let distance := (y.count-line.count).natAbs
          if best.isNone || best.any (fun a => distance < a.distance) then
            best := some ⟨index,mark,y-w.bar,distance⟩
    top := top + p.height
    index := index+1
  return best.filter fun a => readingY? w a.piece a.mark == some a.relativeY

private def scrollAtReadingAnchor (next : Window) (anchor : Option ReadingAnchor) : Offset :=
  match anchor with
  | none => next.scroll
  | some a =>
    match readingY? next a.piece a.mark with
    | none => next.scroll
    | some y => next.withinHeight next.layout.height (next.scroll + y - a.relativeY)

/-- An unchanged, absent or ambiguous anchor does not invent a scroll. -/
private theorem scrollAtReadingAnchor_none (next : Window) :
    scrollAtReadingAnchor next none = next.scroll := rfl

private theorem scrollAtReadingAnchor_missing (next : Window) (a : ReadingAnchor)
    (h : readingY? next a.piece a.mark = none) :
    scrollAtReadingAnchor next (some a) = next.scroll := by
  simp [scrollAtReadingAnchor,h]

/-- A same-density width change can reflow the reader's page. Preserve an
    actual surviving owned occurrence, only if a reading scroll already
    exists. No effect on direct wheel input, explicit reveal, or a split
    pane's independent position. -/
private def readingScroll (w next : Window) : Offset :=
  if w.scroll.count ≤ 0 || w.d != next.d || w.setting.room == next.setting.room ||
      w.m.split.isSome || w.m.menu.isSome || w.m.prompt.isSome || w.m.reveal || w.m.toTop ||
      w.m.drag.isSome || w.m.scrub.isSome || w.m.viewDrag.isSome || w.composition.isSome then
    next.scroll
  else scrollAtReadingAnchor next (readingAnchor? w)

/-- Keep a visible text field or query in view through resize and
density changes. A field the user scrolled past stays out of the way;
otherwise width reflow may retain a visible reading occurrence. -/
def sized (w : Window) (d : Density) (width height : Pixels) : Window :=
  let next := w.fittedSize d width height
  if (typing w.m w.presented).any fun (_, at_, room) => w.fieldVisible (w.origin.y + at_.y) room
  then next.revealing else next.scrolled (readingScroll w next)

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

/-- A replacement, edit or resize can shrink the other page as well. -/
def fitOther (w : Window) (top : Bool) : Window :=
  let otherScroll := if top then 0 else
    (w.other.map fun k => w.withinHeight k.height w.otherScroll).getD 0
  let otherAcross := if top then 0 else
    (w.other.map fun k => w.withinWidth w.otherAcross ⟨k.pieces⟩).getD 0
  w.scrolledOther otherScroll otherAcross

/-- A window scrolled as settling asks: to the top, for a document just
opened; to its selection, where that's to be shown; and no further than
its page goes. -/
def scrolledTo (w : Window) (top reveal : Bool) : Window :=
  let w := if top then w.scrolled 0 0 else w
  let w := if reveal then w.revealing else w
  let active := w.scrolled (w.withinHeight w.layout.height w.scroll) (w.withinWidth w.across)
  active.fitOther top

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
    pathAlong w.look room.width typed (p.x - at_.x).count.toNat ((w.m.prompt.map promptFieldFont).getD .sans)

def _root_.Progred.Prompt.field? : Prompt → Option Deui.Field
  | .path _ field _ => some field
  | .browse b => some b.query
  | .appendNat draft => some draft.field
  | _ => none

/-- The visible caret used for both composition and the platform's
candidate window, after scrolling, clipping and pane positioning. -/
def inputAt (w : Window) : Option Point := do
  guard w.m.menu.isNone
  if let some prompt := w.m.prompt then
    let f ← prompt.field?
    let (at_, room) ← w.laid.roomOf (.prompt Prompt.fieldTag)
    let (carets, start) := pathStretch w.look room.width f (promptFieldFont prompt)
    let x := carets.getD f.caret 0 - carets.getD start 0
    return ⟨at_.x + w.d.px fieldPad + x, at_.y⟩
  let (f, at_, _) ← typing w.m w.presented
  let (row, col) := lineColOf f.text f.caret
  let line := (splitLines f.text).getD row ""
  let x := w.origin.x + at_.x + caretAlong w.look line col
  let y := w.origin.y + at_.y + Offset.ofDevice (row * (textRows w.look at_).step.count)
  let left := w.activeX.count
  let right := (w.activeX + paneWidth w.width w.m.split.isSome).count
  return ⟨.ofDevice (max (left : Int) (min x.count ((right : Int) - 1))),
    .ofDevice (max (w.bar.count : Int) (min y.count (w.height.count : Int)))⟩

private def preview (w : Window) (s : String) (start length : Nat) : Window :=
  let field := ((Deui.Field.of s).span start (start + length))
  {w with composition := if s.isEmpty || w.inputAt.isNone then none else some field}

/-- The input method owns a temporary field. Its changes cannot modify
the typed line or the selection being replaced. -/
def compositionScene (w : Window) : Option Scene := do
  let field ← w.composition
  let at_ ← w.inputAt
  let width := min w.width (w.look.wide field.text + w.d.px 20)
  let card := pathField w.look width field
  let left := kept w (at_.x - w.d.px fieldPad) card
  let top := min (at_.y - card.natural.ascent).count ((w.height : Offset) - card.natural.height).count
  let shown := over left (.ofDevice (max 0 top)) card
  return shown.placed.scene.translate shown.at_

/-- Losing focus can swallow the eventual button-up, even while a menu
or a prompt is open. Keep any edit already made and end its gesture. -/
def interrupted (w : Window) : Option Model :=
  if w.m.drag.isSome || w.m.scrub.isSome then
    some { w.m with drag := none, scrub := none, typingRun := if w.m.scrub.isSome then false else w.m.typingRun }
  else none

/-- What an event does while a prompt is asking: the keys and what's typed
are the prompt's, and a press is on one of its buttons, in its path, or
does nothing. -/
def asked (w : Window) (laid : Unit → Laid) (p : Prompt) : App.Event → Option Model
  | .text t => some (Model.promptTyped w.m t)
  | .key code true mods => some (Model.promptKey w.reading w.m p code mods)
  | .press x y 0 true clicks mods =>
    let laid := laid ()
    match laid.targetAt (App.pointAt x y), p.field? with
    | some (.prompt on), some typed =>
      if on == Prompt.fieldTag then
        (pathAt w laid typed (App.pointAt x y)).map fun (carets, along) =>
          Model.promptFieldPressed w.m carets along clicks mods
      else some (Model.promptPressed w.reading w.m p on)
    | some (.prompt on), _ => some (Model.promptPressed w.reading w.m p on)
    | _, _ => none
  | .press _ _ 0 false _ _ => if w.m.drag.isSome then some { w.m with drag := none } else none
  | .move x y =>
    match p.field? with
    | some typed =>
      (pathAt w (laid ()) typed (App.pointAt x y)).bind fun (carets, along) => Model.promptFieldDragged w.m carets along
    | _ => none
  | .focus false => w.interrupted
  | _ => none

/-- A drawing link can point into a folded container. Resolve it with
containers open, keeping cell folds and using the current layout's edits.
Only the resulting selection reveals its ancestors in the actual view. -/
def linkSources (w : Window) (_ : Unit) : Page :=
  if !w.m.preset.projected || w.m.paneFolds.isEmpty then w.page else
  let folds := w.m.paneFolds.filter fun (path, closed) =>
    !closed || !(w.m.at? path).any (Model.foldable w.m.preset)
  w.pageFor (w.m.folding folds)

def picking (w : Window) : Bool := (w.m.selection.bind (·.editing)).any (·.picker)

/-- Once the pointer takes over a keyboard-scrolled card, keep the
first visible row in place. Choosing an earlier row must not move it. -/
def moving (w : Window) (p : Point) : Window :=
  let first := w.offerStart <|> do
    guard (w.picking && w.m.menu.isNone && w.m.prompt.isNone && w.pointer != some p)
    let card ← w.completion w.presented
    (card.placed.rooms.filterMap fun
      | (.offer i, _, _) => some i
      | _ => none).min?
  { w with pointer := some p, offerStart := first }

/-- Only a move over an offer changes the choice. Repeating the same
pointer coordinates leaves a keyboard choice alone. -/
def pointOffer (w : Window) (laid : Unit → Laid) (p : Point) : Option Model :=
  if !w.picking || w.pointer == some p then none else
  match w.m.selection, (laid ()).targetAt p with
  | some sel, some (.offer index) =>
    match sel.editing with
    | some (.query field choice) =>
      if choice == some index then none
      else some (w.m.selecting (some { sel with editing := some (.query field (some index)) }))
    | _ => none
  | _, _ => none

/-- Addressed text uses the same command modifier as graphic links, but
    focuses the existing stored value rather than opening a raw source tree.
    Plain presses keep all existing selection rules. -/
def pressDocument (w : Window) (page : Page) (p : Point) (clicks mods : UInt32)
    (device : App.Motion) : Model :=
  let command := App.Mods.has mods App.Mods.super || App.Mods.has mods App.Mods.control
  let linked := if command then
    producerPress w.m page p <|> focusTextLink w.reading w.m page p
    else none
  linked.getD (pressed w.look w.m page p clicks mods w.linkSources device)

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
    match Model.menuKey w.reading w.m code mods with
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
        else w.pressDocument laid.page (App.pointAt x y - laid.origin) clicks mods ⟨x, y⟩)
  | .press _ _ 0 false _ _ =>
    if w.m.drag.isSome || w.m.scrub.isSome then
      if w.m.scrub.isSome then
        some { w.m.selecting (w.m.selection.map (·.rested)) with drag := none, scrub := none, typingRun := false }
      else some { w.m with drag := none }
    else none
  | .move x y =>
    -- Active 2D number scrub: live-adjust the number as the pointer moves.
    if w.m.scrub.isSome then
      w.m.scrubTo [⟨x, y⟩]
    -- The pointer held down in the text being typed: what's selected
    -- follows it.
    else if w.m.drag.isSome then dragged w.look w.m w.presented (App.pointAt x y - w.origin)
    else if w.m.menu.isNone then w.pointOffer laid (App.pointAt x y)
    else
      let on := match (laid ()).targetAt (App.pointAt x y) with
        | some (.menu on) => some on
        | _ => none
      let moved := Model.menuMoved w.m on
      if moved.menu == w.m.menu then none else some moved
  | .close => some (Model.perform w.reading (Model.menuClosed w.m) .quit)
  | .focus false => w.interrupted
  | _ => none

/-- Scroll only the offers when the pointer is over an actual row.
Use the range that fit on screen, including after clamping or a resize. -/
def offerWheel (w : Window) (e : App.Wheel) : Option Nat := do
  guard (w.m.menu.isNone && e.dy != 0 && (w.m.selection.bind (·.editing)).any (·.picker))
  let card ← w.completion w.presented
  let some (.offer _) := (card.placed.marksAt (App.pointAt e.x e.y - card.at_)).head? | none
  let rows := card.placed.rooms.filterMap fun
    | (.offer i, _, _) => some i
    | _ => none
  let first ← rows.min?
  let amount := max 1 (e.dy.abs * 2).toUInt64.toNat
  let last := w.m.offers.length - rows.length
  guard (last > 0)
  return if e.dy > 0 then first - amount else min last (first + amount)

/-- Round and clamp each movement at its own pane. The caller decides
when to tell the screen about a change of the active page's position. -/
def wheel (w : Window) (e : App.Wheel) (move : Offset → Offset → Window) : Window :=
  if w.m.prompt.isSome then w
  else if let some top := w.offerWheel e then { w with offerStart := some top }
  else if w.m.menu.isSome then w
  else
    let by_ := Offset.ofDevice (e.dy * (w.d.px 40).count.toFloat).toInt64.toInt
    let pan (page : Page) (across : Offset) :=
      if e.dx == 0 then across else
        w.withinWidth (across - Offset.ofDevice (e.dx * (w.d.px 40).count.toFloat).toInt64.toInt) page
    if w.inOtherPane (App.pointAt e.x e.y) then
      match w.other with
      | some k => w.scrolledOther (w.withinHeight k.height (w.otherScroll - by_)) (pan ⟨k.pieces⟩ w.otherAcross)
      | none => move (w.withinHeight w.layout.height (w.scroll - by_)) (pan w.page w.across)
    else move (w.withinHeight w.layout.height (w.scroll - by_)) (pan w.page w.across)

/-- Scrolling a card changes no selection or document scroll position,
even when the menu of offers is above the typing line. -/
theorem wheel_over_offers (w : Window) (e : App.Wheel) (top : Nat)
    (free : w.m.prompt = none) (hit : w.offerWheel e = some top) (move : Offset → Offset → Window) :
    w.wheel e move = { w with offerStart := some top } := by simp [wheel, free, hit]

/-- The browser owns the wheel while it is open. An ordinary dialog
continues to block scrolling the document behind it. -/
def wheelAnswer (w : Window) (dy : Float) : Option Model :=
  match w.m.prompt with
  | some (.browse b) =>
    if dy == 0 then none else some (w.m.browseWheel b (browserCapacity w.look (w.height - w.bar) b.view) dy)
  | _ => none

theorem noWheelAnswer (w : Window) (dy : Float) (h : w.m.prompt.isSome ≠ true) :
    w.wheelAnswer dy = none := by
  unfold wheelAnswer
  cases he : w.m.prompt with
  | none => rfl
  | some _ => simp [he] at h

/-- An event answered: the window with what's its own done, which is its
size and density, settled, since the page is laid out again for them;
where the pointer is; and the wheel, which scrolls the page while no
prompt is asking. And the model the editor's handlers make of the rest,
if they make one, before it's settled. -/
def respond (w : Window) : App.Event → Window × Option Model
  | .resize width height => ((w.sized w.d (.ofDevice width.toNat) (.ofDevice height.toNat)).settled, none)
  | .density d => ((w.sized d w.width w.height).settled, none)
  | .leave => (w.pointed none, none)
  | .preedit s start length => (w.preview s start length, none)
  | .scroll x y dx dy => (w.wheel ⟨x, y, dx, dy⟩ (fun s a => w.scrolled s a), w.wheelAnswer dy)
  | .press x y 0 true clicks mods =>
    let p := App.pointAt x y
    let laid (_ : Unit) := w.laid
    match w.m.prompt with
    | some pr => (w, asked w laid pr (.press x y 0 true clicks mods))
    | none =>
      if w.m.menu.isNone && w.inOtherPane p && ((laid ()).targetAt p).isNone then
        let sw := (w.edited (Model.perform w.reading w.m .switchPane).emitted).settled
        (sw, some (sw.pressDocument sw.presented (p - sw.origin) clicks mods ⟨x, y⟩))
      else (w, unasked w laid (.press x y 0 true clicks mods))
  | e =>
    let next := match e with
      | .move x y => w.moving (App.pointAt x y)
      | _ => w
    let laid (_ : Unit) := w.laid
    (next, match w.m.prompt with
      | some p => asked w laid p e
      | none => unasked w laid e)

/-- On focus loss a pointer cannot keep selecting text or writing
numbers. Neither the selection, the prompt nor the document is discarded. -/
theorem focus_lost (w : Window) :
    let m := (w.respond (.focus false)).2.getD w.m
    m.drag = none ∧ m.scrub = none ∧ (w.m.scrub.isSome → m.typingRun = false) ∧
      m.doc = w.m.doc ∧ m.selection = w.m.selection ∧ m.prompt = w.m.prompt := by
  cases hp : w.m.prompt <;>
    simp only [respond, hp, asked, unasked, interrupted] <;> split <;> simp_all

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

/-- A view control is an ordinary linked graphic, but not an address to
write into the document. It receives plain pointer input before the text
editor's selection handler. All changes stay in the model's free state. -/
def viewPress (w : Window) (x y : Float) (clicks : UInt32 := 1) : Option Window := do
  guard (w.m.prompt.isNone && w.m.menu.isNone)
  let laid := w.laid
  let p := App.pointAt x y
  guard ((laid.targetAt p).isNone)
  let localPoint := p-laid.origin
  let (target,at_,room) ← linkUnder laid.page localPoint
  let m := w.m.selecting none
  let m ← match target with
    | .viewControl key action total _ =>
      if total == 0 then none else
      let valid := match action with
        | .seek | .play => true
        | .seekRange first last rev | .playRange first last rev | .focusGroup _ first last rev =>
          m.validReviewRange total first last rev
      if !valid then none else
      let m := {m with viewFocus := some key}
      some <| match action with
      | .seek =>
        let d := ViewDrag.seek key total (x-(localPoint.x-at_.x).count.toFloat) room.width.count.toFloat
        ({m with
          viewDrag := some d, viewPlaying := none, stale := true
          drag := none, scrub := none, typingRun := false}).seekDrag d x
      | .seekRange first last rev =>
        let d := ViewDrag.seekRange key total first last rev (x-(localPoint.x-at_.x).count.toFloat) room.width.count.toFloat
        ({m with
          viewDrag := some d, viewPlaying := none, stale := true,
          drag := none, scrub := none, typingRun := false}).seekDrag d x
      | .play => m.toggleView key total
      | .playRange first last rev => m.toggleRange key total first last rev
      | .focusGroup path first last rev => m.focusReviewGroup key path total first last rev
    | .producer .. => some w.m
    | .orbitControl key _ =>
      let m := {m with
        viewFocus := none, viewPlaying := none, viewDrag := none
        stale := m.stale || m.viewPlaying.isSome, drag := none, scrub := none, typingRun := false}
      if clicks >= 2 then some (m.orbitView key .home) else
      let d := ViewDrag.orbit key ⟨x,y,m.viewCamera key⟩ room.width.count.toFloat
      some {m with viewDrag := some d}
    | _ => none
  return { (w.edited m.emitted).settled with composition := none }

def viewPressEither (w : Window) (x y : Float) (clicks : UInt32 := 1) : Option Window :=
  let p := App.pointAt x y
  if w.m.prompt.isNone && w.m.menu.isNone && w.inOtherPane p && (w.laid.targetAt p).isNone then
    let sw := (w.edited (Model.perform w.reading w.m .switchPane).emitted).settled
    sw.viewPress x y clicks
  else w.viewPress x y clicks

/-- Locate a currently visible view by its actual drawing link, rather than
the order of traversal or an editor-wide special mode. A hidden/offscreen
control cannot capture keyboard input. -/
def visibleViewScope (w : Window) (key : ViewKey) : Option (Nat × Nat × Nat) :=
  let v := w.view
  let paneLeft : Int := w.activeX.count
  let paneRight : Int := paneLeft + (if w.m.split.isSome then w.width.half else w.width).count
  (w.presented.between v.top v.bottom).findSome? fun (at_,piece) =>
    piece.fitted.placed.rooms.findSome? fun (mark,origin,_) =>
      match mark with
      | .drawing links => links.findSome? fun link =>
        let p := w.origin+at_+origin+link.origin
        if !(p.x.count < paneRight && p.x.count+link.room.width.count > paneLeft &&
              p.y.count < w.height.count && p.y.count+link.room.height.count > w.bar.count) then none else
        match link.target with
        | .viewControl k .seek total _ => if k == key then some (total,0,total) else none
        | .viewControl k (.seekRange first last rev) total _ =>
          if k == key && w.m.validReviewRange total first last rev then some (total,first,last) else none
        | _ => none
      | _ => none

def visibleViewTotal (w : Window) (key : ViewKey) : Option Nat :=
  (w.visibleViewScope key).map Prod.fst

def leaveView (w : Window) : Window :=
  if w.m.viewFocus.isNone && w.m.viewDrag.isNone && w.m.viewPlaying.isNone then w else
    let m := {w.m with
      viewFocus := none, viewDrag := none, viewPlaying := none
      viewOrbitChanged := (w.m.viewDrag.bind ViewDrag.orbitKey).orElse (fun _ => w.m.viewOrbitChanged)
      stale := w.m.stale || w.m.viewPlaying.isSome || w.m.viewDrag.isSome}
    w.edited m.emitted

def pruneView (w : Window) : Window :=
  match w.m.viewFocus with
  | some key =>
    if w.m.menu.isSome || w.m.prompt.isSome || (w.visibleViewTotal key).isNone then w.leaveView else w
  | none => if w.m.viewPlaying.isSome then w.leaveView else w

/-- Keyboard commands are local to the focused track. An unrelated editing
key or click leaves this focus, so the editor's ordinary shortcuts retain
their existing behavior. Enter, rather than text Space, plays/pauses. -/
def viewKey (w : Window) (code mods : UInt32) : Option Window := do
  guard (mods == 0 && w.m.menu.isNone && w.m.prompt.isNone)
  let key ← w.m.viewFocus
  let (total,first,last) ← w.visibleViewScope key
  if code == Model.keyEscape then return w.leaveView
  let m := w.m
  let completed := max first (min last (m.viewCursor key total))
  let step := if code == Model.keyLeft then some (max first (completed-1))
    else if code == Model.keyRight then some (min last (completed+1))
    else if code == Model.keyHome then some first
    else if code == Model.keyEnd then some last
    else none
  if let some next := step then
    let m := ({m with viewPlaying := none, stale := m.stale || m.viewPlaying.isSome}).seekView key total next
    return (w.edited m.emitted).settled
  if code == Model.keyReturn then return (w.edited (m.toggleRange key total first last m.reviewRevision).emitted).settled
  none

def endViewDrag (w : Window) : Window :=
  if let some d := w.m.viewDrag then
    w.edited ({w.m with
      viewDrag := none, stale := true
      viewOrbitChanged := d.orbitKey} : Model).emitted
  else w

def viewMoved (w : Window) (p : App.Motion) : Window :=
  let w := w.pointed (some (App.pointAt p.x p.y))
  match w.m.viewDrag with
  | none => w
  | some d =>
    let m := w.m.moveViewDrag d p.x p.y
    (w.edited m.emitted).settled

/-- A composing key belongs to the input method. A commit goes through
ordinary text input once, replacing the original selection. -/
def input (w : Window) (event : App.Event) : Window :=
  match event with
  | .key code down mods =>
    if w.composition.isSome then w else
    -- Modifier keys alone must not scroll a distant selection into view.
    let modifier := 65590 ≤ code && code ≤ 65598
    let next := if modifier then w else
      if down then
        match w.viewKey code mods with
        | some made => made
        | none => w.leaveView.step event
      else w.step event
    { next with commandHeld := App.Mods.has mods App.Mods.control || App.Mods.has mods App.Mods.super }
  | .focus false => { (w.leaveView.step event) with composition := none, commandHeld := false }
  | .press x y 0 true clicks 0 =>
    match w.viewPressEither x y clicks with
    | some made => made
    | none => { (w.leaveView.step event) with composition := none }
  | .press _ _ 0 false .. =>
    if w.m.viewDrag.isSome then w.endViewDrag else w.step event
  | .move x y => if w.m.viewDrag.isSome then w.viewMoved ⟨x,y⟩ else w.step event
  | .resize .. | .density _ => (w.endViewDrag.step event).pruneView
  | .scroll .. => ((if w.m.viewDrag.any (·.isOrbit) then w.endViewDrag else w).step event).pruneView
  | .press _ _ _ true .. | .text _ => { (w.leaveView.step event) with composition := none }
  | _ => w.step event

/-- Even a sequence of composition updates leaves the entire editor
model unchanged, including prompts, drafts and history. -/
theorem preedit_model (w : Window) (s : String) (start length : Nat) :
    (w.input (.preedit s start length)).m = w.m := rfl

/-- Shortcuts during composition cannot act on the selected value. -/
theorem composing_key (w : Window) (code mods : UInt32) (active : w.composition.isSome) :
    w.input (.key code true mods) = w := by simp [input, active]

/-- A commit acts exactly like typing its text and clears the preview. -/
theorem commit_text (w : Window) (s : String) :
    w.input (.text s) = { (w.leaveView.step (.text s)) with composition := none } := rfl

/-- The pointer ends at the last sample. The number follows the whole
path, including when a prior drawing reply has just arrived. -/
def scrubMoves (w : Window) (m : Model) (samples : List App.Motion) : Window × Option Model :=
  match samples.getLast? with
  | none => (w, none)
  | some p =>
    let point := App.pointAt p.x p.y
    (w.pointed (some point), m.scrubTo samples)

/-- Text selection, menus and prompts receive the whole path. Free
hover only sets the pointer when there is no picker. Number scrubs use their own sampling rule. -/
def moves (w : Window) (samples : List App.Motion) : Window :=
  if w.m.prompt.isNone && w.m.scrub.isSome then
    match w.scrubMoves w.m samples with
    | (next, some m) => (next.edited m.emitted).settled
    | (next, none) => next
  else if w.m.prompt.isNone && w.m.drag.isNone && w.m.menu.isNone && !w.picking then
    match samples.getLast? with
    | none => w
    | some p => w.pointed (some (App.pointAt p.x p.y))
  else (samples.map App.Motion.event).foldl step w

/-- A burst of absolute seek samples may be collected while a current
native frame is finishing; only its final sample is needed. The latest
accepted model supplies the same gesture and document. -/
def viewDragMoves (w : Window) (m : Model) (samples : List App.Motion) : Window × Option Model :=
  match samples.getLast?,m.viewDrag with
  | some p,some d =>
    (w.pointed (some (App.pointAt p.x p.y)),some (m.moveViewDrag d p.x p.y))
  | _,_ => (w,none)

/-- Generated seek controls need only the latest absolute position. The
ordinary number scrub, text selection and hover law remain unchanged. -/
def inputMoves (w : Window) (samples : List App.Motion) : Window :=
  if w.m.viewDrag.isSome then
    (samples.getLast?.map (w.viewMoved ·)).getD w
  else w.moves samples

/-- Outside a number scrub, receiving all motion samples together
produces exactly the window that handling them one by one does. -/
theorem moves_ok (w : Window) (samples : List App.Motion) (free : w.m.scrub = none) :
    w.moves samples = (samples.map App.Motion.event).foldl step w := by
  by_cases h : w.m.prompt.isNone && w.m.drag.isNone && w.m.menu.isNone && !w.picking
  · obtain ⟨⟨⟨hp, hd⟩, hm⟩, hk⟩ := by simpa only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true] using h
    induction samples generalizing w with
    | nil => simp [moves, free]
    | cons p ps ih =>
      have one : w.step p.event = w.pointed (some (App.pointAt p.x p.y)) := by
        have no : w.picking = false := by simpa using hk
        cases ho : w.offerStart <;>
          simp [App.Motion.event, step, respond, unasked, pointOffer, hp, free, hd, hm, no, moving, pointed, ho, guard]
      rw [List.map_cons, List.foldl_cons, one, ← ih (w.pointed (some (App.pointAt p.x p.y))) free h hk hm hp hd]
      simp [picking] at hk
      cases ps <;> simp [moves, pointed, free, hp, hd, hm, picking, hk]
      split <;> first | rfl | simp_all
  · simp [moves, free, h]

/-- Integrate every sample in order, then commit just once and draw
the final pointer. Intermediate positions need no layouts of their own. -/
theorem scrub_moves (w : Window) (samples : List App.Motion) (last : App.Motion) (sc : Scrub)
    (active : w.m.scrub = some sc) (free : w.m.prompt = none) (endpoint : samples.getLast? = some last) :
    let final := w.pointed (some (App.pointAt last.x last.y))
    let motion := samples.foldl sc.advance sc.motion
    w.moves samples = match w.m.scrubCommit sc motion with
      | some m => (final.edited m.emitted).settled
      | none => final := by
  simp only [moves, free, Option.isNone_none, active, Option.isSome_some, Bool.and_self,
    ↓reduceIte, scrubMoves, endpoint, Model.scrubTo, Option.bind_some, Scrub.travel]
  cases w.m.scrubCommit sc (samples.foldl sc.advance sc.motion) <;> rfl

/-- Intermediate wheel positions have no frame of their own. -/
private def turn (w : Window) (e : App.Wheel) : Window :=
  w.wheel e fun scroll across => { w with scroll, across }

/-- Consecutive wheel movements in one frame. Keep all the movements,
including reversals at the page edges, and draw just the final view. -/
def wheels (w : Window) (es : List App.Wheel) : Window :=
  if w.m.prompt.isSome then (es.map App.Wheel.event).foldl step w
  else if es.isEmpty then w else w.noting (es.foldl turn w) []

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
theorem scrolled_m (w : Window) (to across : Offset) : (w.scrolled to across).m = w.m := by
  unfold scrolled
  split <;> rfl

theorem scrolled_page (w : Window) (to across : Offset) : (w.scrolled to across).page = w.page := by
  unfold scrolled
  split <;> rfl

/-- Scrolling to the selection leaves the window's model and its page. -/
theorem revealing_m (w : Window) : w.revealing.m = w.m := by
  unfold revealing
  dsimp only
  split
  · rfl
  · exact scrolled_m _ _ _

theorem revealing_page (w : Window) : w.revealing.page = w.page := by
  unfold revealing
  dsimp only
  split
  · rfl
  · exact scrolled_page _ _ _

theorem fitOther_m (w : Window) (top : Bool) : (w.fitOther top).m = w.m := rfl

theorem fitOther_page (w : Window) (top : Bool) : (w.fitOther top).page = w.page := rfl

theorem scrolledTo_m (w : Window) (top reveal : Bool) : (w.scrolledTo top reveal).m = w.m := by
  cases top <;> cases reveal <;> simp only [scrolledTo, fitOther_m, scrolled_m, revealing_m, Bool.false_eq_true, ↓reduceIte]

theorem scrolledTo_page (w : Window) (top reveal : Bool) : (w.scrolledTo top reveal).page = w.page := by
  cases top <;> cases reveal <;>
    simp only [scrolledTo, fitOther_page, scrolled_page, revealing_page, Bool.false_eq_true, ↓reduceIte]

theorem edited_m (w : Window) (es : List Model.Edit) : (w.edited es).m = run Editor.edits es w.m := by
  unfold edited
  dsimp only
  split
  · split <;> rfl
  · rfl

theorem edited_d (w : Window) (es : List Model.Edit) : (w.edited es).d = w.d := by
  unfold edited
  dsimp only
  split
  · split <;> rfl
  · rfl

theorem edited_width (w : Window) (es : List Model.Edit) : (w.edited es).width = w.width := by
  unfold edited
  dsimp only
  split
  · split <;> rfl
  · rfl

theorem grounding_split (w : Window) : w.grounding.1.split = w.m.split := by
  have hc : (Model.caretIn w.m).split = w.m.split := by
    unfold Model.caretIn
    cases w.m.selection with
    | none => rfl
    | some sel =>
      dsimp only
      split <;> rfl
  have hr : ∀ (m : Model) (path : Path), (Model.restDrawn w.reading m path).split = m.split := by
    intro m path
    induction h : path.length using Nat.strongRecOn generalizing path with
    | _ n ih =>
      unfold Model.restDrawn
      dsimp only
      split
      · rfl
      split
      · rfl
      · rename_i more
        cases path with
        | nil => simp at more
        | cons step rest => exact ih _ (by subst h; simp) _ rfl
  unfold grounding
  dsimp only
  split
  · split
    · exact hc
    · dsimp only
      split
      · exact (hr _ _).trans hc
      · exact hc
  · exact hc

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
  have model : (w.edited quiet.emitted).m = quiet.taken := by
    rw [edited_m]
    exact Editor.emitted_all w.m quiet base
  have hsplit : (w.edited quiet.emitted).m.split = w.m.split := by
    rw [model]
    exact grounding_split w
  have hset : (w.edited quiet.emitted).setting = w.setting := by
    simp only [setting, edited_d, edited_width, hsplit]
  have hpage : (w.edited quiet.emitted).page = w.pageFor quiet := by
    rw [pageFor_eq w quiet base]
    show (⟨(w.edited quiet.emitted).layout.pieces⟩ : Page) = _
    rw [Kept.pieces_eq]
    have hps : paneSetting (w.edited quiet.emitted).d (w.edited quiet.emitted).width
        (w.edited quiet.emitted).m.split.isSome = w.setting := hset
    rw [hps, model]
    rfl
  show ((w.edited quiet.emitted).scrolledTo made.toTop w.grounding.2).m.selection.isSome →
    ((w.edited quiet.emitted).scrolledTo made.toTop w.grounding.2).page.drawn = true
  rw [scrolledTo_m, scrolledTo_page, model, hpage, page]
  exact grounding_drawn w

theorem scrolled_grounded (w : Window) (to across : Offset) (g : w.Grounded) : (w.scrolled to across).Grounded := by
  unfold Grounded
  rw [scrolled_m, scrolled_page]
  exact g

/-- What a window does itself for an event leaves its selection drawn, if
it was: a new size or density is settled, and the rest doesn't touch the
page or the model. -/
theorem respond_grounded (w : Window) (e : App.Event) (g : w.Grounded) : (w.respond e).1.Grounded := by
  unfold respond
  split
  · exact settled_grounded _
  · exact settled_grounded _
  · exact g
  · exact g
  · dsimp only [wheel]
    split
    · exact g
    split
    · exact g
    · split
      · exact g
      · split
        · split
          · exact g
          · exact scrolled_grounded _ _ _ g
        · exact scrolled_grounded _ _ _ g
  · dsimp only
    split
    · exact g
    · split
      · exact settled_grounded _
      · exact g
  · dsimp only
    split <;> exact g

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
  { wash := if typing then none else some Editor.wash, ring := some Editor.accent, halves := 2 }

def hoverOutline : Outline := { wash := some Editor.hoverWash, ring := some Editor.hoverRing, halves := 2 }

inductive Hover where
  | occurrence (occ : Occ) (origin : Point) (room : Extent)
  | graphic (link : GraphicLink) (corner : Point)

/-- A canvas takes precedence over its enclosing occurrence, including
in blank areas. A menu, prompt, drag or card suppresses document hover. -/
def hovered (w : Window) (laid : Laid) (other : Bool := false) : Option Hover := do
  if w.m.menu.isSome || w.m.prompt.isSome || w.m.drag.isSome || w.m.scrub.isSome then none else
  let p ← w.pointer
  if (laid.targetAt p).isSome || w.inOtherPane p != other then none else
  let point := p - laid.origin
  let (at_, piece) ← laid.page.pieceAt point
  let rooms := piece.fitted.placed.roomsAt (point - at_)
  if rooms.any (fun (mark, _, _) => match mark with | .drawing _ => true | _ => false) then
    let (link, corner) ← drawingHit at_ point rooms
    return .graphic link corner
  let hit ← pointerTarget piece (point - at_) rooms
  if piece.isSelected hit.target then none else return .occurrence hit.target (hit.origin + at_) hit.room

/-- Use the graphic's own path or glyphs for the accent. A single
pointed shape gets a stronger edge than a whole set linked to a source. -/
def highlightGraphic (l : Look) (link : GraphicLink) (direct : Bool) : List Scene :=
  let color := if direct then Editor.accent else 0x60000000 ||| Editor.accent
  match (l.graphicShapes link.graphic).head? with
  | some (.fill path _) =>
    if direct then [.shape (.stroke path (l.density.px 2) color)]
    else [.shape (.fill path (0xA0000000 ||| Editor.accent))]
  | some (.stroke path thick _) =>
    [.shape (.stroke path (thick + l.density.px 1) color)]
  | some (.text start font size _ text) => [.shape (.text start font size color text)]
  | _ => []

private def highlightedMark : Mark → Bool
  | .occ _ true | .drawing _ => true
  | _ => false

mutual
/-- Pointer regions need looking up only at the pointer. Gather just
the rooms used to paint highlights, in order, translating each once. -/
private def highlightRooms (base : Point) (tail : List (Mark × Point × Extent)) :
    Boxes.Placed Mark → List (Mark × Point × Extent)
  | .shapes .. => tail
  | .mark m room kid =>
    let more := highlightRooms base tail kid
    if highlightedMark m then (m, base, room) :: more else more
  | .group _ kids => highlightChildren base tail kids

private def highlightChildren (base : Point) (tail : List (Mark × Point × Extent)) :
    List (Point × Boxes.Placed Mark) → List (Mark × Point × Extent)
  | [] => tail
  | (at_, kid) :: rest => highlightRooms (at_ + base) (highlightChildren base tail rest) kid
end

private def highlightsAt (base : Point) (rooms : List (Mark × Point × Extent)) :=
  (rooms.filter fun x => highlightedMark x.1).map fun (m, p, r) => (m, p + base, r)

mutual
private theorem highlightRooms_eq (base : Point) (tail : List (Mark × Point × Extent)) :
    ∀ p : Boxes.Placed Mark, highlightRooms base tail p = highlightsAt base p.rooms ++ tail
  | .shapes .. => rfl
  | .mark m room kid => by
    have zero : (⟨0, 0⟩ : Point) + base = base := by
      cases base
      simp only [HAdd.hAdd, Add.add, Point.mk.injEq]
      constructor <;> apply Offset.ext <;> simp
    simp only [highlightRooms, Placed.rooms, highlightRooms_eq base tail kid, highlightsAt, List.filter_cons]
    split <;> simp [*]
  | .group _ kids => highlightChildren_eq base tail kids

private theorem highlightChildren_eq (base : Point) (tail : List (Mark × Point × Extent)) :
    ∀ ps : List (Point × Boxes.Placed Mark),
      highlightChildren base tail ps = highlightsAt base (Placed.roomsAmong ps) ++ tail
  | [] => rfl
  | (at_, kid) :: rest => by
    rw [highlightChildren, highlightRooms_eq, highlightChildren_eq, Placed.roomsAmong]
    simp [highlightsAt, List.filter_map, List.map_map, Function.comp_def, Point.add_assoc]
end

/-- Text highlights and carets go below the page. Graphic highlights
go over the canvas, whose own fills would otherwise hide them. -/
def paneHighlights (w : Window) (page : Page) (v : View) (active : Bool)
    (pointedAt : Option Hover) : List Shape × List Scene :=
  let hover := match pointedAt with
    | some (.occurrence o origin room) => some (o, origin, room)
    | _ => none
  let l := w.look
  let textHover : Option (TextLink × Point × Extent) := do
    guard (active && w.commandHeld && w.m.menu.isNone && w.m.prompt.isNone &&
      w.m.drag.isNone && w.m.scrub.isNone)
    let p ← w.pointer
    guard (!w.inOtherPane p && (w.laid.targetAt p).isNone)
    textLinkUnder w.m page (p - w.origin)
  let chosen := w.m.selectedCell
  let cellAt (path : Path) : Option CellId :=
    match w.m.doc.location? path with
    | some ⟨.cell c, _⟩ => some c
    | _ => none
  let activeCell : Option CellId :=
    (hover.bind fun (h, _, _) => cellOf h <|> cellAt h.path) <|>
    chosen <|>
    (w.m.selection.bind fun sel => cellAt sel.path)
  let activePath : Option Path :=
    (hover.map fun (h, _, _) => h.path) <|> (w.m.selection.map (·.path))
  let shown : List (Point × Piece × List (Mark × Point × Extent)) :=
    (page.between v.top v.bottom).map fun (at_, piece) =>
      let visible := piece.fitted.placed.cut (v.top - at_.y) (v.bottom - at_.y)
      (at_, piece, highlightRooms ⟨0, 0⟩ [] visible)
  let caret := if active then typing w.m page else none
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
  let pointed := match textHover, hover with
    | some (_,at_,room), _ => hoverOutline.shapes w.d at_ room
    | none, some (o, at_, room) =>
      -- The blank strip between stacked items has its baseline at the
      -- top. An inline comma has an ascent and keeps its token outline.
      if o.kind == .insertion && room.ascent == 0 then
        let height := min room.descent (w.d.px 1)
        let top := at_.y + (room.descent - height).half
        [.fill (rectangle at_.x top room.width height) Editor.hoverRing]
      else hoverOutline.shapes w.d at_ room
    | none, none => []
  -- Drawing → Source: hovering a linked graphic highlights its source cell/path.
  let fromLink := match pointedAt with
    | some (.graphic link _) =>
      let exactProducer := match link.target with
        | .producer source revision =>
          if w.commandHeld then findProducerOcc w.m page source revision else none
        | _ => none
      shown.flatMap fun (pat, piece, rooms) =>
        outlines hoverOutline w.d pat rooms fun o =>
          (match link.target with
           | .producer .. => exactProducer == some o
           | _ => matchesLink w.m.doc link.target o) && !piece.isSelected o
    | _ => []
  -- Hovering the drawing singles out just that graphic, even after
  -- jumping to a source shared by many shapes.
  let graphics : List Scene := match pointedAt with
    | some (.graphic link corner) =>
      if (match link.target with | .producer source revision => producerCurrent w.m source revision | _ => true)
      then [.group corner (highlightGraphic l link true)] else []
    | _ =>
      if activeCell.isNone && activePath.isNone then [] else
      shown.flatMap fun (at_, _, rooms) =>
        rooms.filterMap fun (mark, origin, _) =>
          match mark with
          | .drawing links =>
            let highlights := links.foldl (fun shapes link =>
              let matchesSource := match link.target with
                | .cell c => activeCell == some c
                | .path p | .choice p _ _ => activePath == some p
                | .producer source revision =>
                  (activePath.bind w.m.doc.location?) == some source &&
                    producerCurrent w.m source revision
                | .fieldChoice .. | .fieldAppend .. | .viewControl .. | .orbitControl .. => false
              if matchesSource then highlightGraphic l link false ++ shapes else shapes) []
            if highlights.isEmpty then none else some (.group (origin + at_) highlights)
          | _ => none
  -- View input is immediately reflected independently of the expensive
  -- picture. The filled marker and completed count still describe the
  -- exact pixels on screen; a second hollow marker and requested count
  -- describe the latest pending query until its frame actually lands.
  let viewFeedback := shown.flatMap fun (at_,_,rooms) =>
    rooms.filterMap fun (mark,origin,_) =>
      match mark with
      | .drawing links =>
        let feedback := links.flatMap fun link =>
          match link.target with
          | .viewControl key action total displayed =>
            let scope := match action with
              | .seek => some (0,total)
              | .seekRange first last rev =>
                if w.m.validReviewRange total first last rev then some (first,last) else none
              | _ => none
            match scope with
            | none => []
            | some (first,last) =>
              let focus := if active && w.m.viewFocus == some key then highlightGraphic l link true else []
              let requested := max first (min last (w.m.viewCursor key total))
              if requested == displayed then focus else
                let x := link.origin.x + Offset.ofDevice (Int.ofNat (link.room.width.count * (requested-first) / max 1 (last-first)))
                let y := link.origin.y + link.room.height.half
                let pending := s!"Requested {requested}"
                let size := w.d.px 11
                let textX : Offset := link.origin.x + (link.room.width : Offset) - Font.strong.advance size pending
                focus ++ [
                  .shape (.stroke (Deui.circle x y (w.d.px 7)) (w.d.px 2) Editor.accent),
                  .shape (.text ⟨textX,link.origin.y - w.d.px 8⟩ .strong size Editor.accent pending)]
          | .orbitControl key displayed =>
            if w.m.viewCamera key == displayed then [] else
              let size := w.d.px 11
              [.shape (.text ⟨link.origin.x + (link.room.width : Offset) - w.d.px 113,
                link.origin.y + w.d.px 17⟩ .strong size 0xd4e6f0 "Requested view…")]
          | _ => []
        if feedback.isEmpty then none else some (.group (at_+origin) feedback)
      | _ => none
  let scrubTargets :=
    if active && w.commandHeld && w.m.menu.isNone && w.m.prompt.isNone && w.m.scrub.isNone &&
        !w.m.selection.any (·.stage == .pending) then
      shown.flatMap fun (at_, _, rooms) =>
        outlines { ring := some Editor.hoverRing, halves := 2 } w.d at_ rooms fun o =>
          (w.m.scrubNumber o).isSome
    else []
  let whole := page.notebookSelected
  let selected := shown.flatMap fun (at_, piece, rooms) =>
    if whole then
      let room := piece.fitted.extent
      [Shape.fill (rectangle at_.x (at_.y - room.ascent) room.width room.height)
        (if active then Editor.wash else Editor.same)]
    else if piece.drawn then
      if active then outlines (selectedOutline caret.isSome) w.d at_ rooms piece.isSelected
      else outlines { wash := some Editor.same } w.d at_ rooms piece.isSelected
    else []
  let carets := match caret with
    | some (f, at_, room) => caretShapes l Editor.picked Editor.accent f at_ room
    | none => []
  (mistaken ++ same ++ alike ++ scrubTargets ++ pointed ++ fromLink ++ selected ++ carets, graphics ++ viewFeedback)

/-- The inactive split pane's full scene (its washes and visible parts) at `w.otherOrigin`. -/
def otherPaneScene (w : Window) (laid : Laid) (k : Kept (paneSetting w.d w.width true) (Editor.otherModel w.m)) : Scene :=
  let v := w.viewAt w.otherOrigin
  let page : Page := ⟨k.pieces⟩
  let shown := page.presented v
  let hover := w.hovered ⟨shown, w.otherOrigin, laid.overs⟩ true
  let (back, front) := paneHighlights w shown v false hover
  -- The active page is retained underneath. Cover its overflow with
  -- paper, and confine the other page to that same rectangle.
  let corner : Point := ⟨w.otherX, w.bar⟩
  let width := if w.otherX == 0 then w.width.half else w.width - w.width.half
  let height := w.height - w.bar
  let paper := Scene.shape (.fill (rectangle 0 0 width height) Editor.paper)
  let contents := Scene.group (w.otherOrigin - corner)
    (.group ⟨0, 0⟩ (back.map .shape) :: parts.f (v, page.pieces) :: front)
  .clip corner [paper, contents] width height

/-- The two layers around the retained page. The lower one is relative
to the page, the upper one to the window. Keep graphic accents below
the divider, menu bar and cards. -/
def layers (w : Window) (laid : Laid) : Scene × Scene :=
  let (back, front) := paneHighlights w laid.page w.view true (hovered w laid)
  let washes := back.map .shape
  let accents := if front.isEmpty then [] else [Scene.group w.origin front]
  let overs := (laid.overs.map fun o => o.placed.scene.translate o.at_) ++ w.compositionScene.toList
  match w.other, w.m.split with
  | some k, some _ =>
    let half : Pixels := w.width.half
    let divider := Scene.shape (.fill (rectangle half w.bar (w.d.px 1) (w.height - w.bar)) (w.look.color .delimiter))
    let activeBar := Scene.shape (.fill (rectangle w.activeX w.bar half (w.d.px 2)) Editor.accent)
    let other := w.otherPaneScene laid k
    (.group ⟨0, 0⟩ washes, .group ⟨0, 0⟩ (accents ++ other :: divider :: activeBar :: overs))
  | _, _ => (.group ⟨0, 0⟩ washes, .group ⟨0, 0⟩ (accents ++ overs))

/-- The window's scene, from nothing. The document, where the window is
scrolled to: the parts of the page that show and no others, and of each
what shows (`Progred/Shown.lean`), over what's drawn below them. And
above it the menu bar and the cards. -/
def scene (w : Window) : Scene :=
  let (back, front) := w.layers w.laid
  w.framed back front

/-! ## The screen keeps the parts -/

/-- **What the screen is sent for a frame**: what the window has noted
for its parts, then what's below them and what's above the document,
afresh. -/
def frame (w : Window) : List SceneEdit :=
  let (back, front) := w.layers w.laid
  w.pending ++ [.update 0 (.delete 0), .update 0 (.insert 0 back), .delete 1, .insert 1 front]

/-- The window once its frame is sent: nothing's pending. -/
def sent (w : Window) : Window := { w with pending := [] }

/-- A window whose frame is sent has the scene it had. -/
theorem sent_scene (w : Window) : w.sent.scene = w.scene := by
  have same : w.sent.layers w.laid = w.layers w.laid := by
    unfold layers
    dsimp only [sent]
    cases w.other with
    | none => rfl
    | some k =>
      cases w.m.split with
      | none => rfl
      | some p => cases p with | mk _ b => cases b <;> rfl
  have hlaid : w.sent.laid = w.laid := rfl
  unfold scene
  rw [hlaid, same]
  rfl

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

theorem redrawReset_ok (w next : Window) (below above : Scene) :
    run sceneEdits (redrawReset w next) (w.framed below above) = next.framed below above := by
  have moved : ∀ a b : Point, a + (b - a) = b := by
    rintro ⟨ax, ay⟩ ⟨bx, by_⟩
    show Point.mk (ax + (bx - ax)) (ay + (by_ - ay)) = _
    congr 1 <;> (apply Offset.ext; simp <;> omega)
  simp only [redrawReset, framed]
  rw [Deui.run_append]
  split
  · rename_i same
    rw [same]
    rfl
  · show run sceneEdits _ (.group _ [.group (w.origin + (next.origin - w.origin)) [below, _], above]) = _
    rw [moved]
    rfl

theorem notingReset_follows (w next : Window) : w.Follows (w.notingReset next) :=
  ⟨redrawReset w next, rfl, fun below above => redrawReset_ok w next below above⟩

/-- Each way a window changes is followed on the screen. -/
theorem edited_follows (w : Window) (es : List Model.Edit) : w.Follows (w.edited es) := by
  unfold edited
  dsimp only
  split
  · split
    · exact notingReset_follows w _
    · exact noting_follows w _ _ (Kept.next_pieces w.layout _ es)
  · exact noting_follows w _ _ (Kept.next_pieces w.layout _ es)

theorem scrolled_follows (w : Window) (to across : Offset) : w.Follows (w.scrolled to across) := by
  unfold scrolled
  split
  · exact Follows.refl w
  · exact noting_follows w _ _ rfl

theorem scrolledOther_follows (w : Window) (to across : Offset) : w.Follows (w.scrolledOther to across) :=
  ⟨[], (List.append_nil _).symm, fun _ _ => rfl⟩

theorem pointed_follows (w : Window) (to : Option Point) : w.Follows (w.pointed to) :=
  ⟨[], (List.append_nil _).symm, fun _ _ => rfl⟩

theorem revealing_follows (w : Window) : w.Follows w.revealing := by
  unfold revealing
  dsimp only
  split
  · exact Follows.refl w
  · exact scrolled_follows _ _ _

theorem sized_follows (w : Window) (d : Density) (width height : Pixels) : w.Follows (w.sized d width height) := by
  have resized : w.Follows (w.fittedSize d width height) :=
    noting_follows w _ _ (Kept.next_pieces w.layout _ [])
  unfold sized
  dsimp only
  split
  · exact resized.trans (revealing_follows _)
  · exact resized.trans (scrolled_follows _ _ _)

theorem scrolledTo_follows (w : Window) (top reveal : Bool) : w.Follows (w.scrolledTo top reveal) := by
  cases top <;> cases reveal <;> simp only [scrolledTo, Bool.false_eq_true, ↓reduceIte]
  · exact scrolled_follows _ _ _
  · exact (revealing_follows w).trans (scrolled_follows _ _ _)
  · exact (scrolled_follows w 0 0).trans (scrolled_follows _ _ _)
  · exact ((scrolled_follows w 0 0).trans (revealing_follows _)).trans (scrolled_follows _ _ _)

theorem settled_follows (w : Window) : w.Follows w.settled :=
  (edited_follows w _).trans (scrolledTo_follows _ _ _)

theorem respond_follows (w : Window) (e : App.Event) : w.Follows (w.respond e).1 := by
  unfold respond
  split
  · exact (sized_follows w _ _ _).trans (settled_follows _)
  · exact (sized_follows w _ _ _).trans (settled_follows _)
  · exact pointed_follows w _
  · exact ⟨[], (List.append_nil _).symm, fun _ _ => rfl⟩
  · dsimp only [wheel]
    split
    · exact Follows.refl w
    split
    · exact Follows.refl w
    · split
      · exact ⟨[], (List.append_nil _).symm, fun _ _ => rfl⟩
      · split
        · split
          · exact scrolledOther_follows w _ _
          · exact scrolled_follows w _ _
        · exact scrolled_follows w _ _
  · dsimp only
    split
    · exact Follows.refl w
    · split
      · exact (edited_follows w _).trans (settled_follows _)
      · exact Follows.refl w
  · dsimp only
    split
    · exact ⟨[], (List.append_nil _).symm, fun _ _ => rfl⟩
    · exact Follows.refl w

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

private theorem turns (es : List App.Wheel) (w b : Window) (h : w.sent = b.sent) (free : w.m.prompt.isSome ≠ true) :
    (es.foldl turn w).page = w.page ∧
    (es.foldl turn w).sent = ((es.map App.Wheel.event).foldl step b).sent := by
  induction es generalizing w b with
  | nil => exact ⟨rfl, h⟩
  | cons e es ih =>
    have page : (turn w e).page = w.page := by
      simp only [turn, wheel]
      split <;> try rfl
      split <;> try rfl
      split <;> try rfl
      split <;> try rfl
      split <;> rfl
    have stillFree : (turn w e).m.prompt.isSome ≠ true := by
      simp only [turn, wheel, ite_eq_right free]
      split <;> try exact free
      split <;> try exact free
      split
      · split <;> exact free
      · exact free
    have one : (turn w e).sent = (b.step e.event).sent := by
      have eq : w = { b with pending := w.pending } :=
        congrArg (fun z : Window => { z with pending := w.pending }) h
      have move (s a : Offset) : { b with scroll := s, across := a, pending := [] } =
          (b.scrolled s a).sent := by
        unfold scrolled
        split
        · rename_i same
          rw [same.1, same.2]
          rfl
        · rfl
      have free' : b.m.prompt.isSome ≠ true := by rw [eq] at free; exact free
      rw [eq]
      have pane : { b with pending := w.pending }.inOtherPane = b.inOtherPane := rfl
      have card : { b with pending := w.pending }.offerWheel e = b.offerWheel ⟨e.x, e.y, e.dx, e.dy⟩ := rfl
      simp only [turn, App.Wheel.event, step, respond, noWheelAnswer b e.dy free', wheel, pane, card]
      split <;> try rfl
      split <;> try rfl
      split <;> try rfl
      split
      · split
        · rfl
        · exact move _ _
      · exact move _ _
    exact ⟨(ih _ _ one stillFree).1.trans page, (ih _ _ one stillFree).2⟩

/-- Drawing once for a run of wheel movements has the very same window
after sending as stepping through every event. Its edits extend the
pending ones and take the screen to that window. -/
theorem wheels_ok (w : Window) (es : List App.Wheel) :
    w.Follows (w.wheels es) ∧
    (w.wheels es).sent = ((es.map App.Wheel.event).foldl step w).sent := by
  unfold wheels
  split
  · exact ⟨play_follows _ _, rfl⟩
  rename_i free
  cases es with
  | nil => exact ⟨Follows.refl w, rfl⟩
  | cons e es =>
    have h := turns (e :: es) w w rfl free
    exact ⟨noting_follows w _ [] (congrArg Page.pieces h.1), h.2⟩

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
