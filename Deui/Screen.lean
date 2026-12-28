import Deui.Events

/-!
The screen: a window, its events, and the scene it keeps. `native/screen.c`
does it with SDL3 (the window and its events), wgpu-native (WebGPU, on
Vulkan) and ThorVG (drawing), each opened with `dlopen`.

The screen keeps a copy of the scene, set once, then changed only by the
scene's edits, which it applies as `SceneEdit.apply` does, reading them as
Lean values. A frame only asks ThorVG to draw what it keeps.
-/

namespace Deui.Screen

open Deui App

/-- Check the native startup thread and finish its process-local setup,
before the application can launch headless workers. On macOS this is
required for Cocoa. The window-open boundary also performs the check. -/
@[extern "deui_screen_check_entry"]
opaque checkNativeEntry : IO Unit

/-- Report the actual native entry thread/stack without requiring a display. -/
@[extern "deui_screen_entry_report"]
opaque nativeEntryReport : IO String

/-- Private native regression using SDL events without a visible window. -/
@[extern "deui_native_wake_check"]
opaque nativeWakeCheck : IO String

opaque WindowPointed : NonemptyType

/-- A window, closed when it's dropped or by `close`. -/
def Window : Type := WindowPointed.type

instance : Nonempty Window := WindowPointed.property

/-- A window of the given size in its system's units, with its title. It
measures in the display's pixels: a scene's places and lengths, the
pointer's place and the window's size are pixels (`Pixels`, `Offset`),
nothing is scaled, and a program scales the lengths it states by the
window's density (`Density.px`). -/
@[extern "deui_window_open"]
opaque Window.open (title : @& String) (width height : UInt32) (composition : Bool := false) : IO Window

/-- Use the system's horizontal drag cursor during a drag, then restore
the default pointer. -/
@[extern "deui_horizontal_cursor"]
opaque Window.horizontalCursor (w : @& Window) (active : Bool) : IO Unit

/-- Where the input method should put its candidate UI, in device pixels. -/
@[extern "deui_input_area"]
opaque Window.inputArea (w : @& Window) (x y height : UInt32) : IO Unit

@[extern "deui_window_density"]
private opaque Window.density480 (w : @& Window) : IO UInt32

@[extern "deui_window_size"]
private opaque Window.sizeWords (w : @& Window) : IO UInt64

/-- How many pixels the system's unit is in the window now. -/
def Window.density (w : Window) : IO Density := do
  return ⟨(← w.density480).toNat, 480⟩

/-- The window's width and height now, in pixels. -/
def Window.size (w : Window) : IO (Pixels × Pixels) := do
  let words ← w.sizeWords
  return (.ofDevice (words >>> 32).toNat, .ofDevice (words &&& 0xFFFFFFFF).toNat)

/-- The events that came, as words, waiting up to `ms` milliseconds for the
first (4294967295: for as long as it takes). Each event is its length in
words, then its kind and fields; `readEvents` reads them. -/
@[extern "deui_window_wait"]
opaque Window.waitWords (w : @& Window) (ms : UInt32) : IO (Array UInt32)

/-- Sets the scene the screen keeps. -/
@[extern "deui_window_set_scene"]
opaque Window.setScene (w : @& Window) (s : @& Scene) : IO Unit

/-- Applies a run of edits to the scene the screen keeps. -/
@[extern "deui_window_edit"]
opaque Window.edit (w : @& Window) (es : @& List SceneEdit) : IO Unit

/-- Draws the scene the screen keeps on a background of 0xRRGGBB, and
shows it. -/
@[extern "deui_window_draw"]
opaque Window.draw (w : @& Window) (background : UInt32) : IO Unit

@[extern "deui_window_close"]
opaque Window.close (w : @& Window) : IO Unit

/-- Headless native outline benchmark: walks `s` and generates HarfBuzz text
and delimiter outlines without opening a window, returning total path commands. -/
@[extern "deui_scene_measure"]
opaque measureScene (s : @& Scene) : IO UInt64

/-- Offer the same bytes as UTF-8 text and with a private MIME type. -/
@[extern "deui_clipboard_offer"]
opaque clipboardOffer (mime text : @& String) : IO Unit

/-- Read a specific format with its byte length, including any NULs. -/
@[extern "deui_clipboard_data"]
opaque clipboardData (mime : @& String) : IO (Option ByteArray)

/-- Puts text on the clipboard. A window must be open. -/
@[extern "deui_clipboard_set"]
opaque clipboardSet (text : @& String) : IO Unit

/-- The clipboard's text: empty when it holds none. A window must be open. -/
@[extern "deui_clipboard_get"]
opaque clipboardGet : IO String

/-- Wake the native event wait from a background reply. This is only a
hint: no model or display state is touched, and unavailable event queues
fall back to normal host polling. Safe before opening or after closing. -/
@[extern "deui_window_wake"]
opaque wake : IO Unit

/-- Sets the window's title. -/
@[extern "deui_window_title"]
opaque setTitle (title : @& String) : IO Unit

@[extern "deui_dialog_file"]
private opaque dialogFile (saving : Bool) (kind pattern from_ : @& String) : IO Bool

@[extern "deui_dialog_answer"]
private opaque dialogAnswer : IO String

@[extern "deui_message_ask"]
private opaque messageAsk (title message accept cancel : @& String) : IO UInt8

/-- Asks the platform for a file, to save to or to open: files of one kind,
by its name and its extension, starting from the folder or file `from_`,
if it's not empty. The dialog is the platform's own, and the app goes on
meanwhile: the answer comes later, by `fileAnswer`, and the wait for events
ends when it does. False if the platform can't be asked at all. -/
def askFile (saving : Bool) (kind extension from_ : String) : IO Bool := dialogFile saving kind extension from_

/-- The answer to the last `askFile`, once: none, till there is one; then
the path chosen, or none if the dialog was left without one; or why the
platform couldn't ask. -/
def fileAnswer : IO (Option (Except String (Option String))) := do
  let raw ← dialogAnswer
  return match raw.toList with
    | 'p' :: path => some (.ok (some (String.ofList path)))
    | 'c' :: _ => some (.ok none)
    | 'e' :: why => some (.error (String.ofList why))
    | _ => none

/-- Asks a question in the platform's message box, with a button that goes
on, which Return presses, and one that doesn't, which Escape does; and
waits for the answer. None if the box couldn't be shown. -/
def ask (title message accept cancel : String) : IO (Option Bool) := do
  let answer ← messageAsk title message accept cancel
  return if answer == 2 then none else some (answer == 1)

def Window.events (w : @& Window) : IO (List Event) := do
  return (readEvents (← w.waitWords 4294967295)).toList

/-- Waits up to `ms` milliseconds for events (4294967295: indefinitely). -/
def Window.eventsWithin (w : @& Window) (ms : UInt32) : IO (List Event) := do
  return (readEvents (← w.waitWords ms)).toList

/-! ## Running an app -/

variable {cs : EditStructure}

/-- Draws the scene the screen keeps, waits for events, plays them through
the app, and sends the screen the edits they made to the scene, until the
window closes. By `turns_edits`, the scene the screen keeps stays the scene
on screen. -/
partial def loop (app : App cs) (w : Window) (background : UInt32) (m : Model app) : IO Unit := do
  w.draw background
  let es ← w.events
  let (m', edits) := turns app m es
  w.edit edits
  unless es.any (· matches .close) do
    loop app w background m'

/-- As `loop`, and after each batch of events asks `outside` for edits that
come from outside the app: results of work, something read. They go to the
state and the screen as an event's do (`applied_shows`, `applied_edits`). -/
partial def loopWith (app : App cs) (outside : cs.Value → IO (List cs.Edit)) (w : Window)
    (background : UInt32) (m : Model app) : IO Unit := do
  let (m, edits) := applied app m (← outside m.state)
  w.edit edits
  w.draw background
  let es ← w.events
  let (m, edits) := turns app m es
  w.edit edits
  unless es.any (· matches .close) do
    loopWith app outside w background m

/-- Runs an app in a window on a background of 0xRRGGBB, from `state`,
until the window closes, and closes it. The window comes open, so the app
can be made for its density and its size. `outside`, if given, supplies
edits from outside the app after each batch of events. -/
def run (app : App cs) (w : Window) (background : UInt32)
    (state : cs.Value) (outside : Option (cs.Value → IO (List cs.Edit)) := none) : IO Unit := do
  let m := start app state
  w.setScene m.scene
  match outside with
  | some outside => loopWith app outside w background m
  | none => loop app w background m
  w.close

end Deui.Screen
