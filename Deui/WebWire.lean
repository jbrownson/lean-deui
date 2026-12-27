import Lean.Data.Json
import Deui.Scene

/-!
A host-neutral wire format for the screen boundary. The renderer keeps only
the Scene the Lean view already sent, and applies the SceneEdits in order.
The app, model, projection and hit testing remain in Lean.
-/
namespace Deui.WebWire

open Lean Deui

private def arr (xs : List Json) : Json := .arr xs.toArray
private def str (s : String) : Json := .str s
private def n (x : Nat) : Json := toJson x
private def color (c : UInt32) : Json := n c.toNat
private def coord (p : Point) : List Json := [toJson p.x.count, toJson p.y.count]
private def px (p : Pixels) : Json := n p.count

def segment : Segment → Json
  | .move p => arr (str "M" :: coord p)
  | .line p => arr (str "L" :: coord p)
  | .curve a b p => arr (str "C" :: coord a ++ coord b ++ coord p)
  | .close => arr [str "Z"]

private def outline (o : List Segment) : Json := arr (o.map segment)
private def font : Font → Json
  | .sans => str "sans"
  | .mono => str "mono"
  | .strong => str "strong"
private def delim : Delim → Json
  | .paren => str "paren"
  | .bracket => str "bracket"
  | .brace => str "brace"

/-- Compact hexadecimal wire encoding; each pair is one straight RGBA byte. -/
def hexBytes (bs : ByteArray) : String := Id.run do
  let digits := "0123456789abcdef".toList.toArray
  let mut text := ""
  for b in bs do
    let x := b.toNat
    text := (text.push digits[x/16]!).push digits[x%16]!
  return text

def shape : Shape → Json
  | .fill o c => arr [str "fill", outline o, color c]
  | .stroke o t c => arr [str "stroke", outline o, px t, color c]
  | .text p f sz c t => arr (str "text" :: coord p ++ [font f, px sz, color c, str t])
  | .delimiter p d closing sz a de c =>
    arr (str "delimiter" :: coord p ++ [delim d, toJson closing, px sz, px a, px de, color c])
  | .raster p w h image =>
    arr (str "raster" :: coord p ++ [px w, px h, n image.columns, n image.rows, str (hexBytes image.rgba)])

partial def scene : Scene → Json
  | .target p w h t => arr (str "target" :: coord p ++ [px w, px h, color t])
  | .group p cs => arr (str "group" :: coord p ++ [arr (cs.map scene)])
  | .shape s => arr [str "shape", shape s]
  | .clip p cs w h => arr (str "clip" :: coord p ++ [arr (cs.map scene), px w, px h])

partial def edit : SceneEdit → Json
  | .translate p => arr (str "translate" :: coord p)
  | .insert i c => arr [str "insert", n i, scene c]
  | .delete i => arr [str "delete", n i]
  | .update i e => arr [str "update", n i, edit e]
  | .shift i p => arr (str "shift" :: n i :: coord p)

def edits (es : List SceneEdit) : Json := arr (es.map edit)

def resetPacket (s : Scene) (bg : UInt32) : Json := arr [str "reset", scene s, color bg]
def framePacket (es : List SceneEdit) (bg : UInt32) : Json := arr [str "frame", edits es, color bg]

end Deui.WebWire
