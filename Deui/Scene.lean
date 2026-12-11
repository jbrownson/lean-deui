import Deui.Lists
import Deui.Shape

/-!
What's on the screen: a tree of shapes, targets and groups, each group at
a place in the group it's in, so moving anything is one edit. A group's
children are a list.

Every place and length here is in the display's pixels, by its type
(`Deui/Pixels.lean`): a window measures in pixels, and nothing is scaled
on the way to the screen.
-/

namespace Deui

inductive Scene where
  /-- A rectangle a press can land on, its top left at `at_`, with a tag
  that says what it's for. It draws nothing. -/
  | target (at_ : Point) (width height : Pixels) (tag : UInt32)
  /-- What's in it, each placed from `at_`. -/
  | group (at_ : Point) (children : List Scene)
  /-- A shape, its points from the group it's in. -/
  | shape (s : Shape)
  deriving BEq, Repr

/-- A scene's edits. `translate` moves a target, a shape or a group.
`insert`, `delete`, `update` and `shift` act on a group's children by
position: `update` applies an edit to the child at a position, and `shift`
translates every child from a position on. An edit that doesn't fit what it
meets leaves it as it is. -/
inductive SceneEdit where
  | translate (by_ : Point)
  | insert (i : Nat) (child : Scene)
  | delete (i : Nat)
  | update (i : Nat) (e : SceneEdit)
  | shift (i : Nat) (by_ : Point)

def Scene.translate (by_ : Point) : Scene → Scene
  | .target at_ width height tag => .target (at_ + by_) width height tag
  | .group at_ children => .group (at_ + by_) children
  | .shape s => .shape (s.moved by_)

/-- The children from position `i` on, translated. -/
def shifted (by_ : Point) : List Scene → Nat → List Scene
  | [], _ => []
  | h :: t, 0 => h.translate by_ :: shifted by_ t 0
  | h :: t, i + 1 => h :: shifted by_ t i

/-- The scene after one edit. -/
def SceneEdit.apply : SceneEdit → Scene → Scene
  | .translate by_, s => s.translate by_
  | .insert i c, .group at_ cs => .group at_ (Lists.insert cs i c)
  | .delete i, .group at_ cs => .group at_ (Lists.remove cs i)
  | .update i e, .group at_ cs => .group at_ (cs.modify i e.apply)
  | .shift i by_, .group at_ cs => .group at_ (shifted by_ cs i)
  | _, s => s

abbrev sceneEdits : EditStructure := ⟨Scene, SceneEdit, SceneEdit.apply⟩

end Deui

namespace Deui

/-! ## Hitting -/

/-- What a point lands on: the path to the target, through each group's
children by position, and the target's tag. The path is the target's
identity: the scene's edits keep it current. -/
structure Hit where
  path : List Nat
  tag : UInt32

/-- Whether `p` is in the span from `lo`, `size` long. -/
def within (lo : Offset) (size : Pixels) (p : Offset) : Bool := lo.count ≤ p.count && p.count < lo.count + size.count

mutual
/-- What a point lands on in a scene: the topmost target containing it. A
group's place moves the point into its children's. -/
def Scene.hit (p : Point) : Scene → Option Hit
  | .target at_ width height tag => if within at_.x width p.x && within at_.y height p.y then some ⟨[], tag⟩ else .none
  | .group at_ cs => Scene.hitAmong (p - at_) 0 cs
  | _ => .none

/-- What the point lands on among children, the first at position `i`:
what's drawn later is on top, so later children are asked first. -/
def Scene.hitAmong (p : Point) (i : Nat) : List Scene → Option Hit
  | [] => .none
  | c :: cs =>
    match Scene.hitAmong p (i + 1) cs with
    | some h => some h
    | .none => (c.hit p).map fun h => ⟨i :: h.path, h.tag⟩
end

end Deui
