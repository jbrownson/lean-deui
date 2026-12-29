import Progred.Gid

/-! An optional stored producer for a pure computed value. It identifies a
source expression, not a runtime invocation, and is not a write capability.
No global evaluator state or effect is involved. -/
namespace Progred.Producer

structure Observed (α : Type) where
  value : α
  source : Option Location := none

def unobserved (value : α) : Observed α := ⟨value,none⟩

def capture (source : Location) (value : α) : Observed α := ⟨value,some source⟩

def Observed.map (f : α → β) (x : Observed α) : Observed β :=
  ⟨f x.value,x.source⟩

theorem map_value (f : α → β) (x : Observed α) :
    (x.map f).value = f x.value := rfl

theorem map_source (f : α → β) (x : Observed α) :
    (x.map f).source = x.source := rfl

end Progred.Producer
