module

public import TwoSizeCaching.Network

/-! # Signed changes indexed by page type -/

@[expose] public section

namespace TwoSizeCaching.Net

structure Step (α : Type) (d : ℕ) where
  tag : Fin d
  positive : Bool
  bit : α → Bool

variable {α : Type} {d : ℕ}

def Step.value (w : Fin d → ℕ) (x : α) (e : Step α d) : ℤ :=
  if e.bit x then (if e.positive then (w e.tag : ℤ) else -(w e.tag : ℤ)) else 0

end TwoSizeCaching.Net
