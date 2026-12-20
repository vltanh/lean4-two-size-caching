module

public import TwoSizeCaching.Path
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Approximation ratios for traces with one reuse per page

Every page incurs its initial miss, so even the largest possible savings
cannot exceed the least possible bill.
-/

@[expose] public section

namespace TwoSizeCaching

open Finset

/-- When `r > 0`, achieving a fraction `r / (r + s)` of a reference profit
limits the bill to a factor `(r + s) / r` of the reference bill. -/
theorem profit_transfer {N : ℕ} (d : Trace N) (cost : Fin N → ℕ) (S T : Finset (Fin N))
    (r s : ℕ) (h : r * (∑ z ∈ T, cost z) ≤ (r + s) * (∑ z ∈ S, cost z)) :
    r * bill d cost S ≤ (r + s) * bill d cost T := by
  have hS : (∑ z ∈ S, cost z) ≤ ∑ z, cost z := sum_le_sum_of_subset (subset_univ S)
  have hT : (∑ z ∈ T, cost z) ≤ ∑ z, cost z := sum_le_sum_of_subset (subset_univ T)
  have hb := savings d cost T
  have hcap : (∑ z ∈ S, cost z) ≤ bill d cost T := by omega
  have slack := Nat.mul_le_mul_left s hcap
  have heq := congrArg (r * ·) ((savings d cost S).trans hb.symm)
  rw [Nat.mul_add, Nat.mul_add] at heq
  rw [Nat.add_mul] at h ⊢
  omega

end TwoSizeCaching
