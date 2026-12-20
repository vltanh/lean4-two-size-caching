module

public import TwoSizeCaching.Defs

/-! # The order of snapshots and the light columns of a test -/

@[expose] public section

namespace TwoSizeCaching

variable {n m L : ℕ}

private theorem period_pos (s : Snap n m L) : 0 < L :=
  Nat.pos_of_mul_pos_left (Nat.zero_le s.val |>.trans_lt s.isLt)

theorem row_lt (s : Snap n m L) : row s < rows n m :=
  (Nat.div_lt_iff_lt_mul (period_pos s)).mpr s.isLt

theorem row_mono {s t : Snap n m L} (h : s ≤ t) : row s ≤ row t :=
  Nat.div_le_div_right h

private theorem before_next_row (s : Snap n m L) : s.val < (row s + 1) * L :=
  (Nat.div_lt_iff_lt_mul (period_pos s)).mp (Nat.lt_succ_self (row s))

/-- Consecutive snapshots lie in the same row or adjacent rows. -/
theorem row_step {s t : Snap n m L} (h : t.val = s.val + 1) : row t ≤ row s + 1 := by
  apply Nat.le_of_mul_le_mul_right _ (period_pos s)
  exact (Nat.div_mul_le_self t.val L).trans (h.symm ▸ before_next_row s)

theorem row_zero (hL : 0 < L) :
    row (n := n) (m := m) (L := L) ⟨0, Nat.mul_pos (by unfold rows; omega) hL⟩ = 0 :=
  Nat.zero_div L

theorem row_last {s : Snap n m L} (h : s.val + 1 = rows n m * L) :
    row s + 1 = rows n m := by
  apply Nat.le_antisymm (row_lt s)
  apply Nat.le_of_mul_le_mul_right _ (period_pos s)
  rw [← h]
  exact before_next_row s

theorem row_atTest (hL : 0 < L) (t : Tick n m) : row (atTest hL t) = 2 * t.val + 2 :=
  Nat.mul_div_cancel _ hL

theorem atTest_mono (hL : 0 < L) {i j : Tick n m} (h : i ≤ j) :
    atTest hL i ≤ atTest hL j := by
  exact Fin.mk_le_mk.mpr
    (Nat.mul_le_mul_right L (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 2))

theorem lights_test (e : Edges n m) (t : Tick n m) :
    lights e (2 * t.val + 2) = {(test e t).1, (test e t).2} := by
  simp [lights, t.isLt]

theorem lights_cases (e : Edges n m) (r : ℕ) :
    lights e r = ∅ ∨ ∃ t : Tick n m, r = 2 * t.val + 2 := by
  unfold lights
  dsimp only
  split
  · rename_i h
    exact Or.inr ⟨⟨_, h.1⟩, h.2⟩
  · exact Or.inl rfl

theorem lights_card (e : Edges n m) (r : ℕ) : (lights e r).card ≤ 2 := by
  rcases lights_cases e r with h | ⟨t, rfl⟩
  · simp [h]
  rw [lights_test]
  simpa using Finset.card_insert_le (test e t).1 {(test e t).2}

end TwoSizeCaching
