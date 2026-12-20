module

public import TwoSizeCaching.Defs
public import TwoSizeCaching.Prefix
public import TwoSizeCaching.Lights

/-! # Recovering missing labels from saturated cuts -/

@[expose] public section

namespace TwoSizeCaching

open Finset

variable {n m L p q : ℕ}

theorem advance_rows (s : Snap n m L) :
    row s ≤ row (advance s) ∧ row (advance s) ≤ row s + 1 := by
  unfold advance
  split
  · exact ⟨row_mono (Fin.mk_le_mk.mpr (Nat.le_succ _)), row_step rfl⟩
  · exact ⟨le_rfl, Nat.le_succ _⟩

private theorem cut_chain {A : Snap n m L → Finset (Col n)}
    (hc : ∀ s, (A s).card = 4 * n) (hm : ∀ i, (cross A i).card ≤ 4 * n)
    {s t : Snap n m L} (hst : s ≤ t) : Dominates (A s) (A t) := by
  have step (u : Snap n m L) : Dominates (A u) (A (advance u)) := by
    intro r
    by_cases h : r ≤ 6 * n
    · exact hm (u, ⟨r, Nat.lt_succ_of_le h⟩)
    have he : mix (A u) (A (advance u)) r = A (advance u) := by
      ext ⟨v, i⟩
      have hr : rank (v, i) < r := by simp only [rank]; omega
      simp [mix, hr, Nat.not_le.mpr hr]
    rw [he, hc]
  have walk (j : ℕ) (hj : s.val ≤ j) (ht : j < rows n m * L) :
      Dominates (A s) (A ⟨j, ht⟩) := by
    induction j, hj using Nat.le_induction with
    | base =>
      intro r
      have eq : mix (A s) (A s) r = A s := by
        ext v
        by_cases h : rank v < r
        · simp [mix, h, Nat.not_le.mpr h]
        · simp [mix, h, Nat.le_of_not_lt h]
      rw [show (⟨s.val, ht⟩ : Snap n m L) = s from rfl, eq, hc]
    | succ j _ ih =>
      let u : Snap n m L := ⟨j, by omega⟩
      have hh : advance u = ⟨j + 1, ht⟩ := by simp [advance, u, ht]
      have hstep := step u
      rw [hh] at hstep
      exact dom_trans (hc _) (ih u.isLt) hstep
  exact walk t.val hst t.isLt

/-- **Lemma 4** (`lem:prefix`). Successive mixed cuts and saturated endpoint rows
determine a nonincreasing omitted label for each triple. -/
theorem chain {e : Edges n m} {A : Snap n m L → Finset (Col n)}
    (hL : 0 < L) (hb : Blocks e p q A) (hc : ∀ s, (A s).card = 4 * n)
    (hm : ∀ i, (cross A i).card ≤ 4 * n) :
    ∃ x : Snap n m L → Triple n → Fin 3,
      (∀ s, A s = state (x s)) ∧ (∀ s t, s ≤ t → ∀ v, x t v ≤ x s v) := by
  have hS : 0 < rows n m * L := Nat.mul_pos (by unfold rows; omega) hL
  let first : Snap n m L := ⟨0, hS⟩
  let last : Snap n m L := ⟨rows n m * L - 1, by omega⟩
  have hF : A first = state (fun _ => 2) :=
    eq_of_subset_of_card_le (hb.1 first (row_zero hL)) (by rw [state_card, hc])
  have hZ : A last = state (fun _ => 0) :=
    eq_of_subset_of_card_le (hb.2.1 last (row_last (by dsimp [last]; omega))) (by rw [state_card, hc])
  have ex (s : Snap n m L) : ∃ x, A s = state x := by
    apply prefix_state (A s) (hc s)
    · rw [← hF]
      exact cut_chain hc hm (s := first) (t := s) (Nat.zero_le _)
    · rw [← hZ]
      exact cut_chain hc hm (s := s) (t := last) (by
        change s.val ≤ rows n m * L - 1
        have := s.isLt
        omega)
  choose x hx using ex
  refine ⟨x, hx, fun s t h => (state_mono _ _).mp ?_⟩
  rw [← hx, ← hx]
  exact cut_chain hc hm h

end TwoSizeCaching
