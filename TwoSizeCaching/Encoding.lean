module

public import TwoSizeCaching.Aggregation
public import TwoSizeCaching.GapSteps
public import TwoSizeCaching.Clauses

/-! # A parsimonious linear encoding for general request traces -/

@[expose] public section

namespace TwoSizeCaching

open Net

variable {N P n : ℕ} {page : Fin N → Fin P}

private lemma project (F : Formula (Gap page) n) (p : Finset (Gap page) → Prop)
    (h : ∀ x, (∀ y, Satisfies F x y → p (selectedGaps page x)) ∧
      (p (selectedGaps page x) → ∃! y, Satisfies F x y)) :
    Set.BijOn (fun a : (Gap page → Bool) × (Fin n → Bool) => selectedGaps page a.1)
      {a | Satisfies F a.1 a.2} {A | p A} := by
  refine ⟨fun a ha => (h a.1).1 a.2 ha, ?_, ?_⟩
  · rintro ⟨x, y⟩ ha ⟨x', y'⟩ hb heq
    change selectedGaps page x = selectedGaps page x' at heq
    have eq : x = x' := by
      funext i
      apply Bool.eq_iff_iff.mpr
      simpa [selectedGaps] using Finset.ext_iff.mp heq i
    subst x'
    have uniq := (h x).2 ((h x).1 y ha)
    exact Prod.ext rfl (uniq.unique ha hb)
  · intro A ha
    let x := fun i => decide (i ∈ A)
    have eq : selectedGaps page x = A := by ext; simp [selectedGaps, x]
    obtain ⟨y, hy, _⟩ := (h x).2 (by rw [eq]; exact ha)
    exact ⟨(x, y), hy, eq⟩

private lemma height (N : ℕ) (hn : 0 < N) :
    ∃ j : ℕ, 4 * N ≤ 2 ^ j ∧ 2 ^ j ≤ 8 * N := by
  have h : 1 < 4 * N := by omega
  refine ⟨Nat.clog 2 (4 * N), Nat.le_pow_clog (by decide) _, ?_⟩
  have hp := Nat.clog_pos (by decide : 1 < 2) h
  have hb := Nat.pow_pred_clog_lt_self 2 h
  generalize Nat.clog 2 (4 * N) = j at *
  cases j with
  | zero => omega
  | succ j => rw [pow_succ]; simp only [Nat.pred_succ] at hb; omega

/-- **Theorem 6** (`thm:upper`), the encoding. For fixed type count the same
linear bound holds for every trace, policy, capacity, budget and choice of
weights. Forgetting auxiliary variables gives the bijection. The size
bound allows a constant formula on the empty trace for negative budgets. -/
theorem encoding (d : ℕ) :
    ∃ K : ℕ, ∀ {N P : ℕ} (page : Fin N → Fin P) (kind : Fin P → Fin d)
      (size cost : Fin d → ℕ) (forced : Bool) (C : ℕ) (B : ℤ),
      ∃ n, ∃ F : Formula (Gap page) n,
        (gaps page).card + n ≤ K * max N 1 ∧ F.length ≤ K * max N 1 ∧ F.length ≤ 4 * n ∧
        (∀ c ∈ F, c.length ≤ 3) ∧
        Set.BijOn (fun a : (Gap page → Bool) × (Fin n → Bool) => selectedGaps page a.1)
          {a | Satisfies F a.1 a.2} {A | Feasible page kind size cost forced C B A} := by
  obtain ⟨M, build⟩ := tests d
  refine ⟨32 * M + 8, ?_⟩
  intro N P page kind size cost forced C B
  have hg : (gaps page).card ≤ N := by simpa using Finset.card_le_univ (gaps page)
  obtain ⟨j, hj, hj'⟩ := height (max N 1) (by omega)
  have hlen : 4 * N ≤ 2 ^ j := by omega
  obtain ⟨ls, ss, total, hl, hs, hin, events⟩ := gap_steps page kind size cost forced
  obtain ⟨T, hT, l, r, f, hf, htest⟩ := build (S := inputs (Gap page)) size cost C
    (total - B) ls ss (hl.trans hlen) (hs.trans hlen) hin
  obtain ⟨n, F, hv, hc, hw, hsat⟩ := to_formula hT hf
  have hb := Nat.mul_le_mul_left M hj'
  rw [← mul_assoc, mul_comm M 8, mul_assoc] at hb
  rw [add_mul, mul_assoc 32]
  refine ⟨n, F, by omega, by omega, hc, hw, project _ _ ?_⟩
  intro x
  obtain ⟨hload, hsave, hbill⟩ := events x
  obtain ⟨el, er, check⟩ := htest x
  have ok : f x = true ↔ Feasible page kind size cost forced C B (selectedGaps page x) := by
    rw [check, ← hbill]
    apply root_checks _ _ _ _ _ _ 0 0
    · simpa using el.trans hload
    · simpa using er.trans hsave
  exact ⟨fun y hy => ok.mp ((hsat x).1 y hy), fun h => (hsat x).2 (ok.mpr h)⟩

end TwoSizeCaching
