module

public import TwoSizeCaching.Defs
public import TwoSizeCaching.Guards

/-! # Savings across guard groups -/

@[expose] public section

namespace TwoSizeCaching

variable {ι : Type} [Fintype ι] {a b p q M D : ℕ} {k l d : ι → ℕ} {f : Flags ι}

/-- **Lemma 3** (`lem:sat`). A surplus at any snapshot incurs losses in both
groups. The term `D` accounts for losses at all other marks. -/
theorem tight (ha : 0 < a) (hab : a < b) (hp : 0 < p) (hq : 0 < q)
    (hlk : ∀ i, l i ≤ k i) (hld : ∀ i, l i ≤ d i) (hd : ∀ i, d i ≤ 2)
    (hf : CanFit a b M k l d f)
    (ht : M * Fintype.card ι + (debit p q d f + D) ≤ (∑ i, k i)) :
    debit p q d f = 0 ∧ D = 0 ∧ ∀ i, k i = M := by
  have bound : 2 * (∑ i, (k i - M)) ≤ debit p q d f + D := by
    apply Nat.le_add_right_of_le
    rw [Nat.two_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h j := excess ha hab hp hq (hlk i) (hld i) (hd i) (hf i j)
    have h₁ := h false
    have h₂ := h true
    omega
  obtain ⟨hz, heq⟩ := (saturation M _ k bound).2 ht
  exact ⟨by omega, by omega, heq⟩

/-- A zero debit forces hits on every guard in every group. -/
theorem all_guards (hp : 0 < p) (hq : 0 < q) (hz : debit p q d f = 0) :
    ∀ i j, f i j = (true, true) := by
  intro i j
  have hi := Finset.sum_eq_zero_iff.mp hz i (Finset.mem_univ i)
  have hj : loss p q (d i) (f i j).1 (f i j).2 = 0 := by
    cases j <;> omega
  revert hj
  rcases f i j with ⟨g, h⟩
  cases g <;> cases h <;> by_cases hd : d i = 2 <;> simp [loss, hd] <;> omega

/-- At every mark, both guards fit beside the retained core pages. -/
theorem paid (hp : 0 < p) (hq : 0 < q)
    (hf : CanFit a b M k l d f) (hz : debit p q d f = 0) :
    ∀ i, Fits a b M (k i) (l i) (d i) true true := by
  intro i
  have hi := hf i false
  rw [all_guards hp hq hz i false] at hi
  exact hi

end TwoSizeCaching
