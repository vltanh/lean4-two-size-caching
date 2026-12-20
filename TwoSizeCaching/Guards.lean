module

public import TwoSizeCaching.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Capacity and saturation at the guard groups -/

@[expose] public section

namespace TwoSizeCaching

variable {a b p q M k l d : ℕ} {g h : Bool}

/-- Charging every selected core page at size `b` overcounts each light page by `b - a`. -/
theorem load_balance (hab : a < b) (hlk : l ≤ k) :
    coreLoad a b k l + l * (b - a) = k * b := by
  unfold coreLoad
  rw [Nat.add_assoc, ← Nat.left_distrib, Nat.add_sub_of_le hab.le,
    ← Nat.right_distrib, Nat.sub_add_cancel hlk]

/-- The local rule at a mark. When both live light pages are present, a full
selection must include a light page to leave room for the heavy guards. -/
theorem room (ha : 0 < a) (hab : a < b) (hlk : l ≤ k) (hld : l ≤ d) (hd : d ≤ 2) :
    Fits a b M k l d true true ↔ k ≤ M ∧ (k = M → d = 2 → 0 < l) := by
  simp only [Fits, ite_true, guardSize, Nat.mul_comm b M]
  have hb := load_balance hab hlk
  constructor
  · intro hf
    constructor
    · by_contra! hk
      have hm := Nat.mul_le_mul_right b (show M + 1 ≤ k by omega)
      rw [Nat.add_mul, Nat.one_mul] at hm
      split at hf
      · have hs := Nat.mul_le_mul_right (b - a) (show l ≤ 2 by omega)
        rw [Nat.two_mul] at hs
        omega
      · have hs := Nat.mul_le_mul_right (b - a) (show l ≤ 1 by omega)
        rw [Nat.one_mul] at hs
        omega
    · rintro rfl rfl
      by_contra! hz
      have hl : l = 0 := by omega
      simp [hl] at hb hf
      omega
  · rintro ⟨hk, hfull⟩
    rcases hk.eq_or_lt with rfl | hlt
    · split
      · rename_i hd'
        have hs := Nat.mul_le_mul_right (b - a) (hfull rfl hd')
        rw [Nat.one_mul] at hs
        omega
      · omega
    · have hm := Nat.mul_le_mul_right b (show k + 1 ≤ M by omega)
      rw [Nat.add_mul, Nat.one_mul] at hm
      split <;> omega

/-- Each selection above `M` costs at least one unit in forgone guard savings. -/
theorem excess (ha : 0 < a) (hab : a < b) (hp : 0 < p) (hq : 0 < q)
    (hlk : l ≤ k) (hld : l ≤ d) (hd : d ≤ 2) (hf : Fits a b M k l d g h) :
    k ≤ M + loss p q d g h := by
  apply ((room ha hab hlk hld hd).mp ?_).1
  have hp' := Nat.mul_le_mul_left b (show 1 ≤ p from hp)
  have hq' := Nat.mul_le_mul_left b (show 1 ≤ q from hq)
  rw [Nat.mul_one] at hp' hq'
  unfold Fits at hf ⊢
  rw [Nat.mul_add]
  cases g <;> cases h <;> by_cases hd' : d = 2 <;>
    simp [loss, guardSize, hd', Nat.mul_add] at hf ⊢ <;> omega

/-- **Lemma 3** (`lem:sat`). Each snapshot surplus costs at least its value
in both guard groups. Reaching the target therefore forces zero guard loss
and exactly `M` core selections at every snapshot. -/
theorem saturation {ι : Type} [Fintype ι] (M D : ℕ) (k : ι → ℕ)
    (hex : 2 * (∑ i, (k i - M)) ≤ D) :
    (∑ i, k i) ≤ M * Fintype.card ι + D ∧
      (M * Fintype.card ι + D ≤ (∑ i, k i) → D = 0 ∧ ∀ i, k i = M) := by
  have hsum : (∑ i, k i) + (∑ i, (M - k i)) = M * Fintype.card ι + ∑ i, (k i - M) := by
    have hc : (∑ _i : ι, M) = M * Fintype.card ι := by
      rw [Finset.sum_const, Finset.card_univ, Nat.mul_comm]
      rfl
    rw [← hc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by omega
  refine ⟨by omega, fun ht => ⟨by omega, fun i => ?_⟩⟩
  have hu : (∑ i, (k i - M)) = 0 := by omega
  have hv : (∑ i, (M - k i)) = 0 := by omega
  have h₁ := Finset.sum_eq_zero_iff.mp hu i (Finset.mem_univ i)
  have h₂ := Finset.sum_eq_zero_iff.mp hv i (Finset.mem_univ i)
  omega

end TwoSizeCaching
