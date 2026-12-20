module

public import TwoSizeCaching.Defs
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # One page size and the live subset algorithm

For uniform sizes the capacity constraints form an interval matrix. For arbitrary
sizes the number of possible subsets depends on the live width and the minimum size.
-/

@[expose] public section

namespace TwoSizeCaching

open Finset

variable {ι : Type}

/-- The cut after request `t` counts exactly the gaps live there. -/
theorem cut_entry (forced : Bool) (u v : ι → ℕ) (t : ℕ) (j : ι) :
    gapMatrix forced u v (if forced then 2 * t + 1 else t) j =
      if u j ≤ t ∧ t < v j then 1 else 0 := by
  cases forced <;> simp only [gapMatrix, Matrix.of_apply, Bool.false_eq_true, ite_false, ite_true]
    <;> split_ifs <;> omega

/-- During forced service, only gaps strictly spanning request `t` consume
capacity in addition to the requested page. -/
theorem service_entry (u v : ι → ℕ) (t : ℕ) (j : ι) :
    gapMatrix true u v (2 * t) j = if u j < t ∧ t < v j then 1 else 0 := by
  simp only [gapMatrix, Matrix.of_apply, ite_true]
  split_ifs <;> omega

/-- Each column of the capacity matrix has consecutive ones. -/
theorem consecutive (forced : Bool) (u v : ι → ℕ) (j : ι) {i t k : ℕ}
    (hit : i ≤ t) (htk : t ≤ k) (hi : gapMatrix forced u v i j = 1)
    (hk : gapMatrix forced u v k j = 1) : gapMatrix forced u v t j = 1 := by
  cases forced <;> simp [gapMatrix] at hi hk ⊢ <;> omega

private def intervals {n : ℕ} (r u v : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if u j ≤ r i ∧ r i < v j then 1 else 0

/-- Among intervals covering the earliest sampled row, one ending first has
support contained in every other. Subtracting its column from the others
leaves an interval matrix with a single nonzero entry in that row. -/
private theorem interval_det {n : ℕ} (r u v : Fin n → ℕ) :
    (intervals r u v).det ∈ Set.range SignType.cast := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨i, _, hi⟩ := univ.exists_min_image r univ_nonempty
    let S := univ.filter fun j => u j ≤ r i ∧ r i < v j
    have active (j : Fin (n + 1)) : j ∈ S ↔ u j ≤ r i ∧ r i < v j := by simp [S]
    by_cases hs : S.Nonempty
    · obtain ⟨k, hk, hmin⟩ := S.exists_min_image v hs
      let t (j : Fin (n + 1)) := if j ≠ k ∧ j ∈ S then v k else u j
      let c (j : Fin (n + 1)) : ℤ := if j ≠ k ∧ j ∈ S then -1 else 0
      have hdet : (intervals r t v).det = (intervals r u v).det := by
        rw [← Matrix.det_transpose, ← Matrix.det_transpose (intervals r u v)]
        apply Matrix.det_eq_of_forall_row_eq_smul_add_const c k (by simp [c])
        intro j x
        by_cases hj : j ≠ k ∧ j ∈ S
        · have hv := hmin j hj.2
          have huj := ((active j).mp hj.2).1.trans (hi x (mem_univ x))
          have huk := ((active k).mp hk).1.trans (hi x (mem_univ x))
          simp [intervals, c, t, hj, huj, huk]
          split_ifs <;> omega
        · simp [intervals, c, t, hj]
      have hrow (j : Fin (n + 1)) (hj : j ≠ k) : intervals r t v i j = 0 := by
        by_cases hj' : j ∈ S
        · have hv := ((active k).mp hk).2
          simp [intervals, t, hj, hj', Nat.not_le.mpr hv]
        · have h := mt (active j).mpr hj'
          simp [intervals, t, hj', h]
      have hval : intervals r t v i k = 1 := by
        simp [intervals, t, (active k).mp hk]
      rw [← hdet, Matrix.det_succ_row _ i, Fintype.sum_eq_single k (fun j hj => by
        rw [hrow j hj, mul_zero, zero_mul]), hval, mul_one]
      obtain ⟨s, he⟩ := ih (r ∘ i.succAbove) (t ∘ k.succAbove) (v ∘ k.succAbove)
      refine ⟨(-1 : SignType) ^ (i.val + k.val) * s, ?_⟩
      simp only [SignType.coe_mul, SignType.coe_pow, he]
      rfl
    · refine ⟨0, ?_⟩
      rw [SignType.coe_zero, eq_comm]
      apply Matrix.det_eq_zero_of_row_eq_zero i
      intro j
      have hj : j ∉ S := fun h => hs ⟨j, h⟩
      simp [intervals, mt (active j).mpr hj]

/-- The uniform-size capacity matrix with the upper and lower variable
bounds appended is totally unimodular under either service policy. -/
theorem gap_tu [DecidableEq ι] (forced : Bool) (u v : ι → ℕ) :
    (((gapMatrix forced u v).fromRows (1 : Matrix ι ι ℤ)).fromRows
      (-1 : Matrix ι ι ℤ)).IsTotallyUnimodular := by
  have h : (gapMatrix forced u v).IsTotallyUnimodular := by
    intro n f g _ _
    exact interval_det (fun i => if forced then f i else 2 * f i + 1)
      (fun j => 2 * u (g j) + 1) (fun j => 2 * v (g j))
  apply (Matrix.IsTotallyUnimodular.fromRows_one _ h).fromRows_unitlike
  intro _ i
  refine ⟨i, -1, funext fun j => ?_⟩
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  split <;> simp

/-- Width bounds all subset states exponentially. With fixed capacity and
a positive minimum size, only polynomially many states fit. -/
theorem state_bound (live : Finset ι) (size : ι → ℕ) (C a : ℕ) (ha : 0 < a)
    (hs : ∀ z ∈ live, a ≤ size z) :
    (∀ S ∈ choices live size C, S.card ≤ C / a) ∧
      (choices live size C).card ≤ 2 ^ live.card ∧
      (choices live size C).card ≤ (C / a + 1) * (live.card + 1) ^ (C / a) := by
  classical
  have small (S : Finset ι) (h : S ∈ choices live size C) : S.card ≤ C / a := by
    obtain ⟨h₁, h₂⟩ := mem_filter.mp h
    apply (Nat.le_div_iff_mul_le ha).mpr
    have hsum : ∑ _z ∈ S, a ≤ ∑ z ∈ S, size z :=
      sum_le_sum fun z hz => hs z (mem_powerset.mp h₁ hz)
    simpa only [sum_const, nsmul_eq_mul, Nat.cast_id] using hsum.trans h₂
  refine ⟨small, ?_, ?_⟩
  · rw [← card_powerset]
    exact card_filter_le _ _
  let B := Finset.range (C / a + 1)
  have cover : choices live size C ⊆ B.biUnion (fun j => powersetCard j live) := by
    intro S h
    exact mem_biUnion.mpr ⟨S.card, mem_range.mpr (Nat.lt_succ_of_le (small S h)),
      mem_powersetCard.mpr ⟨mem_powerset.mp (mem_filter.mp h).1, rfl⟩⟩
  apply (card_le_card cover).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _j ∈ B, (live.card + 1) ^ (C / a) := by
      refine sum_le_sum fun j hj => ?_
      rw [card_powersetCard]
      exact (Nat.choose_le_pow _ _).trans
        ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_lt_succ (mem_range.mp hj))))
    _ = _ := by simp [B]

end TwoSizeCaching
