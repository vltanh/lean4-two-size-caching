module

public import TwoSizeCaching.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Core page blocks and the size of the trace -/

@[expose] public section

namespace TwoSizeCaching

/-- A core page of cost `k` spans `k` snapshots of its column. For the
selection indicator `x`, the right side is the sum of saved miss costs. -/
theorem block_credit {L k : ℕ} (hk : 0 < k) (hd : k ∣ L) (x : ℕ → ℕ)
    (hc : ∀ i < L, x i = x (i / k * k)) :
    (∑ i ∈ Finset.range L, x i) = k * ∑ j ∈ Finset.range (L / k), x (j * k) := by
  have partial_sum (b : ℕ) (hb : b * k ≤ L) :
      (∑ i ∈ Finset.range (b * k), x i) = k * ∑ j ∈ Finset.range b, x (j * k) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.succ_mul] at hb ⊢
      rw [Finset.sum_range_add, ih (by omega), Finset.sum_range_succ, Nat.mul_add]
      have he : (∑ i ∈ Finset.range k, x (b * k + i)) = ∑ _i ∈ Finset.range k, x (b * k) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        replace hi := Finset.mem_range.mp hi
        rw [hc (b * k + i) (by omega), Nat.add_comm (b * k) i, Nat.add_mul_div_right _ _ hk,
          Nat.div_eq_of_lt hi, Nat.zero_add]
      rw [he, Finset.sum_const, Finset.card_range]
      rfl
  have h := partial_sum (L / k) (Nat.div_mul_le_self L k)
  rw [Nat.div_mul_cancel hd] at h
  exact h

private theorem sum_rows (L R : ℕ) (x : ℕ → ℕ) :
    (∑ s ∈ Finset.range (R * L), x s) =
      ∑ r ∈ Finset.range R, ∑ i ∈ Finset.range L, x (r * L + i) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private theorem card_by_column {n : ℕ} (S : Finset (Col n)) :
    S.card = ∑ j : Col n, if j ∈ S then 1 else 0 := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact Finset.card_eq_sum_ones S

private theorem at_block_start {n m L p q : ℕ} {e : Edges n m}
    {A : Snap n m L → Finset (Col n)} (h : Blocks e p q A)
    {r : ℕ} (hr : r < rows n m) (j : Col n) {i : ℕ} (hi : i < L)
    {k : ℕ} (hk : 0 < k) (hcost : k = if j ∈ lights e r then p else q) :
    j ∈ selectedAt A (r * L + i) ↔ j ∈ selectedAt A (r * L + i / k * k) := by
  have hL : 0 < L := by omega
  have hj := Nat.lt_of_le_of_lt (Nat.div_mul_le_self i k) hi
  have hb : r * L + L ≤ rows n m * L := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right L hr
  let s : Snap n m L := ⟨r * L + i, by omega⟩
  let t : Snap n m L := ⟨r * L + i / k * k, by omega⟩
  have hs : row s = r := by
    simp only [row, s, Nat.add_comm (r * L), Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hi,
      Nat.zero_add]
  have ht : row t = r := by
    simp only [row, t, Nat.add_comm (r * L), Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hj,
      Nat.zero_add]
  rw [selectedAt, selectedAt, dite_eq_left s.isLt, dite_eq_left t.isLt]
  apply h.2.2 s t (hs.trans ht.symm) j
  rw [hs, ← hcost]
  simp only [s, t, Nat.add_comm (r * L), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt hj, Nat.mul_div_cancel _ hk]

/-- The total snapshot credit equals the sum of savings from the selected core pages. -/
theorem core_credit {n m L p q : ℕ} {e : Edges n m} {A : Snap n m L → Finset (Col n)}
    (hp : 0 < p) (hq : 0 < q) (dp : p ∣ L) (dq : q ∣ L) (h : Blocks e p q A) :
    (∑ s, (A s).card) = coreSavings e p q A := by
  have hs : (∑ s, (A s).card) = ∑ i ∈ Finset.range (rows n m * L), (selectedAt A i).card := by
    refine Finset.sum_bij (fun s _ => s.val) (fun s _ => Finset.mem_range.mpr s.isLt)
      (fun _ _ _ _ he => Fin.ext he) ?_ ?_
    · exact fun i hi => ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩
    · intro s _
      simp [selectedAt, s.isLt]
  rw [hs, sum_rows, coreSavings]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [card_by_column]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  let k := if j ∈ lights e r then p else q
  have hk : 0 < k := by unfold k; split <;> assumption
  have hd : k ∣ L := by unfold k; split <;> assumption
  apply block_credit hk hd (fun i => if j ∈ selectedAt A (r * L + i) then 1 else 0)
  intro i hi
  simp only [at_block_start h (Finset.mem_range.mp hr) j hi hk rfl]

/-- The request tally for the row construction is polynomial for fixed costs.
`P` counts the core pages. Each core request and each snapshot has its own
mark with eight guard requests. -/
theorem trace_bound {n : ℕ} (hn : 0 < n) (m L p q : ℕ) :
    let T := 6 * n + 3 * m
    let P := T * 2 * (L / p) + (8 * n + (T + 1) * (6 * n) + T * (6 * n - 2)) * (L / q)
    2 * P + 8 * (2 * P + rows n m * L) ≤ (108 * n + 8) * (rows n m * L) := by
  intro T P
  let H := 8 * n + (T + 1) * (6 * n) + T * (6 * n - 2)
  have hcols : T * 2 + H ≤ 6 * n * rows n m := by
    have htest : T * (6 * n - 2) + T * 2 = T * (6 * n) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    change T * 2 + (8 * n + (T + 1) * (6 * n) + T * (6 * n - 2)) ≤ 6 * n * (2 * T + 3)
    rw [Nat.add_mul T, Nat.one_mul, Nat.mul_add (6 * n), Nat.mul_comm 2 T,
      ← Nat.mul_assoc (6 * n) T, Nat.mul_comm (6 * n) T, Nat.mul_comm (6 * n) 3]
    omega
  have hP : P ≤ 6 * n * (rows n m * L) := by
    calc
      P ≤ T * 2 * L + H * L :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.div_le_self L p))
          (Nat.mul_le_mul_left _ (Nat.div_le_self L q))
      _ = (T * 2 + H) * L := (Nat.add_mul _ _ _).symm
      _ ≤ (6 * n * rows n m) * L := Nat.mul_le_mul_right L hcols
      _ = 6 * n * (rows n m * L) := Nat.mul_assoc _ _ _
  rw [Nat.add_mul, Nat.mul_assoc 108]
  rw [Nat.mul_assoc 6] at hP
  omega

end TwoSizeCaching
