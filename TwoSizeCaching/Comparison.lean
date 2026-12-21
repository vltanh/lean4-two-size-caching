module

public import TwoSizeCaching.Arithmetic
public import TwoSizeCaching.Compression
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed-dimensional comparisons on binary words

Compression preserves comparisons of differences of unsigned vectors.
Swapping the inputs of a coordinate whose compressed coefficient is
negative reduces the test to a comparison of unsigned sums.
-/

@[expose] public section

namespace TwoSizeCaching.Net

open Finset

variable {α : Type} {d w : ℕ} {S : Set (α → Bool)}

/-- Multiply by hardwired coefficients and accumulate, starting at a constant. -/
private lemma accumulate (I : Finset (Fin d)) (a : Fin d → ℕ) (c : ℕ)
    (f : Fin d → α → ℕ) (hf : ∀ i, Word S w (f i)) :
    ∃ T, Build S (I.card * (20 * w ^ 2 + 10 * w)) T ∧
      Word T w (fun x => (∑ i ∈ I, f i x * a i) + c) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨S, by simpa using Build.refl S, by simpa using word_const S w c⟩
  | @insert i I hi ih =>
    obtain ⟨T, hT, hacc⟩ := ih
    obtain ⟨U, hU, hprod⟩ := word_mul ((hf i).mono hT.subset) (a i)
    obtain ⟨V, hV, hsum⟩ := word_add hprod (hacc.mono hU.subset)
    refine ⟨V, ?_, ?_⟩
    · rw [card_insert_of_notMem hi, Nat.succ_mul]
      exact hT.trans (hU.trans hV)
    · simp only [sum_insert hi, Nat.add_assoc]
      exact hsum

private def orient (a : Fin d → ℤ) (u v : Fin d → α → ℕ) (i : Fin d) : α → ℕ :=
  if 0 ≤ a i then u i else v i

private def side (a : Fin d → ℤ) (c : ℕ) (u v : Fin d → α → ℕ) (x : α) : ℕ :=
  (∑ i, orient a u v i x * (a i).natAbs) + c

private lemma sides_iff (a : Fin d → ℤ) (s : ℤ) (u v : Fin d → α → ℕ) (x : α) :
    (∑ i, ((u i x : ℤ) - v i x) * a i) ≤ s ↔
      side a (-s).toNat u v x ≤ side a s.toNat v u x := by
  have h (i : Fin d) : ((u i x : ℤ) - v i x) * a i =
      (orient a u v i x : ℤ) * |a i| - orient a v u i x * |a i| := by
    by_cases hi : 0 ≤ a i
    · simp [orient, hi, abs_of_nonneg hi, sub_mul]
    · simp only [orient, ite_eq_right hi, abs_of_neg (lt_of_not_ge hi)]
      ring
  simp only [h, sum_sub_distrib, side]
  rw [← Int.ofNat_le]
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Int.natCast_natAbs]
  omega

private lemma side_word (a : Fin d → ℤ) (c W : ℕ) (u v : Fin d → α → ℕ)
    (hu : ∀ i, Word S w (u i)) (hv : ∀ i, Word S w (v i))
    (bu : ∀ i x, u i x < 2 ^ w) (bv : ∀ i x, v i x < 2 ^ w) :
    ∃ T, Build S (d * (20 * W ^ 2 + 10 * W)) T ∧ Word T W (side a c u v) := by
  have hw (i : Fin d) : Word S W (orient a u v i) := by
    unfold orient
    split
    · exact (hu i).resize (bu i) W
    · exact (hv i).resize (bv i) W
  have h := accumulate univ (fun i => (a i).natAbs) c (orient a u v) hw
  rw [card_univ, Fintype.card_fin] at h
  exact h

private lemma side_bound {M c : ℕ} {a : Fin d → ℤ} (ha : ∀ i, (a i).natAbs ≤ M)
    (hc : c ≤ M) {u v : Fin d → α → ℕ} (bu : ∀ i x, u i x < 2 ^ w)
    (bv : ∀ i x, v i x < 2 ^ w) (x : α) :
    side a c u v x ≤ (d + 1) * (2 ^ w * M) := by
  have hb (i : Fin d) (_ : i ∈ univ) : orient a u v i x * (a i).natAbs ≤ 2 ^ w * M := by
    refine Nat.mul_le_mul ?_ (ha i)
    unfold orient
    split
    · exact (bu i x).le
    · exact (bv i x).le
  rw [side, Nat.succ_mul]
  apply Nat.add_le_add
  · simpa using sum_le_card_nsmul univ _ _ hb
  · exact hc.trans (Nat.le_mul_of_pos_left M (by positivity))

private def scale (d A B : ℕ) := (d + 1) + (1 + (A + 1) * B)

/-- A coefficient bound polynomial in the radius gives a word length linear in
the input width, with the dimension and the polynomial fixed. -/
private lemma fits (d w A B : ℕ) :
    (d + 1) * (2 ^ w * (A * 2 ^ w) ^ B) < 2 ^ (scale d A B * (w + 1)) := by
  calc
    _ < 2 ^ (d + 1) * (2 ^ w * (2 ^ A * 2 ^ w) ^ B) := by
      apply Nat.mul_lt_mul_of_lt_of_le Nat.lt_two_pow_self _ (by positivity)
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le) _)
    _ = 2 ^ ((d + 1) + (w + (A + w) * B)) := by
      rw [← Nat.pow_add, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right Nat.zero_lt_two
      unfold scale
      rw [Nat.add_mul (d + 1), Nat.add_mul 1, Nat.one_mul, Nat.mul_right_comm (A + 1)]
      have h : A + w ≤ (A + 1) * (w + 1) := by rw [Nat.succ_mul, Nat.mul_succ]; omega
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega))
        (Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ h))

private lemma comparison_cost (d b w : ℕ) :
    let W := b * (w + 1)
    let C := d * (20 * W ^ 2 + 10 * W)
    C + C + 10 * W ≤ ((60 * d + 10) * b ^ 2) * (w + 1) ^ 2 := by
  intro W C
  have h : 10 * W ≤ 10 * W ^ 2 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) W)
  have hC := Nat.mul_le_mul_left d (Nat.add_le_add_left h (20 * W ^ 2))
  calc
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add hC hC) h
    _ = _ := by unfold W; ring

/-- **Theorem 6** (`thm:upper`), weighted comparison. The gate cost depends
quadratically on the word length and is uniform over all integer weights
and thresholds in fixed dimension. -/
theorem weighted_le (d : ℕ) :
    ∃ K : ℕ, ∀ {α : Type} {S : Set (α → Bool)} {w : ℕ}
      (a : Fin d → ℤ) (t : ℤ) (u v : Fin d → α → ℕ),
      (∀ i, Word S w (u i)) → (∀ i, Word S w (v i)) →
      (∀ i x, u i x < 2 ^ w) → (∀ i x, v i x < 2 ^ w) →
      ∃ T, Build S (K * (w + 1) ^ 2) T ∧
        Has T (fun x => decide ((∑ i, ((u i x : ℤ) - v i x) * a i) ≤ t)) := by
  let A := 2 * (d + 3)
  let B := 3 ^ (d + 2)
  let b := scale d A B
  refine ⟨(60 * d + 10) * b ^ 2, ?_⟩
  intro α S w a t u v hu hv bu bv
  let W := b * (w + 1)
  let M := (A * 2 ^ w) ^ B
  obtain ⟨y, s, hy, hs, hcmp⟩ := compress_threshold (↑(2 ^ w : ℕ)) (by positivity) a t
  have hm : (M : ℤ) = (2 * ((d : ℤ) + 3) * ↑(2 ^ w : ℕ)) ^ (3 ^ (d + 2) : ℕ) := by
    simp [M, A, B]
  rw [← hm] at hy hs
  obtain ⟨hneg, hpos⟩ := abs_le.mp hs
  have hy' (i) : (y i).natAbs ≤ M := by
    rw [← Int.ofNat_le, Int.natCast_natAbs]
    exact hy i
  obtain ⟨T, hT, hl⟩ := side_word y (-s).toNat W u v hu hv bu bv
  obtain ⟨U, hU, hr⟩ := side_word y s.toNat W v u (fun i => (hv i).mono hT.subset)
    (fun i => (hu i).mono hT.subset) bv bu
  have hM : (d + 1) * (2 ^ w * M) < 2 ^ W := fits d w A B
  obtain ⟨V, hV, hle⟩ := word_le (hl.mono hU.subset) hr
    (fun x => lt_of_le_of_lt (side_bound hy' (Int.toNat_le.mpr (by omega)) bu bv x) hM)
    (fun x => lt_of_le_of_lt (side_bound hy' (Int.toNat_le.mpr (by omega)) bv bu x) hM)
  refine ⟨V, ((hT.trans hU).trans hV).weaken (comparison_cost d b w), ?_⟩
  have heq (x : α) :
      decide ((∑ i, ((u i x : ℤ) - v i x) * a i) ≤ t) =
      decide (side y (-s).toNat u v x ≤ side y s.toNat v u x) := by
    have bound (i) : |(u i x : ℤ) - v i x| ≤ ↑(2 ^ w : ℕ) := by
      have hux := bu i x
      have hvx := bv i x
      exact abs_le.mpr (by omega)
    exact decide_eq_decide.mpr ((hcmp (fun i => (u i x : ℤ) - v i x) bound).1.trans
      (sides_iff y s u v x))
  simpa only [heq] using hle

end TwoSizeCaching.Net
