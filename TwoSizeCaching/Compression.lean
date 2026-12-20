module

public import TwoSizeCaching.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sign compression by eliminating coordinates

For a nonnegative first weight, take the largest threshold at or below it
among the comparisons with positive first coefficient. The order of any
two thresholds depends on a comparison in one lower dimension. Compress
the remaining coordinates recursively and place the first weight at the
chosen threshold, or just above it when the original comparison was strict.
-/

@[expose] public section

namespace TwoSizeCaching

open Finset

variable {n : ℕ}

private def dot (u w : Fin n → ℤ) : ℤ := ∑ i, u i * w i

private def Agree (p q : ℤ) : Prop := (0 ≤ p ↔ 0 ≤ q) ∧ (p ≤ 0 ↔ q ≤ 0)

private def bound (n : ℕ) (B : ℤ) : ℤ :=
  (2 * ((n : ℤ) + 2) * B) ^ (3 ^ (n + 1) : ℕ)

private lemma mul_abs (a b : ℤ) : |a * b| = |a| * |b| := by
  rw [← Int.natCast_natAbs, Int.natAbs_mul, Nat.cast_mul, Int.natCast_natAbs, Int.natCast_natAbs]

private lemma dot_neg (u w : Fin n → ℤ) : dot (fun i => -u i) w = -dot u w := by
  simp [dot, sum_neg_distrib]

private lemma dot_scale (u w : Fin n → ℤ) (a : ℤ) :
    dot u (fun i => a * w i) = a * dot u w := by
  unfold dot
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

private lemma dot_elim (u v w : Fin n → ℤ) (a b : ℤ) :
    dot (fun i => a * v i - b * u i) w = a * dot v w - b * dot u w := by
  unfold dot
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

private lemma dot_bound {u w : Fin n → ℤ} {B K : ℤ} (hB : 0 ≤ B)
    (hu : ∀ i, |u i| ≤ B) (hw : ∀ i, |w i| ≤ K) :
    |dot u w| ≤ n * (B * K) := by
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  have hprod (i : Fin n) (_ : i ∈ univ) : |u i * w i| ≤ B * K := by
    rw [mul_abs]
    exact mul_le_mul (hu i) (hw i) (abs_nonneg _) hB
  simpa [nsmul_eq_mul] using sum_le_card_nsmul univ _ _ hprod

private lemma pivot {B x : ℤ} (hB : 0 < B) (hx : 0 ≤ x) (w : Fin n → ℤ) :
    ∃ (a : ℤ) (u : Fin n → ℤ), 0 < a ∧ a ≤ B ∧ (∀ i, |u i| ≤ B) ∧
      0 ≤ a * x + dot u w ∧
      ∀ (b : ℤ) (v : Fin n → ℤ), 0 < b → b ≤ B → (∀ i, |v i| ≤ B) →
        0 ≤ b * x + dot v w → b * dot u w ≤ a * dot v w := by
  classical
  let T := Set.Icc (1 : ℤ) B × (Fin n → Set.Icc (-B) B)
  let z (t : T) : Fin n → ℤ := fun i => (t.2 i).val
  let slack (t : T) := t.1.val * x + dot (z t) w
  let ratio (t : T) := (dot (z t) w : ℚ) / t.1.val
  let S : Finset T := univ.filter fun t => 0 ≤ slack t
  have hS : S.Nonempty := by
    refine ⟨(⟨1, le_rfl, hB⟩, fun _ => ⟨0, by omega, hB.le⟩), ?_⟩
    simpa [S, slack, z, dot] using hx
  obtain ⟨t, ht, hmin⟩ := S.exists_min_image ratio hS
  have ha : 0 < t.1.val := t.1.property.1
  refine ⟨t.1.val, z t, ha, t.1.property.2, fun i => abs_le.mpr (t.2 i).property,
    (mem_filter.mp ht).2, ?_⟩
  intro b v hb hbB hv hp
  let t' : T := (⟨b, hb, hbB⟩, fun i => ⟨v i, abs_le.mp (hv i)⟩)
  have hr : (dot (z t) w : ℚ) / t.1.val ≤ (dot v w : ℚ) / b :=
    hmin t' (mem_filter.mpr ⟨mem_univ _, hp⟩)
  have h := (div_le_div_iff₀ (Int.cast_pos.mpr ha) (Int.cast_pos.mpr hb)).mp hr
  rw [mul_comm b, mul_comm t.1.val]
  exact_mod_cast h

/-- The perturbation is strictly smaller than any nonzero scaled integer. -/
private lemma lift_sign {B a b s t r r' : ℤ} (ha : 0 < a) (hb : 0 ≤ b)
    (hbB : b ≤ B) (hs : 0 ≤ s) (hmin : 0 ≤ t → 0 ≤ r)
    (heq : a * t = r + b * s) (h : Agree r r') :
    Agree t ((B + 1) * r' + b * (if s = 0 then 0 else 1)) := by
  unfold Agree at *
  have hB : 0 < B + 1 := by omega
  rcases lt_trichotomy r 0 with hr | hr | hr
  · have ht : t < 0 := lt_of_not_ge (fun h => hr.not_ge (hmin h))
    have hneg := mul_le_mul_of_nonneg_left (show r' ≤ -1 by omega) hB.le
    rw [mul_neg_one] at hneg
    split <;> simp only [mul_zero, mul_one] <;> omega
  · have hr' : r' = 0 := by omega
    rw [hr, zero_add] at heq
    rw [hr', mul_zero, zero_add]
    split
    · rename_i hzero
      rw [hzero, mul_zero] at heq
      rw [mul_zero]
      have := (mul_eq_zero.mp heq).resolve_left ha.ne'
      omega
    · rename_i hpos
      rw [mul_one]
      rcases eq_or_lt_of_le hb with hb0 | hbpos
      · rw [← hb0, zero_mul] at heq
        have := (mul_eq_zero.mp heq).resolve_left ha.ne'
        omega
      · have ht := pos_of_mul_pos_right (heq.symm ▸ mul_pos hbpos (show 0 < s by omega) :
            0 < a * t) ha.le
        omega
  · have hpos := mul_pos hB (show 0 < r' by omega)
    have ht : 0 < t := pos_of_mul_pos_right (by
      rw [heq]
      exact add_pos_of_pos_of_nonneg hr (mul_nonneg hb hs)) ha.le
    split <;> simp only [mul_zero, mul_one] <;> omega

private lemma grow (n : ℕ) {B : ℤ} (hB : 0 < B) :
    (B + 1) * ((n : ℤ) + 1) * (B * bound n (2 * B * B)) + 1 ≤ bound (n + 1) B := by
  let H := 2 * ((n : ℤ) + 3) * B
  have hH : 2 * B ≤ H := by unfold H; nlinarith
  have hH1 : 1 ≤ H := by omega
  have h₁ : (B + 1) * ((n : ℤ) + 1) ≤ H := by unfold H; nlinarith
  have h₂ : 2 * ((n : ℤ) + 2) * (2 * B * B) ≤ H ^ 2 := by
    rw [show 2 * ((n : ℤ) + 2) * (2 * B * B) = (2 * ((n : ℤ) + 2) * B) * (2 * B) by ring,
      pow_two]
    exact mul_le_mul (by unfold H; nlinarith) hH (by omega) (by omega)
  have h₃ : (B + 1) * ((n : ℤ) + 1) * B + 1 ≤ H ^ 2 := by
    calc
      _ ≤ H * B + H := add_le_add (mul_le_mul_of_nonneg_right h₁ hB.le) hH1
      _ = H * (B + 1) := by ring
      _ ≤ H ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hk : 1 ≤ bound n (2 * B * B) := by
    unfold bound
    exact one_le_pow₀ (show 0 < 2 * ((n : ℤ) + 2) * (2 * B * B) by positivity)
  calc
    _ ≤ ((B + 1) * ((n : ℤ) + 1) * B + 1) * bound n (2 * B * B) := by
      rw [add_mul _ 1 (bound n _), one_mul, mul_assoc _ B (bound n _)]
      exact add_le_add_right hk _
    _ ≤ H ^ 2 * (H ^ 2) ^ (3 ^ (n + 1) : ℕ) :=
      mul_le_mul h₃ (pow_le_pow_left₀ (by positivity) h₂ _) (by omega) (sq_nonneg _)
    _ = H ^ (2 + 2 * 3 ^ (n + 1) : ℕ) := by rw [pow_add H, pow_mul H]
    _ ≤ H ^ (3 ^ (n + 1 + 1) : ℕ) := by
      apply pow_le_pow_right₀ hH1
      have : 3 ≤ 3 ^ (n + 1) := by
        rw [pow_succ]
        have h : 0 < 3 ^ n := by positivity
        omega
      rw [pow_succ 3 (n + 1)]
      omega
    _ = bound (n + 1) B := by
      unfold H bound
      push_cast
      ring

private def Preserves (B : ℤ) (w y : Fin n → ℤ) : Prop :=
  ∀ v : Fin n → ℤ, (∀ i, |v i| ≤ B) → Agree (dot v w) (dot v y)

private def Lift (B x : ℤ) (w : Fin n → ℤ) : Prop :=
  ∃ (x' : ℤ) (y' : Fin n → ℤ), |x'| ≤ bound (n + 1) B ∧
    (∀ i, |y' i| ≤ bound (n + 1) B) ∧
    ∀ (b : ℤ) (v : Fin n → ℤ), |b| ≤ B → (∀ i, |v i| ≤ B) →
      Agree (b * x + dot v w) (b * x' + dot v y')

private lemma reduced {B a b : ℤ} {u v w y : Fin n → ℤ}
    (ha : 0 < a) (haB : a ≤ B) (hu : ∀ i, |u i| ≤ B)
    (hb : 0 ≤ b) (hbB : b ≤ B) (hv : ∀ i, |v i| ≤ B)
    (hcomp : Preserves (2 * B * B) w y) :
    Agree (a * dot v w - b * dot u w) (a * dot v y - b * dot u y) := by
  rw [← dot_elim, ← dot_elim]
  apply hcomp
  intro i
  have hB : 0 ≤ B := by omega
  refine le_trans (abs_sub _ _) ?_
  rw [mul_abs, mul_abs, abs_of_pos ha, abs_of_nonneg hb]
  calc
    _ ≤ B * B + B * B := add_le_add (mul_le_mul haB (hv i) (abs_nonneg _) hB)
      (mul_le_mul hbB (hu i) (abs_nonneg _) hB)
    _ = _ := by ring

private lemma lift_pos {B x : ℤ} {w y : Fin n → ℤ} (hB : 0 < B) (hx : 0 ≤ x)
    (hy : ∀ i, |y i| ≤ bound n (2 * B * B)) (hcomp : Preserves (2 * B * B) w y) :
    Lift B x w := by
  obtain ⟨a, u, ha, haB, hu, hs, hmin⟩ := pivot hB hx w
  let δ : ℤ := if a * x + dot u w = 0 then 0 else 1
  let x' := -(B + 1) * dot u y + δ
  let y' := fun i => ((B + 1) * a) * y i
  have hK : 0 ≤ bound n (2 * B * B) := by unfold bound; positivity
  refine ⟨x', y', ?_, ?_, ?_⟩
  · unfold x'
    refine le_trans (abs_add_le _ _) (le_trans ?_ (grow n hB))
    rw [mul_abs, abs_neg, abs_of_pos (show 0 < B + 1 by omega)]
    refine add_le_add ?_ (by unfold δ; split <;> norm_num)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by omega)
    exact le_trans (dot_bound hB.le hu hy)
      (mul_le_mul_of_nonneg_right (by omega) (mul_nonneg hB.le hK))
  · intro i
    unfold y'
    rw [mul_abs, mul_abs, abs_of_pos ha, abs_of_pos (show 0 < B + 1 by omega), mul_assoc]
    have hprod := mul_le_mul haB (hy i) (abs_nonneg _) hB.le
    apply le_trans _ (grow n hB)
    refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans hprod ?_) (by omega)
    exact le_mul_of_one_le_left (mul_nonneg hB.le hK) (by omega)
  · have nonneg (b : ℤ) (v : Fin n → ℤ) (hb : 0 ≤ b) (hbB : b ≤ B) (hv : ∀ i, |v i| ≤ B) :
        Agree (b * x + dot v w) (b * x' + dot v y') := by
      have hmin' (ht : 0 ≤ b * x + dot v w) : 0 ≤ a * dot v w - b * dot u w := by
        rcases eq_or_lt_of_le hb with h | h
        · subst b
          simp only [zero_mul, zero_add, sub_zero] at ht ⊢
          exact mul_nonneg ha.le ht
        · exact sub_nonneg.mpr (hmin b v h hbB hv ht)
      have hr := reduced ha haB hu hb hbB hv hcomp
      have heq : a * (b * x + dot v w) = (a * dot v w - b * dot u w) + b * (a * x + dot u w) :=
        by ring
      have hn := lift_sign ha hb hbB hs hmin' heq hr
      unfold x' y'
      rw [dot_scale, show b * (-(B + 1) * dot u y + δ) + (B + 1) * a * dot v y =
        (B + 1) * (a * dot v y - b * dot u y) + b * δ by ring]
      exact hn
    intro b v hb hv
    obtain ⟨hlo, hhi⟩ := abs_le.mp hb
    rcases le_total 0 b with hb' | hb'
    · exact nonneg b v hb' hhi hv
    · have h := nonneg (-b) (fun i => -v i) (by omega) (by omega)
        (fun i => by rw [abs_neg]; exact hv i)
      rw [dot_neg, dot_neg, neg_mul, neg_mul] at h
      unfold Agree at *
      omega

private lemma lift_any {B x : ℤ} {w y : Fin n → ℤ} (hB : 0 < B)
    (hy : ∀ i, |y i| ≤ bound n (2 * B * B)) (hcomp : Preserves (2 * B * B) w y) :
    Lift B x w := by
  rcases le_total 0 x with hx | hx
  · exact lift_pos hB hx hy hcomp
  · obtain ⟨x', y', hx', hy', h⟩ := lift_pos hB (neg_nonneg.mpr hx) hy hcomp
    refine ⟨-x', y', by rwa [abs_neg], hy', ?_⟩
    intro b v hb hv
    have := h (-b) v (by rwa [abs_neg]) hv
    simpa [mul_neg] using this

private lemma compress_aux (B : ℤ) (hB : 0 < B) (w : Fin n → ℤ) :
    ∃ y : Fin n → ℤ, (∀ i, |y i| ≤ bound n B) ∧ Preserves B w y := by
  induction n generalizing B with
  | zero =>
    refine ⟨w, fun i => Fin.elim0 i, ?_⟩
    intro v _
    exact ⟨Iff.rfl, Iff.rfl⟩
  | succ n ih =>
    obtain ⟨y, hy, hcomp⟩ := ih (2 * B * B) (by positivity) (fun i => w i.succ)
    obtain ⟨x', y', hx', hy', h⟩ := lift_any (x := w 0) hB hy hcomp
    refine ⟨Fin.cons x' y', ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hx'
      | succ i => simpa using hy' i
    · intro v hv
      unfold dot
      simp only [Fin.sum_univ_succ (n := n), Fin.cons_zero, Fin.cons_succ]
      exact h (v 0) (fun i => v i.succ) (hv 0) (fun i => hv i.succ)

/-- **Theorem 6** (`thm:upper`), sign compression. The dimension-dependent
exponent yields logarithmic bit length in the comparison radius. -/
theorem compress (B : ℤ) (hB : 0 < B) (w : Fin n → ℤ) :
    ∃ y : Fin n → ℤ, (∀ i, |y i| ≤ (2 * ((n : ℤ) + 2) * B) ^ (3 ^ (n + 1) : ℕ)) ∧
      ∀ z : Fin n → ℤ, (∀ i, |z i| ≤ B) →
        ((0 ≤ ∑ i, z i * w i) ↔ 0 ≤ ∑ i, z i * y i) ∧
        ((∑ i, z i * w i) ≤ 0 ↔ (∑ i, z i * y i) ≤ 0) :=
  compress_aux B hB w

/-- **Theorem 6** (`thm:upper`), comparing candidate peaks. The same compressed
weights preserve every weak comparison at a given level, including ties. -/
theorem compress_compare (h : ℤ) (hh : 0 < h) (w : Fin n → ℤ) :
    ∃ y : Fin n → ℤ, (∀ i, |y i| ≤ (2 * ((n : ℤ) + 2) * (2 * h)) ^ (3 ^ (n + 1) : ℕ)) ∧
      ∀ u v : Fin n → ℤ, (∀ i, |u i| ≤ h) → (∀ i, |v i| ≤ h) →
        ((∑ i, u i * w i) ≤ ∑ i, v i * w i ↔ (∑ i, u i * y i) ≤ ∑ i, v i * y i) := by
  obtain ⟨y, hy, hs⟩ := compress (2 * h) (by omega) w
  refine ⟨y, hy, ?_⟩
  intro u v hu hv
  have hz (i : Fin n) : |u i - v i| ≤ 2 * h :=
    le_trans (abs_sub _ _) (by rw [two_mul]; exact add_le_add (hu i) (hv i))
  simpa only [sub_mul, sum_sub_distrib, sub_nonpos] using (hs (fun i => u i - v i) hz).2

/-- **Theorem 6** (`thm:upper`), comparing a root value against a threshold.
The threshold coefficient uses multiplier `-1`, so the load and savings
directions of the comparison both include equality. -/
theorem compress_threshold (h : ℤ) (hh : 0 < h) (w : Fin n → ℤ) (t : ℤ) :
    ∃ (y : Fin n → ℤ) (s : ℤ),
      (∀ i, |y i| ≤ (2 * ((n : ℤ) + 3) * h) ^ (3 ^ (n + 2) : ℕ)) ∧
      |s| ≤ (2 * ((n : ℤ) + 3) * h) ^ (3 ^ (n + 2) : ℕ) ∧
      ∀ v : Fin n → ℤ, (∀ i, |v i| ≤ h) →
        ((∑ i, v i * w i) ≤ t ↔ (∑ i, v i * y i) ≤ s) ∧
        (t ≤ ∑ i, v i * w i ↔ s ≤ ∑ i, v i * y i) := by
  let wt : Fin (n + 1) → ℤ := Fin.cons t w
  obtain ⟨y, hy, hs⟩ := compress h hh wt
  rw [show ((↑(n + 1) : ℤ) + 2) = (n : ℤ) + 3 by omega] at hy
  refine ⟨fun i => y i.succ, y 0, fun i => hy i.succ, hy 0, ?_⟩
  intro v hv
  let z : Fin (n + 1) → ℤ := Fin.cons (-1) v
  have hz (i : Fin (n + 1)) : |z i| ≤ h := by
    cases i using Fin.cases with
    | zero => simpa [z, abs_of_pos (show (0 : ℤ) < 1 by decide)] using (show 1 ≤ h by omega)
    | succ i => simpa [z] using hv i
  have hp := hs z hz
  simp only [Fin.sum_univ_succ (n := n), wt, z, Fin.cons_zero, Fin.cons_succ, neg_one_mul] at hp
  dsimp only
  omega

end TwoSizeCaching
