module

public import TwoSizeCaching.Comparison
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Signed count vectors in a binary network

At height `j` the bias is `2^j`. It doubles on addition and cancels in
differences, so both operations can use unsigned arithmetic.
-/

@[expose] public section

namespace TwoSizeCaching.Net

open Finset

variable {α : Type} {d j : ℕ} {S T : Set (α → Bool)}

abbrev Counts (α : Type) (d : ℕ) := Fin d → α → ℤ

def score (w : Fin d → ℕ) (u : Counts α d) (x : α) : ℤ :=
  ∑ i, u i x * (w i : ℤ)

def biased (j : ℕ) (u : Counts α d) (i : Fin d) (x : α) : ℕ :=
  (u i x + 2 ^ j).toNat

structure Ready (S : Set (α → Bool)) (j : ℕ) (u : Counts α d) : Prop where
  bound : ∀ i x, |u i x| ≤ 2 ^ j
  bits : ∀ i, Word S (j + 2) (biased j u i)

variable {u v : Counts α d}

lemma Ready.mono (h : Ready S j u) (hst : S ⊆ T) : Ready T j u :=
  ⟨h.bound, fun i => (h.bits i).mono hst⟩

lemma ready_const (S : Set (α → Bool)) (j : ℕ) (c : Fin d → ℤ)
    (h : ∀ i, |c i| ≤ 2 ^ j) : Ready S j (fun i _ => c i) :=
  ⟨fun i _ => h i, fun _ => word_const _ _ _⟩

lemma ready_zero (S : Set (α → Bool)) (j : ℕ) : Ready S j (0 : Counts α d) :=
  ready_const S j 0 (by intro i; simp)

lemma Ready.cast (h : Ready S j u) (i : Fin d) (x : α) :
    (biased j u i x : ℤ) = u i x + 2 ^ j := by
  have := abs_le.mp (h.bound i x)
  exact Int.toNat_of_nonneg (by omega)

lemma Ready.fits (h : Ready S j u) (i : Fin d) (x : α) : biased j u i x < 2 ^ (j + 2) := by
  have hb := abs_le.mp (h.bound i x)
  have hc := h.cast i x
  have hp : (0 : ℤ) < 2 ^ j := by positivity
  have : (biased j u i x : ℤ) < 2 ^ (j + 2) := by rw [pow_add]; norm_num; omega
  exact_mod_cast this

private lemma collect {ι : Type} (I : Finset ι) (n : ℕ) (P : ι → Set (α → Bool) → Prop)
    (mono : ∀ i {A B}, P i A → A ⊆ B → P i B)
    (step : ∀ i ∈ I, ∀ A, S ⊆ A → ∃ B, Build A n B ∧ P i B) :
    ∃ T, Build S (I.card * n) T ∧ ∀ i ∈ I, P i T := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨S, by simpa using Build.refl S, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨A, ha, hp⟩ := ih (fun k hk => step k (mem_insert_of_mem hk))
    obtain ⟨B, hb, hq⟩ := step i (mem_insert_self _ _) A ha.subset
    refine ⟨B, by rw [card_insert_of_notMem hi, Nat.succ_mul]; exact ha.trans hb, ?_⟩
    intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · exact hq
    · exact mono k (hp k hk) hb.subset

lemma add_counts (hu : Ready S j u) (hv : Ready S j v) :
    ∃ T, Build S (d * (10 * (j + 3))) T ∧ Ready T (j + 1) (u + v) := by
  let P (i : Fin d) (A : Set (α → Bool)) := Word A (j + 3) (biased (j + 1) (u + v) i)
  have step (i : Fin d) (_ : i ∈ univ) (A) (h : S ⊆ A) :
      ∃ B, Build A (10 * (j + 3)) B ∧ P i B := by
    obtain ⟨B, hb, hp⟩ := word_add (((hu.bits i).resize (hu.fits i) (j + 3)).mono h)
      (((hv.bits i).resize (hv.fits i) (j + 3)).mono h)
    have eq : biased (j + 1) (u + v) i = fun x => biased j u i x + biased j v i x := by
      funext x
      have := hu.cast i x
      have := hv.cast i x
      simp only [biased, Pi.add_apply, pow_succ] at *
      omega
    exact ⟨B, hb, by unfold P; rw [eq]; exact hp⟩
  obtain ⟨T, hT, h⟩ := collect univ _ P (fun _ _ _ hw h => hw.mono h) step
  refine ⟨T, by simpa using hT, ?_, fun i => h i (mem_univ i)⟩
  intro i x
  rw [Pi.add_apply, Pi.add_apply, pow_succ, mul_two]
  exact (abs_add_le _ _).trans (add_le_add (hu.bound i x) (hv.bound i x))

private lemma mux {f g b : α → Bool} (hb : Has S b) (hf : Has S f) (hg : Has S g) :
    ∃ T, Build S 3 T ∧ Has T (fun x => if b x then f x else g x) := by
  obtain ⟨_, h₁, hy⟩ := binary hb hf Bool.and
  obtain ⟨_, h₂, hn⟩ := binary (hb.mono h₁.subset) (hg.mono h₁.subset) (fun p q => !p && q)
  obtain ⟨_, h₃, hout⟩ := binary (hy.mono h₂.subset) hn Bool.or
  refine ⟨_, (h₁.trans h₂).trans h₃, ?_⟩
  convert hout using 1
  funext x
  cases b x <;> simp

def select (b : α → Bool) (u v : Counts α d) : Counts α d :=
  fun i x => if b x then u i x else v i x

lemma select_counts {b : α → Bool} (hb : Has S b) (hu : Ready S j u) (hv : Ready S j v) :
    ∃ T, Build S (d * ((j + 2) * 3)) T ∧ Ready T j (select b u v) := by
  let P (i : Fin d) (A : Set (α → Bool)) := Word A (j + 2) (biased j (select b u v) i)
  have step (i : Fin d) (_ : i ∈ univ) (A) (h : S ⊆ A) :
      ∃ B, Build A ((j + 2) * 3) B ∧ P i B := by
    let Q (k : ℕ) (B : Set (α → Bool)) := Has B (fun x => (biased j (select b u v) i x).testBit k)
    have bit (k) (hk : k ∈ range (j + 2)) (B) (h' : A ⊆ B) : ∃ C, Build B 3 C ∧ Q k C := by
      have hB := h.trans h'
      obtain ⟨C, hc, hm⟩ := mux (hb.mono hB) ((hu.bits i k (mem_range.mp hk)).mono hB)
        ((hv.bits i k (mem_range.mp hk)).mono hB)
      refine ⟨C, hc, ?_⟩
      unfold Q
      convert hm using 1
      funext x
      cases hx : b x <;> simp [biased, select, hx]
    obtain ⟨B, hB, hq⟩ := collect _ _ Q (fun _ _ _ hw h => hw.mono h) bit
    exact ⟨B, by simpa using hB, fun k hk => hq k (mem_range.mpr hk)⟩
  obtain ⟨T, hT, h⟩ := collect univ _ P (fun _ _ _ hw h => hw.mono h) step
  refine ⟨T, by simpa using hT, ?_, fun i => h i (mem_univ i)⟩
  intro i x
  unfold select
  split
  · exact hu.bound i x
  · exact hv.bound i x

lemma score_add (w : Fin d → ℕ) (x : α) :
    score w (u + v) x = score w u x + score w v x := by
  simp [score, add_mul, sum_add_distrib]

lemma score_zero (w : Fin d → ℕ) (x : α) : score w 0 x = 0 := by simp [score]

lemma score_select (w : Fin d → ℕ) (b : α → Bool) (x : α) :
    score w (select b u v) x = if b x then score w u x else score w v x := by
  cases h : b x <;> simp [score, select, h]

/-- The same gate budget works for all weights, thresholds and input signals. -/
def Comparisons (d K : ℕ) : Prop :=
  ∀ {α : Type} {S : Set (α → Bool)} {j : ℕ} {u v : Counts α d},
    Ready S j u → Ready S j v → ∀ (w : Fin d → ℕ) (t : ℤ),
    ∃ T, Build S (K * (j + 3) ^ 2) T ∧
      Has T (fun x => decide (score w u x - score w v x ≤ t))

theorem comparisons (d : ℕ) : ∃ K, Comparisons d K := by
  obtain ⟨K, hk⟩ := weighted_le d
  refine ⟨K, ?_⟩
  intro α S j u v hu hv w t
  obtain ⟨T, ht, h⟩ := hk (fun i => w i) t _ _ hu.bits hv.bits hu.fits hv.fits
  refine ⟨T, ht, ?_⟩
  convert h using 1
  funext x
  apply decide_eq_decide.mpr
  simp only [score, hu.cast, hv.cast, add_sub_add_right_eq_sub, sub_mul, sum_sub_distrib]

end TwoSizeCaching.Net
