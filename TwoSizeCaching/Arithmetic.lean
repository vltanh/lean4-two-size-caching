module

public import TwoSizeCaching.Network

/-! # Arithmetic on binary signals

Addition propagates a carry from the low bits. Comparison propagates the
result on the low bits until a more significant bit decides the order.
Multiplication by a constant uses shifts and conditional additions.
-/

@[expose] public section

namespace TwoSizeCaching.Net

variable {α : Type} {S : Set (α → Bool)} {w : ℕ} {f g : α → ℕ}

/-- Zero-extend or truncate a bounded word to the target width. -/
lemma Word.resize (hf : Word S w f) (hb : ∀ x, f x < 2 ^ w) (W : ℕ) :
    Word S W f := by
  intro i _
  rcases lt_or_ge i w with hi | hi
  · exact hf i hi
  · refine .inr ⟨false, funext fun x => ?_⟩
    exact Nat.testBit_lt_two_pow ((hb x).trans_le (Nat.pow_le_pow_right (by decide) hi))

private lemma tail_word (hf : Word S (w + 1) f) :
    Word S w (fun x => f x / 2) := by
  intro i hi
  simp only [Nat.testBit_div_two]
  exact hf _ (Nat.succ_lt_succ hi)

private lemma cons_word (hf : Word S w (fun x => f x / 2))
    (h : Has S (fun x => (f x).testBit 0)) : Word S (w + 1) f := by
  intro i hi
  cases i with
  | zero => exact h
  | succ i =>
    simp only [Nat.testBit_succ]
    exact hf _ (Nat.succ_lt_succ_iff.mp hi)

private def step (generate propagate : Bool → Bool → Bool) (u v c : Bool) :=
  generate u v || (propagate u v && c)

private lemma step_gate {u v c : α → Bool} (hu : Has S u) (hv : Has S v) (hc : Has S c)
    (generate propagate : Bool → Bool → Bool) :
    ∃ T, Build S 4 T ∧ Has T (fun x => step generate propagate (u x) (v x) (c x)) := by
  obtain ⟨_, h₁, hg⟩ := binary hu hv generate
  obtain ⟨_, h₂, hp⟩ := binary (hu.mono h₁.subset) (hv.mono h₁.subset) propagate
  obtain ⟨_, h₃, hq⟩ := binary hp (hc.mono (h₁.trans h₂).subset) Bool.and
  obtain ⟨_, h₄, hr⟩ := binary (hg.mono (h₂.trans h₃).subset) hq Bool.or
  exact ⟨_, ((h₁.trans h₂).trans h₃).trans h₄, hr⟩

private lemma adder (m n : ℕ) (c : Bool) :
    (m + n + c.toNat).testBit 0 = Bool.xor (Bool.xor (m.testBit 0) (n.testBit 0)) c ∧
    (m + n + c.toNat) / 2 = m / 2 + n / 2 +
      (step Bool.and Bool.xor (m.testBit 0) (n.testBit 0) c).toNat := by
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
    cases c <;> simp [Nat.testBit_zero, hm, hn, step] <;> omega

private lemma word_adc (hf : Word S w f) (hg : Word S w g) {c : α → Bool} (hc : Has S c) :
    ∃ T, Build S (10 * w) T ∧ Word T w (fun x => f x + g x + (c x).toNat) := by
  induction w generalizing S f g c with
  | zero => exact ⟨_, .refl _, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ w ih =>
    have hu := hf 0 (Nat.succ_pos _)
    have hv := hg 0 (Nat.succ_pos _)
    obtain ⟨_, h₁, hp⟩ := binary hu hv Bool.xor
    obtain ⟨_, h₂, hs⟩ := binary hp (hc.mono h₁.subset) Bool.xor
    have h := h₁.trans h₂
    obtain ⟨_, h₃, hk⟩ := step_gate (hu.mono h.subset) (hv.mono h.subset)
      (hc.mono h.subset) Bool.and Bool.xor
    have hb := h.trans h₃
    obtain ⟨_, h₄, ht⟩ := ih ((tail_word hf).mono hb.subset) ((tail_word hg).mono hb.subset) hk
    refine ⟨_, (hb.trans h₄).weaken (by omega), cons_word ?_ ?_⟩
    · simp only [(adder _ _ _).2]
      exact ht
    · simp only [(adder _ _ _).1]
      exact hs.mono (h₃.trans h₄).subset

/-- The low bits of a sum, with the carry out of the word discarded. -/
theorem word_add (hf : Word S w f) (hg : Word S w g) :
    ∃ T, Build S (10 * w) T ∧ Word T w (fun x => f x + g x) := by
  simpa only [Bool.toNat_false, Nat.add_zero] using word_adc hf hg (constant S false)

private lemma shift_word (hf : Word S w f) : Word S (w + 1) (fun x => f x * 2) := by
  apply cons_word
  · simpa only [Nat.mul_div_cancel _ (by decide : 0 < 2)] using hf
  · simp only [Nat.testBit_zero, Nat.mul_mod_left]
    exact constant _ _

/-- A constant multiplier on the low bits, independent of the length of the constant. -/
theorem word_mul (hf : Word S w f) (a : ℕ) :
    ∃ T, Build S (20 * w ^ 2) T ∧ Word T w (fun x => f x * a) := by
  induction w generalizing a with
  | zero => exact ⟨_, .refl _, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ w ih =>
    have hlow : Word S w f := fun i hi => hf i (by omega)
    obtain ⟨_, hb, hp⟩ := ih hlow (a / 2)
    have hbit : Word S (w + 1) (fun x => f x * (a % 2)) := by
      rcases Nat.mod_two_eq_zero_or_one a with h | h
      · simp only [h, Nat.mul_zero]
        exact word_const _ _ _
      · simpa only [h, Nat.mul_one] using hf
    obtain ⟨_, hc, hsum⟩ := word_add (shift_word hp) (hbit.mono hb.subset)
    refine ⟨_, (hb.trans hc).weaken ?_, ?_⟩
    · simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    · have eq : a / 2 * 2 + a % 2 = a := by omega
      simpa only [Nat.mul_assoc, ← Nat.mul_add, eq] using hsum

private def compareBit := step (fun u v => !u && v) (fun u v => u == v)

private lemma compare_step (m n : ℕ) (c : Bool) :
    decide (m < n ∨ m = n ∧ c = true) =
      decide (m / 2 < n / 2 ∨ m / 2 = n / 2 ∧
        compareBit (m.testBit 0) (n.testBit 0) c = true) := by
  apply decide_eq_decide.mpr
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
    cases c <;> simp [compareBit, step, Nat.testBit_zero, hm, hn] <;> omega

private lemma word_compare (hf : Word S w f) (hg : Word S w g)
    (bf : ∀ x, f x < 2 ^ w) (bg : ∀ x, g x < 2 ^ w) {c : α → Bool} (hc : Has S c) :
    ∃ T, Build S (10 * w) T ∧ Has T (fun x => decide (f x < g x ∨ f x = g x ∧ c x = true)) := by
  induction w generalizing S f g c with
  | zero =>
    refine ⟨_, .refl _, ?_⟩
    have hf' (x) : f x = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (bf x))
    have hg' (x) : g x = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (bg x))
    simpa [hf', hg'] using hc
  | succ w ih =>
    obtain ⟨_, hb, hd⟩ := step_gate (hf 0 (Nat.succ_pos _)) (hg 0 (Nat.succ_pos _)) hc
      (fun u v => !u && v) (fun u v => u == v)
    have half {k : ℕ} (h : k < 2 ^ (w + 1)) : k / 2 < 2 ^ w := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2), ← Nat.pow_succ]
      exact h
    obtain ⟨_, ht, h⟩ := ih ((tail_word hf).mono hb.subset) ((tail_word hg).mono hb.subset)
      (fun x => half (bf x)) (fun x => half (bg x)) hd
    refine ⟨_, (hb.trans ht).weaken (by omega), ?_⟩
    simp only [compare_step (f _) (g _) (c _)]
    exact h

/-- Unsigned comparison with ties accepted. -/
theorem word_le (hf : Word S w f) (hg : Word S w g)
    (bf : ∀ x, f x < 2 ^ w) (bg : ∀ x, g x < 2 ^ w) :
    ∃ T, Build S (10 * w) T ∧ Has T (fun x => decide (f x ≤ g x)) := by
  simpa only [and_true, ← le_iff_lt_or_eq] using word_compare hf hg bf bg (constant S true)

end TwoSizeCaching.Net
