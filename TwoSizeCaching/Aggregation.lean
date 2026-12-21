module

public import TwoSizeCaching.Counts
public import TwoSizeCaching.Steps
public import TwoSizeCaching.Circuit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Balanced trees of signed changes

Each node stores a sum vector and a vector attaining the largest prefix
weight. At a tie the node takes the prefix from its left child. Unused
leaf positions contribute the empty list with zero sum and peak.
-/

@[expose] public section

namespace TwoSizeCaching.Net

variable {α : Type} {d j K : ℕ} {S : Set (α → Bool)}

private def unit (e : Step α d) (i : Fin d) : ℤ :=
  if i = e.tag then (if e.positive then 1 else -1) else 0

private def effect (e : Step α d) : Counts α d :=
  select e.bit (fun i _ => unit e i) 0

private lemma leaf (w : Fin d → ℕ) (e : Step α d) (he : Has S e.bit) :
    ∃ T, Build S (d * (2 * 3)) T ∧ ∃ u v : Counts α d,
      Ready T 0 u ∧ Ready T 0 v ∧
      ∀ x, (score w u x, score w v x) = (LoadTree.leaf (e.value w x)).summary := by
  have h := ready_const S 0 (unit e) (by
    intro i
    simp only [unit, pow_zero]
    split_ifs <;> norm_num)
  obtain ⟨T, ht, hu⟩ := select_counts he h (ready_zero S 0)
  have eq (x : α) : score w (effect e) x = e.value w x := by
    rw [effect, score_select, score_zero]
    simp [score, unit, Step.value, ite_mul]
  refine ⟨T, ht, effect e, if e.positive then effect e else 0, hu, ?_, ?_⟩
  · split
    · exact hu
    · exact ready_zero _ _
  · intro x
    cases hp : e.positive <;> cases hb : e.bit x <;>
      simp [hp, eq, score_zero, LoadTree.summary, Step.value, hb]

private def factor (d K : ℕ) : ℕ := 100 * d + 16 * K

private lemma node_cost (d K j : ℕ) :
    let a := d * (10 * (j + 3))
    a + a + a + K * (j + 1 + 3) ^ 2 + d * ((j + 1 + 2) * 3) ≤
      factor d K * (j + 1 + 1) ^ 2 := by
  dsimp [factor]
  ring_nf
  omega

/-- For left summary `(a,b)` and right summary `(c,e)`, the candidate peaks
are `b` and `a + e`. Adding a zero vector to `b` gives it the parent bias. -/
private lemma merge (hk : Comparisons d K) (w : Fin d → ℕ)
    {a b c e : Counts α d} (ha : Ready S j a) (hb : Ready S j b)
    (hc : Ready S j c) (he : Ready S j e) :
    ∃ T, Build S (factor d K * (j + 1 + 1) ^ 2) T ∧ ∃ u v : Counts α d,
      Ready T (j + 1) u ∧ Ready T (j + 1) v ∧
      ∀ x, (score w u x, score w v x) =
        combine (score w a x, score w b x) (score w c x, score w e x) := by
  obtain ⟨_, h₁, hs⟩ := add_counts ha hc
  obtain ⟨_, h₂, hl⟩ := add_counts (hb.mono h₁.subset) (ready_zero _ _)
  have h := h₁.trans h₂
  obtain ⟨_, h₃, hr⟩ := add_counts (ha.mono h.subset) (he.mono h.subset)
  obtain ⟨_, h₄, hcmp⟩ := hk hr (hl.mono h₃.subset) w 0
  obtain ⟨_, h₅, hp⟩ := select_counts hcmp (hl.mono (h₃.trans h₄).subset) (hr.mono h₄.subset)
  refine ⟨_, (((h.trans h₃).trans h₄).trans h₅).weaken (node_cost d K j), _, _,
    hs.mono (((h₂.trans h₃).trans h₄).trans h₅).subset, hp, ?_⟩
  intro x
  simp only [score_select, score_add, add_zero, decide_eq_true_eq,
    sub_nonpos, combine, max_def]
  split_ifs <;> simp <;> omega

private structure Summary (S : Set (α → Bool)) (j : ℕ) (w : Fin d → ℕ)
    (es : List (Step α d)) (t : α → LoadTree) (u v : Counts α d) : Prop where
  entries : ∀ x, (t x).entries = es.map (Step.value w x)
  total : Ready S j u
  peak : Ready S j v
  values : ∀ x, (score w u x, score w v x) = (t x).summary

private theorem tree (hk : Comparisons d K) (w : Fin d → ℕ) (es : List (Step α d))
    (hlen : es.length ≤ 2 ^ j) (hin : ∀ e ∈ es, Has S e.bit) :
    ∃ T, Build S (factor d K * levels j) T ∧
      ∃ t u v, Summary T j w es t u v := by
  induction j generalizing S es with
  | zero =>
    have hz : levels 0 = 1 := by decide
    rw [hz, mul_one]
    cases es with
    | nil =>
      exact ⟨S, (Build.refl S).weaken (Nat.zero_le _), fun _ => .empty, 0, 0,
        fun _ => rfl, ready_zero _ _, ready_zero _ _,
        fun x => by simp [score_zero, LoadTree.summary]⟩
    | cons e es =>
      have : es = [] := by simpa using hlen
      subst es
      obtain ⟨_, h, u, v, hu, hv, hval⟩ := leaf w e (hin e (by simp))
      refine ⟨_, h.weaken ?_, fun x => .leaf (e.value w x), u, v, fun _ => rfl, hu, hv, hval⟩
      unfold factor
      omega
  | succ j ih =>
    rw [pow_succ] at hlen
    obtain ⟨_, hl, l, _, _, sl⟩ := ih (es.take (2 ^ j)) (by simp)
      (fun e he => hin e (List.mem_of_mem_take he))
    obtain ⟨_, hr, r, _, _, sr⟩ := ih (es.drop (2 ^ j)) (by rw [List.length_drop]; omega)
      (fun e he => (hin e (List.mem_of_mem_drop he)).mono hl.subset)
    obtain ⟨_, hm, u, v, hu, hv, hval⟩ := merge hk w (sl.total.mono hr.subset)
      (sl.peak.mono hr.subset) sr.total sr.peak
    refine ⟨_, ?_, fun x => .node (l x) (r x), u, v, ?_, hu, hv, ?_⟩
    · rw [levels_succ, mul_add, mul_add]
      exact (hl.trans hr).trans hm
    · intro x
      rw [LoadTree.entries, sl.entries, sr.entries, ← List.map_append, List.take_append_drop]
    · intro x
      rw [hval, sl.values, sr.values, LoadTree.summary]

private lemma root_cost (d K j : ℕ) :
    let a := factor d K * levels j
    let b := K * (j + 3) ^ 2
    a + a + b + b + 1 ≤ ((2 * factor d K + 18 * K + 1) * 12) * 2 ^ j := by
  dsimp only
  have top : (j + 1) ^ 2 ≤ levels j := by
    cases j with
    | zero => decide
    | succ j => rw [levels_succ]; omega
  have hb : K * (j + 3) ^ 2 ≤ 9 * K * levels j := by
    rw [mul_comm 9 K, mul_assoc]
    apply Nat.mul_le_mul_left
    exact le_trans (by ring_nf; omega : (j + 3) ^ 2 ≤ 9 * (j + 1) ^ 2) (Nat.mul_le_mul_left 9 top)
  have h₁ : 1 ≤ levels j := le_trans (by ring_nf; omega) top
  rw [mul_assoc]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (show levels j ≤ 12 * 2 ^ j from level_bound j))
  rw [add_mul, add_mul, one_mul, mul_assoc 2, mul_assoc 18]
  rw [mul_assoc 9] at hb
  omega

/-- **Theorem 6** (`thm:upper`). Construct the load and savings trees on the
same input bits, with one output bit testing both root inequalities. -/
theorem tests (d : ℕ) :
    ∃ M : ℕ, ∀ {α : Type} {S : Set (α → Bool)} {j : ℕ}
      (w c : Fin d → ℕ) (cap target : ℤ) (ls ss : List (Step α d)),
      ls.length ≤ 2 ^ j → ss.length ≤ 2 ^ j → (∀ e ∈ ls ++ ss, Has S e.bit) →
      ∃ T, Build S (M * 2 ^ j) T ∧ ∃ (l r : α → LoadTree) (f : α → Bool),
        Has T f ∧ ∀ x, (l x).entries = ls.map (Step.value w x) ∧
          (r x).entries = ss.map (Step.value c x) ∧
          (f x = true ↔ (l x).summary.2 ≤ cap ∧ target ≤ (r x).summary.1) := by
  obtain ⟨K, hk⟩ := comparisons d
  refine ⟨(2 * factor d K + 18 * K + 1) * 12, ?_⟩
  intro α S j w c cap target ls ss hl hs hin
  obtain ⟨il, ir⟩ := List.forall_mem_append.mp hin
  obtain ⟨_, h₁, l, _, _, sl⟩ := tree hk w ls hl il
  obtain ⟨_, h₂, r, _, _, sr⟩ := tree hk c ss hs (fun e he => (ir e he).mono h₁.subset)
  obtain ⟨_, h₃, hc⟩ := hk (sl.peak.mono h₂.subset) (ready_zero _ _) w cap
  obtain ⟨_, h₄, ht⟩ := hk (ready_zero _ _) (sr.total.mono h₃.subset) c (-target)
  obtain ⟨_, h₅, hf⟩ := binary (hc.mono h₄.subset) ht Bool.and
  refine ⟨_, ((((h₁.trans h₂).trans h₃).trans h₄).trans h₅).weaken (root_cost d K j),
    l, r, _, hf, fun x => ⟨sl.entries x, sr.entries x, ?_⟩⟩
  have pl := congrArg Prod.snd (sl.values x)
  have tr := congrArg Prod.fst (sr.values x)
  simp only [Bool.and_eq_true, decide_eq_true_eq, score_zero, sub_zero, zero_sub, neg_le_neg_iff]
  exact and_congr (by rw [← pl]) (by rw [← tr])

end TwoSizeCaching.Net
