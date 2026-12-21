module

public import TwoSizeCaching.Defs

/-! # Load prefixes and the parsimonious gate encoding -/

@[expose] public section

namespace TwoSizeCaching

open List

private def Bounded (cap load : ℤ) (xs : List ℤ) : Prop :=
  ∀ p : List ℤ, p <+: xs → load + p.sum ≤ cap

private lemma bounded_cons (cap load v : ℤ) (xs : List ℤ) :
    Bounded cap load (v :: xs) ↔ load ≤ cap ∧ Bounded cap (load + v) xs := by
  constructor
  · intro h
    refine ⟨by simpa using h [] nil_prefix, ?_⟩
    intro p hp
    have hv := h (v :: p) (cons_prefix_cons.mpr ⟨rfl, hp⟩)
    simpa [Int.add_assoc] using hv
  · rintro ⟨hl, ht⟩ p hp
    rcases prefix_cons_iff.mp hp with rfl | ⟨q, rfl, hq⟩
    · simpa using hl
    · simpa [Int.add_assoc] using ht q hq

private lemma service_iff (forced : Bool) (cap load : ℤ) (rs : List Request) :
    Service forced cap load rs ↔ Bounded cap load (rs.flatMap (changes forced)) := by
  induction rs generalizing load with
  | nil => simp [Service, Bounded]
  | cons r rs ih =>
    obtain ⟨s, hit, keep⟩ := r
    cases forced <;> cases hit <;>
      simp [Service, changes, bounded_cons, ih, Int.add_neg_eq_sub] <;> grind

/-- **Theorem 6** (`thm:upper`), signed changes. A zero initial load and a
bound on every prefix capture the cut and service inequalities. -/
theorem signed_changes (forced : Bool) (cap : ℤ) (rs : List Request) :
    Service forced cap 0 rs ↔ ∀ p : List ℤ, p <+: rs.flatMap (changes forced) → p.sum ≤ cap := by
  simpa [Bounded] using service_iff forced cap 0 rs

/-- The tree may be rebalanced without affecting either output. -/
theorem combine_assoc (x y z : ℤ × ℤ) :
    combine (combine x y) z = combine x (combine y z) := by
  apply Prod.ext <;> simp only [combine] <;> omega

/-- **Theorem 6** (`thm:upper`), load aggregation. Every binary tree computes
the sum of its leaves and the largest prefix sum, including the empty prefix. -/
theorem tree_summary (t : LoadTree) :
    t.summary.1 = t.entries.sum ∧
    IsGreatest {u : ℤ | ∃ p : List ℤ, p <+: t.entries ∧ p.sum = u} t.summary.2 := by
  induction t with
  | empty =>
    simp only [LoadTree.summary, LoadTree.entries, sum_nil]
    refine ⟨trivial, ⟨[], prefix_rfl, rfl⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    rw [prefix_nil.mp hp, sum_nil]
  | leaf v =>
    simp only [LoadTree.summary, LoadTree.entries, sum_cons, sum_nil, Int.add_zero]
    refine ⟨trivial, ?_, ?_⟩
    · by_cases h : 0 ≤ v
      · exact ⟨[v], prefix_rfl, by simp [max_eq_right h]⟩
      · exact ⟨[], nil_prefix, by simp [max_eq_left (le_of_not_ge h)]⟩
    · rintro _ ⟨p, hp, rfl⟩
      rcases prefix_cons_iff.mp hp with rfl | ⟨q, rfl, hq⟩
      · exact le_max_left _ _
      · rw [prefix_nil.mp hq, sum_cons, sum_nil, Int.add_zero]
        exact le_max_right _ _
  | node l r ihl ihr =>
    obtain ⟨hl, ⟨p, hp, hsum⟩, hmax⟩ := ihl
    obtain ⟨hr, ⟨q, hq, hsum'⟩, hmax'⟩ := ihr
    simp only [LoadTree.summary, LoadTree.entries, combine]
    refine ⟨by rw [sum_append, hl, hr], ?_, ?_⟩
    · by_cases h : l.summary.2 ≤ l.summary.1 + r.summary.2
      · exact ⟨l.entries ++ q, prefix_self_append_iff.mpr hq,
          by rw [sum_append, hsum', max_eq_right h, hl]⟩
      · exact ⟨p, prefix_append_of_prefix hp, by rw [max_eq_left (le_of_not_ge h), hsum]⟩
    · rintro _ ⟨xs, hx, rfl⟩
      rcases prefix_or_prefix_of_prefix hx (prefix_append l.entries r.entries) with h | ⟨ys, rfl⟩
      · exact le_max_of_le_left (hmax ⟨xs, h, rfl⟩)
      · have hy := prefix_self_append_iff.mp hx
        have hbound : ys.sum ≤ r.summary.2 := hmax' ⟨ys, hy, rfl⟩
        rw [sum_append, ← hl]
        exact le_max_of_le_right (Int.add_le_add_left hbound _)

private lemma peak_le (t : LoadTree) (xs : List ℤ) (pad : ℕ) (cap : ℤ)
    (ht : t.entries = xs ++ replicate pad 0) :
    t.summary.2 ≤ cap ↔ ∀ p : List ℤ, p <+: xs → p.sum ≤ cap := by
  obtain ⟨⟨p, hp, hsum⟩, hmax⟩ := (tree_summary t).2
  rw [ht] at hp hmax
  constructor
  · exact fun h q hq => le_trans (hmax ⟨q, prefix_append_of_prefix hq, rfl⟩) h
  · intro bound
    rw [← hsum]
    rcases prefix_or_prefix_of_prefix hp (prefix_append xs _) with h | ⟨tail, rfl⟩
    · exact bound p h
    · have zeros := (prefix_replicate_iff.mp (prefix_self_append_iff.mp hp)).2
      rw [sum_append, zeros, sum_replicate, nsmul_zero, Int.add_zero]
      exact bound xs prefix_rfl

/-- **Theorem 6** (`thm:upper`), root comparisons. The load and savings trees
allow arbitrary trailing zero padding. Each request carries its miss cost. -/
theorem root_checks (forced : Bool) (cap budget : ℤ) (trace : List (Request × ℕ))
    (load savings : LoadTree) (lp sp : ℕ)
    (hl : load.entries = (trace.map Prod.fst).flatMap (changes forced) ++ replicate lp 0)
    (hs : savings.entries =
      (trace.map fun r => if r.1.2.1 then (r.2 : ℤ) else 0) ++ replicate sp 0) :
    (load.summary.2 ≤ cap ∧ (trace.map fun r => (r.2 : ℤ)).sum - budget ≤ savings.summary.1) ↔
    (Service forced cap 0 (trace.map Prod.fst) ∧
      (trace.map fun r => if r.1.2.1 then 0 else (r.2 : ℤ)).sum ≤ budget) := by
  rw [peak_le _ _ _ _ hl, signed_changes, (tree_summary savings).1, hs, sum_append,
    sum_replicate, nsmul_zero, Int.add_zero]
  have partition : (trace.map fun r => (r.2 : ℤ)).sum =
      (trace.map fun r => if r.1.2.1 then (r.2 : ℤ) else 0).sum +
      (trace.map fun r => if r.1.2.1 then 0 else (r.2 : ℤ)).sum := by
    rw [← sum_map_add]
    congr 2
    funext r
    split <;> simp
  exact and_congr_right fun _ => by omega

namespace Net

/-- Sum of the quadratic gate allowances over the nodes of a full tree. -/
def levels (j : ℕ) : ℕ := ∑ i ∈ Finset.range (j + 1), 2 ^ (j - i) * (i + 1) ^ 2

lemma levels_succ (j : ℕ) :
    levels (j + 1) = levels j + levels j + (j + 1 + 1) ^ 2 := by
  unfold levels
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [show j + 1 - i = j - i + 1 by omega, pow_succ, mul_two, add_mul]

end Net

/-- **Theorem 6** (`thm:upper`), gate budget. For a full balanced tree of
height `h`, a quadratic cost in the level index sums to a linear cost in the leaves. -/
theorem level_bound (h : ℕ) :
    (∑ j ∈ Finset.range (h + 1), 2 ^ (h - j) * (j + 1) ^ 2) ≤ 12 * 2 ^ h := by
  suffices Net.levels h + (h ^ 2 + 6 * h + 11) = 12 * 2 ^ h by
    change Net.levels h ≤ _
    omega
  induction h with
  | zero => decide
  | succ h ih =>
    rw [Net.levels_succ, Nat.pow_succ 2 h]
    simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at ih ⊢
    omega

variable {d n : ℕ}

private def gateStep (g : Gates d n) (x : Fin d → Bool) (i : Fin n)
    (prev : ∀ j : Fin n, j < i → Bool) : Bool :=
  let read := Sum.elim x (fun j : Fin i.val => prev ⟨j.val, j.isLt.trans i.isLt⟩ j.isLt)
  (g i).2.2 (read (g i).1) (read (g i).2.1)

private lemma gate_equations (g : Gates d n) (x : Fin d → Bool) (y : Fin n → Bool) :
    gateClauses g x y ↔ ∀ i, y i = gateStep g x i (fun j _ => y j) := by
  unfold gateClauses
  apply forall_congr'
  intro i
  let read := Sum.elim x (fun j : Fin i.val => y ⟨j.val, j.isLt.trans i.isLt⟩)
  constructor
  · intro h
    exact ((h (read (g i).1) (read (g i).2.1)).resolve_left (fun h => h rfl)).resolve_left
      (fun h => h rfl)
  · intro h a b
    by_cases ha : read (g i).1 = a
    · by_cases hb : read (g i).2.1 = b
      · subst a b
        exact .inr (.inr h)
      · exact .inr (.inl hb)
    · exact .inl ha

/-- **Theorem 6** (`thm:upper`), truth table clauses. Each assignment of gap
bits extends uniquely to the gates of an acyclic circuit. -/
theorem gate_unique (g : Gates d n) (x : Fin d → Bool) : ∃! y, gateClauses g x y := by
  have wf : WellFounded (fun i j : Fin n => i < j) := wellFounded_lt
  let y := wf.fix (C := fun _ => Bool) (gateStep g x)
  have hy (i : Fin n) : y i = gateStep g x i (fun j _ => y j) := wf.fix_eq _ _
  refine ⟨y, (gate_equations _ _ _).mpr hy, ?_⟩
  intro z hz
  have hz' := (gate_equations _ _ _).mp hz
  funext i
  refine wf.induction (C := fun i => z i = y i) i ?_
  intro j ih
  rw [hz' j, hy j]
  exact congrArg (gateStep g x j) (funext fun k => funext fun h => ih k h)

end TwoSizeCaching
