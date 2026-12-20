module

public import TwoSizeCaching.Lights
public import TwoSizeCaching.Lock
public import TwoSizeCaching.Prefix

/-! # Light columns during a transition

A neutral row separates successive tests. At each cut between columns, all
live light pages belong to the same test. The coloring witness retains at
least one of those pages whenever both are live.
-/

@[expose] public section

namespace TwoSizeCaching

open Finset

variable {n m : ℕ}

/-- Passing a test means that its light columns meet the selected state. -/
theorem pass_iff (e : Edges n m) (t : Tick n m) (x : Triple n → Fin 3) :
    Pass x (test e t) ↔ 0 < (state x ∩ lights e (2 * t.val + 2)).card := by
  rw [lights_test, card_pos, inter_comm]
  simp only [Finset.Nonempty, mem_inter, exists_mem_insert, mem_singleton, exists_eq_left]
  simp [state, Pass]

private theorem mix_same (A : Finset (Col n)) (i : ℕ) : mix A A i = A := by
  ext j
  by_cases h : rank j < i
  · simp [mix, h, Nat.not_le.mpr h]
  · simp [mix, h, Nat.le_of_not_lt h]

private theorem neutral_neighbor (e : Edges n m) {r u : ℕ} (hr : r ≤ u) (hu : u ≤ r + 1) :
    r = u ∨ lights e r = ∅ ∨ lights e u = ∅ := by
  rcases lights_cases e r with h | ⟨t, ht⟩
  · exact .inr (.inl h)
  rcases lights_cases e u with h | ⟨s, hs⟩
  · exact .inr (.inr h)
  exact .inl (by omega)

/-- At each column boundary the light pages belong to at most one test. -/
theorem mix_lights (e : Edges n m) {r u : ℕ} (hr : r ≤ u) (hu : u ≤ r + 1) (i : ℕ) :
    (mix (lights e r) (lights e u) i).card ≤ 2 := by
  rcases neutral_neighbor e hr hu with rfl | h | h
  · rw [mix_same]
    exact lights_card e r
  · simp only [h, mix, filter_empty, union_empty]
    exact (card_le_card (filter_subset _ _)).trans (lights_card e u)
  · simp only [h, mix, filter_empty, empty_union]
    exact (card_le_card (filter_subset _ _)).trans (lights_card e r)

private theorem keep_light (A D : Finset (Col n)) (p : Col n → Prop) [DecidablePred p]
    (hD : D.card ≤ 2) (ha : D.card = 2 → 0 < (A ∩ D).card)
    (hd : (D.filter p).card = 2) (W : Finset (Col n)) (hw : A.filter p ⊆ W) :
    0 < (W ∩ D.filter p).card := by
  have h := eq_of_subset_of_card_le (filter_subset p D) (by rw [hd]; exact hD)
  obtain ⟨j, hj⟩ := card_pos.mp (ha (h ▸ hd))
  obtain ⟨hA, hj⟩ := mem_inter.mp hj
  rw [← h] at hj
  exact card_pos.mpr ⟨j, mem_inter.mpr ⟨hw (mem_filter.mpr ⟨hA, (mem_filter.mp hj).2⟩), hj⟩⟩

/-- The coloring witness retains a light page wherever both test columns are live. -/
theorem mix_pass (e : Edges n m) {r u : ℕ} (hr : r ≤ u) (hu : u ≤ r + 1) (i : ℕ)
    (A B : Finset (Col n))
    (ha : (lights e r).card = 2 → 0 < (A ∩ lights e r).card)
    (hb : (lights e u).card = 2 → 0 < (B ∩ lights e u).card)
    (heq : r = u → A = B) (hd : (mix (lights e r) (lights e u) i).card = 2) :
    0 < (mix A B i ∩ mix (lights e r) (lights e u) i).card := by
  rcases neutral_neighbor e hr hu with rfl | h | h
  · rw [mix_same] at hd
    rw [← heq rfl, mix_same, mix_same]
    exact ha hd
  · simp only [h, mix, filter_empty, union_empty] at hd ⊢
    exact keep_light B _ _ (lights_card e u) hb hd _ subset_union_left
  · simp only [h, mix, filter_empty, empty_union] at hd ⊢
    exact keep_light A _ _ (lights_card e r) ha hd _ subset_union_right

end TwoSizeCaching
