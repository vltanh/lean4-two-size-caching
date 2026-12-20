module

public import TwoSizeCaching.Accounting
public import TwoSizeCaching.Blocks
public import TwoSizeCaching.Chain
public import TwoSizeCaching.Transitions

/-! # Equivalence between the cut threshold and graph coloring -/

@[expose] public section

namespace TwoSizeCaching

open Finset

variable {n m a b p q L : ℕ} {e : Edges n m} {forced : Bool}

private theorem light_bound (e : Edges n m) (i : Boundary n m L) :
    (cross (fun s => lights e (row s)) i).card ≤ 2 :=
  mix_lights e (advance_rows i.1).1 (advance_rows i.1).2 _

/-- The savings inequality forces equality throughout the construction.
Reading the first snapshot of each test gives a coloring. -/
theorem decode (hne : ∀ i, (e i).1 ≠ (e i).2)
    (ha : 0 < a) (hab : a < b) (hp : 0 < p) (hq : 0 < q) (hL : 0 < L)
    (dp : p ∣ L) (dq : q ∣ L) (h : Meets e a b p q L forced) : ∃ c, Proper e c := by
  obtain ⟨A, f, g, hb, hf, hg, ht⟩ := h
  rw [← core_credit hp hq dp dq hb] at ht
  obtain ⟨z, w, hc⟩ := tight ha hab hp hq
    (fun _ => card_le_card inter_subset_left) (fun _ => card_le_card inter_subset_right)
    (fun s => lights_card e (row s)) hf.1 ht
  have hm (i : Boundary n m L) : (cross A i).card ≤ 4 * n :=
    ((room ha hab (card_le_card inter_subset_left) (card_le_card inter_subset_right)
      (light_bound e i)).mp (paid hp hq hg.1 w i)).1
  obtain ⟨x, hx, mono⟩ := chain hL hb hc hm
  apply lock e (fun t => x (atTest hL t))
    (fun _ _ hst => mono _ _ (atTest_mono hL hst))
  intro t
  let s := atTest hL t
  have hd : (lights e (row s)).card = 2 := by
    rw [row_atTest, lights_test, card_pair (test_ne e hne t)]
  have hl : 0 < (A s ∩ lights e (row s)).card :=
    ((room ha hab (card_le_card inter_subset_left) (card_le_card inter_subset_right)
      hd.le).mp (paid hp hq hf.1 z s)).2 (hc s) hd
  rw [hx, row_atTest] at hl
  exact (pass_iff e t _).mpr hl

private def labels (m : ℕ) (x : Triple n → Fin 3) (r : ℕ) : Triple n → Fin 3 :=
  if r = 0 then fun _ => 2 else if r + 1 = rows n m then fun _ => 0 else x

private theorem labels_mono (x : Triple n → Fin 3) {r u : ℕ} (hr : r ≤ u)
    (hu : u < rows n m) (v : Triple n) : labels m x u v ≤ labels m x r v := by
  unfold labels
  split_ifs <;> (try dsimp only) <;> omega

private theorem labels_pass (x : Triple n → Fin 3) (pass : ∀ t, Pass x (test e t)) (r : ℕ)
    (hd : (lights e r).card = 2) : 0 < (state (labels m x r) ∩ lights e r).card := by
  rcases lights_cases e r with hh | ⟨t, rfl⟩
  · simp [hh] at hd
  have h : 2 * t.val + 2 + 1 ≠ rows n m := by unfold rows; omega
  rw [labels, ite_eq_right (by omega), ite_eq_right h]
  exact (pass_iff e t x).mp (pass t)

private theorem check_full {ι : Type} (ha : 0 < a) (hab : a < b)
    (A H : ι → Finset (Col n)) (hk : ∀ i, (A i).card ≤ 4 * n)
    (hd : ∀ i, (H i).card ≤ 2) (hl : ∀ i, (H i).card = 2 → 0 < (A i ∩ H i).card) :
    Checks a b forced A H (fun _ _ => (true, true)) := by
  have h (i : ι) := (room (M := 4 * n) ha hab
    (card_le_card (inter_subset_left (s₁ := A i) (s₂ := H i)))
    (card_le_card inter_subset_right) (hd i)).mpr ⟨hk i, fun _ => hl i⟩
  refine ⟨fun i _ => h i, fun _ i => ⟨?_, fun _ _ => h i⟩⟩
  have hi := h i
  simp only [Fits, ite_true] at hi
  omega

/-- A coloring selects whole blocks in each row. All guards can hit even under
forced service, since the largest possible core request fits beside the selection. -/
theorem encode (ha : 0 < a) (hab : a < b) (hp : 0 < p) (hq : 0 < q)
    (dp : p ∣ L) (dq : q ∣ L) {c : Fin n → Fin 3} (h : Proper e c) :
    Meets e a b p q L forced := by
  obtain ⟨x, hx⟩ := unlock e c h
  let A : Snap n m L → Finset (Col n) := fun s => state (labels m x (row s))
  let H : Snap n m L → Finset (Col n) := fun s => lights e (row s)
  have hc (s : Snap n m L) : (A s).card = 4 * n := state_card _
  have same (s t : Snap n m L) (he : row s = row t) : A s = A t := by simp [A, he]
  have pass (s : Snap n m L) : (H s).card = 2 → 0 < (A s ∩ H s).card :=
    labels_pass x hx (row s)
  have hb : Blocks e p q A := by
    refine ⟨fun s hs => ?_, fun s hs => ?_, fun s t he j _ => ?_⟩
    · simp [A, labels, hs]
    · have h0 : row s ≠ 0 := by unfold rows at hs; omega
      simp [A, labels, h0, hs]
    · rw [same s t he]
  refine ⟨A, fun _ _ => (true, true), fun _ _ => (true, true), hb, ?_, ?_, ?_⟩
  · exact check_full ha hab A H (fun s => (hc s).le) (fun _ => lights_card _ _) pass
  · apply check_full ha hab (cross A) (cross H) _ (light_bound e)
    · intro i
      exact mix_pass e (advance_rows i.1).1 (advance_rows i.1).2 i.2.val
        _ _ (pass _) (pass _) (same _ _)
    · intro i
      exact (state_mono _ _).mpr
        (labels_mono x (advance_rows i.1).1 (row_lt _)) i.2.val
  · rw [← core_credit hp hq dp dq hb]
    simp [debit, loss, hc, Nat.mul_comm]

/-- **Theorem 1** (`thm:main`), the cut formulation of the reduction.
Each row uses the least common multiple of the miss costs as its length. -/
theorem reduction (e : Edges n m) (hne : ∀ i, (e i).1 ≠ (e i).2)
    (ha : 0 < a) (hab : a < b) (hp : 0 < p) (hq : 0 < q) (forced : Bool) :
    Meets e a b p q (Nat.lcm p q) forced ↔ ∃ c, Proper e c :=
  ⟨decode hne ha hab hp hq (Nat.lcm_pos hp hq) (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _),
    fun ⟨_, h⟩ => encode ha hab hp hq (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _) h⟩

end TwoSizeCaching
