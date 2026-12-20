module

public import TwoSizeCaching.Defs

/-! # From two requests per page to tasks on a path

Retaining a page reserves its size across the edges between its requests.
At each request, the load splits into the pages spanning it and the incoming
or outgoing retention of the requested page.
-/

@[expose] public section

namespace TwoSizeCaching

open Finset

variable {N : ℕ}

private theorem sum_occurrences (f : Fin N × Bool → ℕ) :
    (∑ z, f z) = ∑ i, (f (i, false) + f (i, true)) := by
  let side (b : Bool) := (univ : Finset (Fin N)).image fun z => (z, b)
  have decomp : univ = side false ∪ side true := by
    ext ⟨z, b⟩
    cases b <;> simp [side]
  have disj : Disjoint (side false) (side true) := by
    apply disjoint_left.mpr
    rintro ⟨z, b⟩
    simp [side]
  have part (b : Bool) : (∑ z ∈ side b, f z) = ∑ z, f (z, b) :=
    sum_image fun _ _ _ _ h => congrArg Prod.fst h
  rw [decomp, sum_union disj, part, part, sum_add_distrib]

/-- **Savings** (`eq:save`). Each selected page avoids exactly its second miss. -/
theorem savings (d : Trace N) (cost : Fin N → ℕ) (S : Finset (Fin N)) :
    bill d cost S + (∑ z ∈ S, cost z) = 2 * ∑ z, cost z := by
  have hs : (∑ z ∈ S, cost z) = ∑ z, if z ∈ S then cost z else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  unfold bill
  rw [← d.sum_comp, sum_occurrences, hs, ← sum_add_distrib,
    Nat.two_mul (∑ z, cost z), ← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  by_cases hz : z ∈ S <;> simp [hz]

private theorem service_sequence (forced : Bool) (C : ℕ) {m : ℕ} (f : Fin m → Request)
    (load : ℕ → ℕ) (span : Fin m → ℕ)
    (hin : ∀ i, load i.val = span i + if (f i).2.1 then (f i).1 else 0)
    (hout : ∀ i, load (i.val + 1) = span i + if (f i).2.2 then (f i).1 else 0) :
    Service forced C (load 0) (List.ofFn f) ↔
      load m ≤ C ∧ ∀ i, load i.val ≤ C ∧ (forced → span i + (f i).1 ≤ C) := by
  induction m generalizing load with
  | zero => simp [Service]
  | succ m ih =>
    have first : (load 0 : ℤ) - (if (f 0).2.1 then ((f 0).1 : ℤ) else 0) = span 0 := by
      have h := hin 0
      simp only [Fin.val_zero] at h
      split_ifs at h ⊢ <;> omega
    have next : (span 0 : ℤ) + (if (f 0).2.2 then ((f 0).1 : ℤ) else 0) = load 1 := by
      have h := hout 0
      simp only [Fin.val_zero, Nat.zero_add] at h
      split_ifs at h ⊢ <;> omega
    have rest := ih (fun i => f i.succ) (fun k => load (k + 1)) (fun i => span i.succ)
      (fun i => hin i.succ) (fun i => hout i.succ)
    rw [List.ofFn_succ, Service, first]
    dsimp only
    rw [next, rest, Fin.forall_fin_succ]
    simp [-Nat.cast_add, and_assoc, and_left_comm, ← Int.natCast_add]

variable (d : Trace N) (ho : ∀ z, d (z, false) < d (z, true))
    (size : Fin N → ℕ) (S : Finset (Fin N))

private def liveLoad (k : ℕ) : ℕ :=
  ∑ z ∈ S, if (d (z, false)).val < k ∧ k ≤ (d (z, true)).val then size z else 0

private theorem endpoint_size (t : Fin (2 * N)) (b : Bool) :
    (∑ z ∈ S, if d (z, b) = t then size z else 0) =
      if (d.symm t).1 ∈ S ∧ (d.symm t).2 = b then size (d.symm t).1 else 0 := by
  by_cases h : (d.symm t).1 ∈ S
  · rw [sum_eq_single_of_mem _ h]
    · simp [h, ← d.eq_symm_apply, Prod.ext_iff, eq_comm]
    · intro z _ hz
      simp [← d.eq_symm_apply, Prod.ext_iff, hz]
  · simp only [h, false_and, ite_false]
    apply sum_eq_zero
    intro z hz
    have hne : z ≠ (d.symm t).1 := fun he => h (he ▸ hz)
    simp [← d.eq_symm_apply, Prod.ext_iff, hne]

include ho in
private theorem load_before (t : Fin (2 * N)) :
    liveLoad d size S t.val = spanning d size S t +
      if (d.symm t).1 ∈ S ∧ (d.symm t).2 = true then size (d.symm t).1 else 0 := by
  rw [← endpoint_size, spanning, liveLoad, ← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  have := ho z
  split_ifs <;> omega

include ho in
private theorem load_after (t : Fin (2 * N)) :
    liveLoad d size S (t.val + 1) = spanning d size S t +
      if (d.symm t).1 ∈ S ∧ (d.symm t).2 = false then size (d.symm t).1 else 0 := by
  rw [← endpoint_size, spanning, liveLoad, ← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  have := ho z
  split_ifs <;> omega

private theorem load_zero : liveLoad d size S 0 = 0 := by
  simp [liveLoad]

private theorem load_end : liveLoad d size S (2 * N) = 0 := by
  apply sum_eq_zero
  intro z _
  simp [Nat.not_le.mpr (d (z, true)).isLt]

private theorem edge_load (i : Fin (2 * N - 1)) :
    liveLoad d size S (i.val + 1) =
      ∑ z ∈ S, if (d (z, false)).val ≤ i.val ∧ i.val < (d (z, true)).val
        then size z else 0 := by
  apply sum_congr rfl
  intro z _
  split_ifs <;> omega

private theorem cuts_iff (C : ℕ) :
    (∀ t : Fin (2 * N), liveLoad d size S t.val ≤ C) ↔ PathFits d size S C := by
  constructor
  · intro h i
    rw [← edge_load d]
    exact h ⟨i.val + 1, by omega⟩
  · intro h t
    by_cases hz : t.val = 0
    · rw [hz, load_zero]
      exact Nat.zero_le _
    let i : Fin (2 * N - 1) := ⟨t.val - 1, by omega⟩
    have ht : t.val = i.val + 1 := by dsimp [i]; omega
    rw [ht, edge_load]
    exact h i

include ho in
/-- **Savings and intervals**. Path edge loads are precisely the cut constraints.
Forced service also checks the current page against the strictly spanning load. -/
theorem interval_service (forced : Bool) (C : ℕ) :
    Service forced C 0 (events d size S) ↔
      PathFits d size S C ∧ (forced → ∀ t, spanning d size S t + size (d.symm t).1 ≤ C) := by
  let f (t : Fin (2 * N)) : Request :=
    let z := d.symm t
    (size z.1, decide (z.1 ∈ S ∧ z.2 = true), decide (z.1 ∈ S ∧ z.2 = false))
  have run := service_sequence forced C f (liveLoad d size S) (spanning d size S)
    (fun t => by simpa [f] using load_before d ho size S t)
    (fun t => by simpa [f] using load_after d ho size S t)
  rw [load_zero, load_end] at run
  rw [← cuts_iff]
  change Service forced C 0 (List.ofFn f) ↔ _
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, run]
  simp only [Nat.zero_le, true_and, forall_and, f]
  exact and_congr_right fun _ => forall_comm

include ho in
/-- **Corollary 5** (`cor:ufp`), reduction to a uniform path with distinct endpoints.
Page sizes and costs become demands and profits. -/
theorem corollary5 (size cost : Fin N → ℕ) (C K : ℕ) :
    (∃ S, Service false C 0 (events d size S) ∧ bill d cost S ≤ K) ↔
      Packs d size cost C (2 * (∑ z, cost z) - K) := by
  unfold Packs
  rw [and_iff_right d.injective, and_iff_right ho]
  apply exists_congr
  intro T
  have := savings d cost T
  simp only [interval_service d ho, Bool.false_eq_true, false_implies, and_true]
  exact and_congr_right fun _ => by omega

end TwoSizeCaching
