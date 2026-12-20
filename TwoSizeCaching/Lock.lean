module

public import TwoSizeCaching.Defs

/-! # Locking a coloring during the edge tests

The opening tests force a sum at most two in zero-based labels. The closing tests
force a sum at least two. A nonincreasing pair with constant sum cannot change.
-/

@[expose] public section

namespace TwoSizeCaching

variable {n m : ℕ}

private theorem X_ne_Y (v : Fin n) : X v ≠ Y v := by
  simp [X, Y]

private theorem X_inj {u v : Fin n} (h : X u = X v) : u = v := by
  have hv := congrArg Fin.val h
  simp only [X] at hv
  omega

/-- Each test on a loopless graph compares distinct triples. -/
theorem test_triples_ne (e : Edges n m) (hne : ∀ i, (e i).1 ≠ (e i).2) (t : Tick n m) :
    (test e t).1.1 ≠ (test e t).2.1 := by
  unfold test
  dsimp only
  split
  · exact X_ne_Y _
  split
  · exact fun h => hne _ (X_inj h)
  · exact X_ne_Y _

/-- Each test marks distinct columns as light. -/
theorem test_ne (e : Edges n m) (hne : ∀ i, (e i).1 ≠ (e i).2) (t : Tick n m) :
    (test e t).1 ≠ (test e t).2 :=
  fun h => test_triples_ne e hne t (congrArg Prod.fst h)

private def opening (m : ℕ) (v : Fin n) (k : Fin 3) : Tick n m :=
  ⟨3 * v.val + k.val, by omega⟩

private def edgeTime (n : ℕ) (i : Fin m) (k : Fin 3) : Tick n m :=
  ⟨3 * (n + i.val) + k.val, by omega⟩

private def closing (m : ℕ) (v : Fin n) (k : Fin 3) : Tick n m :=
  ⟨3 * (n + m + v.val) + k.val, by omega⟩

private theorem test_opening (e : Edges n m) (v : Fin n) (k : Fin 3) :
    test e (opening m v k) =
      ((X v, if k = 2 then 1 else 2), (Y v, if k = 1 then 1 else 2)) := by
  simp only [test, opening, show (3 * v.val + k.val) / 3 = v.val by omega,
    show (3 * v.val + k.val) % 3 = k.val by omega, dite_eq_left v.isLt]

private theorem test_edge (e : Edges n m) (i : Fin m) (k : Fin 3) :
    test e (edgeTime n i k) = ((X (e i).1, k), (X (e i).2, k)) := by
  simp only [test, edgeTime, show (3 * (n + i.val) + k.val) / 3 = n + i.val by omega,
    show (3 * (n + i.val) + k.val) % 3 = k.val by omega,
    dite_eq_right (show ¬ n + i.val < n by omega), dite_eq_left (show n + i.val < n + m by omega),
    Nat.add_sub_cancel_left]

private theorem test_closing (e : Edges n m) (v : Fin n) (k : Fin 3) :
    test e (closing m v k) =
      ((X v, if k = 0 then 1 else 0), (Y v, if k = 1 then 1 else 0)) := by
  simp only [test, closing, show (3 * (n + m + v.val) + k.val) / 3 = n + m + v.val by omega,
    show (3 * (n + m + v.val) + k.val) % 3 = k.val by omega,
    dite_eq_right (show ¬ n + m + v.val < n by omega),
    dite_eq_right (show ¬ n + m + v.val < n + m by omega), Nat.add_sub_cancel_left]

variable (e : Edges n m) (x : Tick n m → Triple n → Fin 3)
    (mono : ∀ s t, s ≤ t → ∀ v, x t v ≤ x s v)
    (pass : ∀ t, Pass (x t) (test e t))

include mono pass in
private theorem opening_bound (v : Fin n) :
    (x (opening m v 2) (X v)).val + (x (opening m v 2) (Y v)).val ≤ 2 := by
  have h₀ := pass (opening m v 0)
  have h₁ := pass (opening m v 1)
  have h₂ := pass (opening m v 2)
  simp [test_opening, Pass] at h₀ h₁ h₂
  have a := mono (opening m v 0) (opening m v 1) (by simp [opening])
  have b := mono (opening m v 1) (opening m v 2) (by simp [opening])
  have := a (X v)
  have := a (Y v)
  have := b (X v)
  have := b (Y v)
  omega

include mono pass in
private theorem closing_bound (v : Fin n) :
    2 ≤ (x (closing m v 0) (X v)).val + (x (closing m v 0) (Y v)).val := by
  have h₀ := pass (closing m v 0)
  have h₁ := pass (closing m v 1)
  have h₂ := pass (closing m v 2)
  simp [test_closing, Pass] at h₀ h₁ h₂
  have a := mono (closing m v 0) (closing m v 1) (by simp [closing])
  have b := mono (closing m v 1) (closing m v 2) (by simp [closing])
  have := a (X v)
  have := a (Y v)
  have := b (X v)
  have := b (Y v)
  omega

include mono pass in
private theorem fixed_at_edge (v : Fin n) (i : Fin m) (k : Fin 3) :
    x (edgeTime n i k) (X v) = x (opening m v 2) (X v) := by
  have hopen := opening_bound e x mono pass v
  have hclose := closing_bound e x mono pass v
  have a := mono (opening m v 2) (edgeTime n i k) (by
    simp only [opening, edgeTime, Fin.mk_le_mk]
    omega)
  have b := mono (edgeTime n i k) (closing m v 0) (by
    simp only [edgeTime, closing, Fin.mk_le_mk]
    omega)
  have := a (X v)
  have := a (Y v)
  have := b (X v)
  have := b (Y v)
  omega

include mono pass in
/-- Each vertex takes its color from the end of its opening tests. -/
theorem lock : ∃ c, Proper e c := by
  let c (v : Fin n) := x (opening m v 2) (X v)
  refine ⟨c, ?_⟩
  intro i heq
  have h := pass (edgeTime n i (c (e i).1))
  rw [test_edge] at h
  simp only [Pass, fixed_at_edge e x mono pass] at h
  exact h.elim (fun hn => hn rfl) (fun hn => hn heq.symm)

private def paint (c : Fin n → Fin 3) (v : Triple n) : Fin 3 :=
  let a := c ⟨v.val / 2, by omega⟩
  if v.val % 2 = 0 then a else ⟨2 - a.val, by omega⟩

private theorem paint_X (c : Fin n → Fin 3) (v : Fin n) : paint c (X v) = c v := by
  simp [paint, X]

private theorem paint_sum (c : Fin n → Fin 3) (v : Fin n) :
    (paint c (X v)).val + (paint c (Y v)).val = 2 := by
  rw [paint_X]
  simp only [paint, Y, show (2 * v.val + 1) / 2 = v.val by omega,
    Fin.eta, ite_eq_right (show (2 * v.val + 1) % 2 ≠ 0 by omega)]
  omega

/-- A proper coloring yields a constant sequence that passes all tests. -/
theorem unlock (c : Fin n → Fin 3) (h : Proper e c) :
    ∃ z, ∀ t, Pass z (test e t) := by
  refine ⟨paint c, ?_⟩
  intro t
  unfold test
  dsimp only
  split
  · have := paint_sum c ⟨t.val / 3, by omega⟩
    simp only [Pass]
    split_ifs <;> omega
  split
  · simp only [Pass, paint_X]
    by_cases heq : c (e ⟨t.val / 3 - n, by omega⟩).1 = ⟨t.val % 3, by omega⟩
    · exact Or.inr (fun heq' => h _ (heq.trans heq'.symm))
    · exact Or.inl heq
  · have := paint_sum c ⟨t.val / 3 - (n + m), by omega⟩
    simp only [Pass]
    split_ifs <;> omega

/-- **Lemma 2** (`lem:lock`). A nonincreasing sequence passing the tests exists
exactly when the graph has a proper coloring. -/
theorem lemma2 :
    (∃ z : Tick n m → Triple n → Fin 3,
      (∀ s t, s ≤ t → ∀ v, z t v ≤ z s v) ∧ (∀ t, Pass (z t) (test e t))) ↔
    ∃ c, Proper e c := by
  constructor
  · rintro ⟨z, hz, ht⟩
    exact lock e z hz ht
  · rintro ⟨c, hc⟩
    obtain ⟨z, hz⟩ := unlock e c hc
    exact ⟨fun _ => z, fun _ _ _ _ => le_rfl, hz⟩

end TwoSizeCaching
