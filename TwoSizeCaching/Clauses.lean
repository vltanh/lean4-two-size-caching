module

public import TwoSizeCaching.Network

/-! # Truth table clauses for binary gates

Each gate introduces a fresh variable at index zero. Shifting the earlier
indices by one leaves the gap indices unchanged.
-/

@[expose] public section

namespace TwoSizeCaching.Net

variable {G : Type} {n : ℕ}

private def shift (u : G ⊕ Fin n) : G ⊕ Fin (n + 1) := Sum.map id Fin.succ u

private lemma read_shift (x : G → Bool) (y : Fin (n + 1) → Bool) (u : G ⊕ Fin n) :
    Sum.elim x y (shift u) = Sum.elim x (Fin.tail y) u := by
  cases u <;> rfl

private def rename (F : Formula G n) : Formula G (n + 1) :=
  F.map (List.map fun l => (shift l.1, l.2))

private lemma satisfies_rename (F : Formula G n) (x : G → Bool) (y : Fin (n + 1) → Bool) :
    Satisfies (rename F) x y ↔ Satisfies F x (Fin.tail y) := by
  unfold Satisfies rename
  rw [List.forall_mem_map]
  refine forall_congr' fun c => forall_congr' fun _ => ?_
  constructor
  · rintro ⟨l, hl, hv⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl
    exact ⟨a, ha, (read_shift x y a.1).symm.trans hv⟩
  · rintro ⟨l, hl, hv⟩
    exact ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, (read_shift x y l.1).trans hv⟩

private def extend (F : Formula G n) (u v : G ⊕ Fin n) (op : Bool → Bool → Bool) :
    Formula G (n + 1) :=
  let row (a b : Bool) := [(shift u, !a), (shift v, !b), (.inr 0, op a b)]
  row false false :: row false true :: row true false :: row true true :: rename F

private lemma satisfies_extend (F : Formula G n) (u v : G ⊕ Fin n) (op : Bool → Bool → Bool)
    (x : G → Bool) (y : Fin (n + 1) → Bool) :
    Satisfies (extend F u v op) x y ↔
      Satisfies F x (Fin.tail y) ∧
      y 0 = op (Sum.elim x (Fin.tail y) u) (Sum.elim x (Fin.tail y) v) := by
  rw [← satisfies_rename]
  simp only [Satisfies, extend, List.forall_mem_cons, List.exists_mem_cons_iff, read_shift, Sum.elim_inr]
  cases Sum.elim x (Fin.tail y) u <;> cases Sum.elim x (Fin.tail y) v <;> simp <;> exact and_comm

variable {S T : Set ((G → Bool) → Bool)} {F : Formula G n}

/-- The clauses determine all auxiliary bits, and each available signal has
a wire carrying its value on every satisfying assignment. -/
private structure Encodes (F : Formula G n) (S : Set ((G → Bool) → Bool)) : Prop where
  size : F.length + 1 ≤ 4 * n
  width : ∀ c ∈ F, c.length ≤ 3
  unique : ∀ x, ∃! y, Satisfies F x y
  signal : ∀ {f}, Has S f → ∃ u, ∀ x y, Satisfies F x y → Sum.elim x y u = f x

private def initial (G : Type) : Formula G 2 := [[(.inr 0, false)], [(.inr 1, true)]]

private lemma encodes_inputs (G : Type) : Encodes (initial G) (inputs G) := by
  have sat (x : G → Bool) (y : Fin 2 → Bool) :
      Satisfies (initial G) x y ↔ y 0 = false ∧ y 1 = true := by
    simp [Satisfies, initial]
  refine ⟨by simp [initial], by simp [initial], ?_, ?_⟩
  · intro x
    refine ⟨fun i => decide (i = 1), (sat _ _).mpr ⟨rfl, rfl⟩, ?_⟩
    intro y hy
    exact funext (Fin.forall_fin_two.mpr ((sat x y).mp hy))
  · rintro _ (⟨i, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨.inl i, fun _ _ _ => rfl⟩
    · cases b
      · exact ⟨.inr 0, fun _ _ h => ((sat _ _).mp h).1⟩
      · exact ⟨.inr 1, fun _ _ h => ((sat _ _).mp h).2⟩

private lemma Encodes.gate {f g : (G → Bool) → Bool} (h : Encodes F S)
    (hf : Has S f) (hg : Has S g) (op : Bool → Bool → Bool) :
    ∃ E : Formula G (n + 1), Encodes E (insert (fun x => op (f x) (g x)) S) := by
  obtain ⟨u, hu⟩ := h.signal hf
  obtain ⟨v, hv⟩ := h.signal hg
  refine ⟨extend F u v op, ?_, ?_, ?_, ?_⟩
  · have := h.size
    simp only [extend, rename, List.length_cons, List.length_map]
    omega
  · simpa [extend, rename] using h.width
  · intro x
    obtain ⟨y, hy, huniq⟩ := h.unique x
    refine ⟨Fin.cons (op (f x) (g x)) y, ?_, ?_⟩
    · simp only [satisfies_extend, Fin.cons_zero]
      have heq : Fin.tail (Fin.cons (α := fun _ => Bool) (op (f x) (g x)) y) = y :=
        funext (Fin.cons_succ _ _)
      rw [heq, hu _ _ hy, hv _ _ hy]
      exact ⟨hy, rfl⟩
    · intro z hz
      obtain ⟨ht, he⟩ := (satisfies_extend _ _ _ _ _ _).mp hz
      rw [hu _ _ ht, hv _ _ ht] at he
      rw [← he, ← huniq _ ht]
      exact (Fin.cons_self_tail z).symm
  · intro q hq
    rcases (show q = (fun x => op (f x) (g x)) ∨ Has S q from
      by simpa [Has, or_assoc] using hq) with rfl | ha
    · refine ⟨.inr 0, fun x y hy => ?_⟩
      obtain ⟨ht, he⟩ := (satisfies_extend _ _ _ _ _ _).mp hy
      rw [hu _ _ ht, hv _ _ ht] at he
      exact he
    · obtain ⟨w, hw⟩ := h.signal ha
      refine ⟨shift w, fun x y hy => ?_⟩
      rw [read_shift]
      exact hw _ _ ((satisfies_extend _ _ _ _ _ _).mp hy).1

private lemma Encodes.build {k : ℕ} (h : Build S k T) (hF : Encodes F S) :
    ∃ m, ∃ E : Formula G m, m ≤ n + k ∧ Encodes E T := by
  induction h generalizing n with
  | refl => exact ⟨n, F, le_rfl, hF⟩
  | gate hf hg op =>
    obtain ⟨E, he⟩ := hF.gate hf hg op
    exact ⟨_, E, le_rfl, he⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨_, _, hm, he⟩ := ih₁ hF
    obtain ⟨_, E, hl, he'⟩ := ih₂ he
    exact ⟨_, E, by omega, he'⟩
  | weaken _ _ ih =>
    obtain ⟨_, E, hm, he⟩ := ih hF
    exact ⟨_, E, by omega, he⟩

/-- **Theorem 6** (`thm:upper`), truth table translation. An output unit
clause restricts the unique gate assignments to accepting inputs. -/
theorem to_formula {G : Type} {T : Set ((G → Bool) → Bool)} {k : ℕ}
    {f : (G → Bool) → Bool} (h : Build (inputs G) k T) (hf : Has T f) :
    ∃ n, ∃ F : Formula G n, n ≤ k + 2 ∧ F.length ≤ 4 * n ∧
      (∀ c ∈ F, c.length ≤ 3) ∧
      ∀ x, (∀ y, Satisfies F x y → f x = true) ∧ (f x = true → ∃! y, Satisfies F x y) := by
  obtain ⟨n, F, hn, he⟩ := Encodes.build h (encodes_inputs G)
  obtain ⟨u, hu⟩ := he.signal hf
  refine ⟨n, [(u, true)] :: F, by omega, he.size, ?_, ?_⟩
  · simpa using he.width
  intro x
  have sat (y) : Satisfies ([(u, true)] :: F) x y ↔
      Sum.elim x y u = true ∧ Satisfies F x y := by cases u <;> simp [Satisfies]
  constructor
  · intro y hy
    obtain ⟨hval, hsat⟩ := (sat y).mp hy
    exact (hu _ _ hsat).symm.trans hval
  · intro htrue
    obtain ⟨y, hy, hy'⟩ := he.unique x
    exact ⟨y, (sat y).mpr ⟨(hu _ _ hy).trans htrue, hy⟩, fun z hz => hy' z ((sat z).mp hz).2⟩

end TwoSizeCaching.Net
