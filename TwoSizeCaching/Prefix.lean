module

public import TwoSizeCaching.Defs

/-! # Prefix counts in a left-to-right transition

At a cut, the updated columns supply the prefix of the next selection and the
remaining columns supply the suffix of the current one. At a boundary between
triples the endpoint states have equal prefix counts. This determines the
number of selected positions in each triple throughout the trace.
-/

@[expose] public section

namespace TwoSizeCaching

open Finset

variable {n : ℕ}

private def countBefore (A : Finset (Col n)) (r : ℕ) : ℕ :=
  (A.filter fun j => rank j < r).card

/-- The mixed count plus the replaced prefix equals the current count plus
the incoming prefix. -/
private lemma mix_count (A B : Finset (Col n)) (r : ℕ) :
    (mix A B r).card + countBefore A r = A.card + countBefore B r := by
  have partition := card_filter_add_card_filter_not (s := A) (fun j => rank j < r)
  simp only [not_lt] at partition
  unfold countBefore mix
  rw [card_union_of_disjoint]
  · omega
  · exact disjoint_left.mpr fun j h h' =>
      (Nat.not_le.mpr (mem_filter.mp h).2) (mem_filter.mp h').2

/-- **Prefix inequality** (`eq:prefix`). A saturated starting selection gives
the prefix comparison at each column boundary. -/
private lemma dominates_iff {A B : Finset (Col n)} (h : A.card = 4 * n) :
    Dominates A B ↔ ∀ r, countBefore B r ≤ countBefore A r := by
  unfold Dominates
  apply forall_congr'
  intro r
  have := mix_count A B r
  omega

/-- The prefix comparison composes through a saturated intermediate selection. -/
theorem dom_trans {A B C : Finset (Col n)} (hB : B.card = 4 * n)
    (h₁ : Dominates A B) (h₂ : Dominates B C) : Dominates A C := by
  intro r
  have := (dominates_iff hB).mp h₂ r
  have := h₁ r
  have := mix_count A B r
  have := mix_count A C r
  omega

private lemma count_end (A : Finset (Col n)) {r : ℕ} (h : 6 * n ≤ r) :
    countBefore A r = A.card := by
  apply card_filter_eq_iff.mpr
  rintro ⟨v, i⟩ _
  change 3 * v.val + i.val < r
  omega

/-- Splitting a prefix at the beginning of its last triple. -/
private lemma count_split (A : Finset (Col n)) (v : Triple n) {k : ℕ} (hk : k ≤ 3) :
    countBefore A (3 * v.val + k) = countBefore A (3 * v.val) +
      (univ.filter fun i : Fin 3 => i.val < k ∧ (v, i) ∈ A).card := by
  let L := A.filter fun j => rank j < 3 * v.val
  let R := univ.filter fun i : Fin 3 => i.val < k ∧ (v, i) ∈ A
  have splitSet : (A.filter fun j => rank j < 3 * v.val + k) =
      L ∪ R.image (Prod.mk v) := by
    ext ⟨w, i⟩
    simp only [L, R, mem_filter, mem_image, mem_union, mem_univ, Prod.mk.injEq]
    simp [rank]
    by_cases h : v = w
    · subst w
      simp [and_comm]
    · have : v.val ≠ w.val := fun he => h (Fin.ext he)
      simp only [h, and_false, or_false]
      exact and_congr_right fun _ => by omega
  have disj : Disjoint L (R.image (Prod.mk v)) := by
    refine disjoint_left.mpr ?_
    rintro _ hl hr
    obtain ⟨i, _, rfl⟩ := mem_image.mp hr
    have h := (mem_filter.mp hl).2
    change 3 * v.val + i.val < 3 * v.val at h
    omega
  unfold countBefore
  rw [splitSet, card_union_of_disjoint disj,
    card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]

private lemma count_boundary (x : Triple n → Fin 3) (j : ℕ) (hj : j ≤ 2 * n) :
    countBefore (state x) (3 * j) = 2 * j := by
  induction j with
  | zero => simp [countBefore]
  | succ j ih =>
    let v : Triple n := ⟨j, hj⟩
    have two : ∀ a : Fin 3, (univ.filter fun i : Fin 3 => a ≠ i).card = 2 := by decide
    have split := count_split (state x) v (k := 3) (by decide)
    simp only [Fin.isLt, true_and, state, mem_filter, mem_univ] at split
    rw [two] at split
    change countBefore (state x) (3 * j + 3) = countBefore (state x) (3 * j) + 2 at split
    rw [Nat.mul_succ, split, ih (by omega), Nat.mul_succ]

/-- Each state keeps every position except its triple's missing label. -/
theorem state_card (x : Triple n → Fin 3) : (state x).card = 4 * n := by
  have h := count_boundary x (2 * n) le_rfl
  rw [count_end _ (by omega)] at h
  omega

private def partialCount (a k : Fin 3) : ℕ :=
  (univ.filter fun i : Fin 3 => i.val < k.val ∧ a ≠ i).card

private lemma count_inside (x : Triple n → Fin 3) (v : Triple n) (k : Fin 3) :
    countBefore (state x) (3 * v.val + k.val) = 2 * v.val + partialCount (x v) k := by
  rw [count_split _ v (Nat.le_of_lt k.isLt), count_boundary x _ v.isLt.le]
  simp [partialCount, state]

/-- **Lemma 4** (`lem:prefix`). Among states with one omission in each triple,
all mixed selections fit exactly when the missing labels are nonincreasing. -/
theorem state_mono (x y : Triple n → Fin 3) :
    Dominates (state x) (state y) ↔ ∀ v, y v ≤ x v := by
  have localRule : ∀ a b : Fin 3, (∀ k, partialCount b k ≤ partialCount a k) ↔ b ≤ a :=
    by decide
  rw [dominates_iff (state_card x)]
  constructor
  · intro h v
    apply (localRule _ _).mp
    intro k
    have bound := h (3 * v.val + k.val)
    rw [count_inside, count_inside] at bound
    exact Nat.le_of_add_le_add_left bound
  · intro h r
    by_cases hend : 6 * n ≤ r
    · rw [count_end _ hend, count_end _ hend, state_card, state_card]
    let v : Triple n := ⟨r / 3, by omega⟩
    let k : Fin 3 := ⟨r % 3, by omega⟩
    have hr : r = 3 * v.val + k.val := by
      dsimp [v, k]
      omega
    rw [hr, count_inside, count_inside]
    exact Nat.add_le_add_left ((localRule _ _).mpr (h v) k) _

/-- **Lemma 4** (`lem:prefix`). A saturated selection between the initial and
terminal states omits one label in each triple. -/
theorem prefix_state (A : Finset (Col n)) (hA : A.card = 4 * n)
    (h₁ : Dominates (state (fun _ => 2)) A)
    (h₂ : Dominates A (state (fun _ => 0))) : ∃ x, A = state x := by
  have exactCount (j : ℕ) (hj : j ≤ 2 * n) : countBefore A (3 * j) = 2 * j := by
    have hu := (dominates_iff (state_card _)).mp h₁ (3 * j)
    have hl := (dominates_iff hA).mp h₂ (3 * j)
    rw [count_boundary _ j hj] at hu hl
    exact Nat.le_antisymm hu hl
  have omitted (v : Triple n) : ∃ i, (v, i) ∉ A := by
    have split := count_split A v (k := 3) (by decide)
    rw [← Nat.mul_succ, exactCount _ v.isLt, exactCount _ v.isLt.le] at split
    simp only [Fin.isLt, true_and] at split
    have fewer : (univ.filter fun i : Fin 3 => (v, i) ∈ A).card < (univ : Finset (Fin 3)).card := by
      rw [card_univ, Fintype.card_fin]
      omega
    obtain ⟨i, hi, h⟩ := exists_mem_notMem_of_card_lt_card fewer
    exact ⟨i, fun hin => h (mem_filter.mpr ⟨hi, hin⟩)⟩
  choose x hx using omitted
  refine ⟨x, eq_of_subset_of_card_le ?_ (by rw [state_card, hA])⟩
  rintro ⟨v, i⟩ h
  exact mem_filter.mpr ⟨mem_univ _, fun hxi => hx v (by rw [hxi]; exact h)⟩

end TwoSizeCaching
