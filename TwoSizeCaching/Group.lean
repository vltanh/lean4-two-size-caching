module

public import TwoSizeCaching.Defs

/-! # Service at a guard group

The requests `g,h,g,h` begin and end with the same core load. Under bypass
the middle cut controls the group. When both guards hit, that cut also
covers the space needed for forced service at every request.
-/

@[expose] public section

namespace TwoSizeCaching

/-- Optional service leaves the load of the following requests unchanged. -/
theorem group_optional_tail (C load : ℤ) (sizeG sizeH : ℕ) (g h : Bool) (tail : List Request) :
    Service false C load
      ([(sizeG, false, g), (sizeH, false, h), (sizeG, g, false), (sizeH, h, false)] ++ tail) ↔
    load + (if g then (sizeG : ℤ) else 0) + (if h then (sizeH : ℤ) else 0) ≤ C ∧
      Service false C load tail := by
  have cancel : load + sizeG + sizeH - sizeG - sizeH = load := by omega
  cases g <;> cases h <;> simp [Service, cancel] <;> grind

/-- The middle cut determines optional feasibility for any guard selections. -/
theorem group_optional (C load : ℤ) (sizeG sizeH : ℕ) (g h : Bool) :
    Service false C load
      [(sizeG, false, g), (sizeH, false, h), (sizeG, g, false), (sizeH, h, false)] ↔
    load + (if g then (sizeG : ℤ) else 0) + (if h then (sizeH : ℤ) else 0) ≤ C := by
  have group := group_optional_tail C load sizeG sizeH g h []
  rw [List.append_nil, Service] at group
  exact group.trans (and_iff_left_of_imp (by split_ifs <;> omega))

/-- Under forced service, retaining either guard requires room for both during
the intervening request to the other guard. -/
theorem group_forced (C load : ℤ) (sizeG sizeH : ℕ) (g h : Bool) (tail : List Request) :
    Service true C load
      ([(sizeG, false, g), (sizeH, false, h), (sizeG, g, false), (sizeH, h, false)] ++ tail) ↔
    load + sizeG ≤ C ∧ load + sizeH ≤ C ∧
      ((g ∨ h) → load + sizeG + sizeH ≤ C) ∧ Service true C load tail := by
  have cancel : load + sizeG + sizeH - sizeG - sizeH = load := by omega
  cases g <;> cases h <;> simp [Service, cancel] <;> grind

/-- With both guards retained, the peak and the residual load are independent of policy. -/
theorem group_full (forced : Bool) (C load : ℤ) (sizeG sizeH : ℕ) (tail : List Request) :
    Service forced C load
      ([(sizeG, false, true), (sizeH, false, true),
        (sizeG, true, false), (sizeH, true, false)] ++ tail) ↔
    load + sizeG + sizeH ≤ C ∧ Service forced C load tail := by
  cases forced
  · exact group_optional_tail C load sizeG sizeH true true tail
  · rw [group_forced]
    simp only [or_self, true_implies]
    grind

/-- The guard cut in `Fits` is the optional service condition on the literal group. -/
theorem fits_optional (a b M k l d : ℕ) (g h : Bool) :
    Service false (b * M + a + b : ℕ) (coreLoad a b k l)
      [(guardSize a b d, false, g), (b, false, h), (guardSize a b d, g, false), (b, h, false)] ↔
    Fits a b M k l d g h := by
  rw [group_optional]
  cases g <;> cases h <;> simp only [Fits, ite_true, Bool.false_eq_true, ite_false] <;> omega

/-- Forced service needs headroom for the heavy guard. A retained guard makes
the full pair's capacity constraint necessary during service of its partner. -/
theorem fits_forced (a b M k l d : ℕ) (g h : Bool) (hab : a ≤ b) :
    Service true (b * M + a + b : ℕ) (coreLoad a b k l)
      [(guardSize a b d, false, g), (b, false, h), (guardSize a b d, g, false), (b, h, false)] ↔
    coreLoad a b k l + b ≤ b * M + a + b ∧ ((g ∨ h) → Fits a b M k l d true true) := by
  have hg : guardSize a b d ≤ b := by
    unfold guardSize
    split <;> omega
  have group := group_forced (b * M + a + b : ℕ) (coreLoad a b k l) (guardSize a b d) b g h []
  rw [List.append_nil, Service] at group
  rw [group]
  simp only [Fits, ite_true]
  grind

/-- At the target, both guards hit and the group contributes only its middle-cut check. -/
theorem fits_full (a b M k l d : ℕ) (forced : Bool) (tail : List Request) :
    Service forced (b * M + a + b : ℕ) (coreLoad a b k l)
      ([(guardSize a b d, false, true), (b, false, true),
        (guardSize a b d, true, false), (b, true, false)] ++ tail) ↔
    Fits a b M k l d true true ∧
      Service forced (b * M + a + b : ℕ) (coreLoad a b k l) tail := by
  rw [group_full]
  apply and_congr_left
  intro _
  simp only [Fits, ite_true]
  omega

/-- At every mark, the guard constraints coincide with service of each group
at the load of the selected live core pages. -/
theorem checks_iff_service {n : ℕ} {ι : Type} (a b : ℕ) (hab : a ≤ b) (forced : Bool)
    (A H : ι → Finset (Col n)) (f : Flags ι) :
    Checks a b forced A H f ↔ ∀ i j,
      let s := guardSize a b (H i).card
      Service forced (b * (4 * n) + a + b : ℕ) (coreLoad a b (A i).card (A i ∩ H i).card)
        [(s, false, (f i j).1), (b, false, (f i j).2),
         (s, (f i j).1, false), (b, (f i j).2, false)] := by
  cases forced
  · simp only [Checks, CanFit, Bool.false_eq_true, false_implies, and_true, fits_optional]
  · simp only [Checks, CanFit, true_implies, fits_forced _ _ _ _ _ _ _ _ hab]
    constructor
    · exact fun ⟨_, h⟩ i j => ⟨(h i).1, (h i).2 j⟩
    · intro h
      refine ⟨?_, fun i => ⟨(h i false).1, fun j => (h i j).2⟩⟩
      intro i j
      obtain ⟨room, both⟩ := h i j
      by_cases keep : (f i j).1 ∨ (f i j).2
      · have full := both keep
        simp only [Fits, ite_true] at full ⊢
        split_ifs <;> omega
      · push Not at keep
        simp [Fits, keep.1, keep.2]
        omega

end TwoSizeCaching
