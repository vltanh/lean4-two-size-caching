module

public import TwoSizeCaching.Guards
public import TwoSizeCaching.Group

/-! # Cuts during a column replacement -/

@[expose] public section

namespace TwoSizeCaching

open Finset

/-- Removing columns at an intermediate cut preserves the full-guard rule.
The mask can omit the column whose page has ended or the columns still to start.
It filters the light columns as well as the selected ones. -/
theorem restrict_cut {n a b M : ℕ} (ha : 0 < a) (hab : a < b)
    (A H mask : Finset (Col n)) (hd : H.card ≤ 2)
    (hf : Fits a b M A.card (A ∩ H).card H.card true true) :
    Fits a b M (A ∩ mask).card ((A ∩ mask) ∩ (H ∩ mask)).card
      (H ∩ mask).card true true := by
  have hsub : H ∩ mask ⊆ H := inter_subset_left
  have asub : A ∩ mask ⊆ A := inter_subset_left
  obtain ⟨hk, hl⟩ := (room ha hab (card_le_card inter_subset_left)
    (card_le_card inter_subset_right) hd).mp hf
  apply (room ha hab (card_le_card inter_subset_left)
    (card_le_card inter_subset_right) ((card_le_card hsub).trans hd)).mpr
  refine ⟨(card_le_card asub).trans hk, fun hm h2 => ?_⟩
  have eqA := eq_of_subset_of_card_le asub (hm.symm ▸ hk)
  have eqH := eq_of_subset_of_card_le hsub (h2.symm ▸ hd)
  rw [eqA, eqH]
  rw [eqA] at hm
  rw [eqH] at h2
  exact hl hm h2

end TwoSizeCaching
