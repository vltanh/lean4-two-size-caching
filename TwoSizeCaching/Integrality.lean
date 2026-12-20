module

public import TwoSizeCaching.Width
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Basic solutions of the one-size interval program -/

@[expose] public section

namespace TwoSizeCaching

open Matrix

variable {ι κ R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Integral right sides give integral solutions on every nonsingular choice
of active rows of a totally unimodular matrix. -/
theorem integral_basis {A : Matrix κ ι ℤ} (htu : A.IsTotallyUnimodular)
    (f : ι → κ) (b : ι → ℤ) (x : ι → R) (hn : (A.submatrix f id).det ≠ 0)
    (hs : (A.submatrix f id).map (Int.castRingHom R) *ᵥ x = Int.castRingHom R ∘ b) :
    ∀ j, ∃ z : ℤ, x j = z := by
  let B := A.submatrix f id
  let φ := Int.castRingHom R
  obtain ⟨s, he⟩ := (Matrix.isTotallyUnimodular_iff_fintype A).mp htu ι f id
  have hd : B.det = -1 ∨ B.det = 1 := by
    rcases s.trichotomy with rfl | rfl | rfl
    · exact Or.inl (by simpa using he.symm)
    · exact (hn (by simpa using he.symm)).elim
    · exact Or.inr (by simpa using he.symm)
  intro j
  have eq : φ ((B.adjugate *ᵥ b) j) = φ B.det * x j := by
    change B.map φ *ᵥ x = φ ∘ b at hs
    rw [φ.map_mulVec, ← hs, ← φ.mapMatrix_apply, φ.map_adjugate, ← φ.mapMatrix_apply,
      mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, ← φ.map_det]
    rfl
  rcases hd with hm | hp
  · refine ⟨-((B.adjugate *ᵥ b) j), ?_⟩
    rw [hm, map_neg, map_one, neg_one_mul] at eq
    rw [Int.cast_neg, show (((B.adjugate *ᵥ b) j : ℤ) : R) = -x j from eq, neg_neg]
  · refine ⟨(B.adjugate *ᵥ b) j, ?_⟩
    rw [hp, map_one, one_mul] at eq
    exact eq.symm

/-- Any basic solution of the one-size interval program in the unit box is
binary. The function `f` picks a nonsingular family of tight capacity and
variable-bound constraints, and `b` lists their integral right sides. -/
theorem binary_gaps [LinearOrder R] [IsStrictOrderedRing R]
    (forced : Bool) (u v : ι → ℕ) (f : ι → (ℕ ⊕ ι) ⊕ ι) (b : ι → ℤ) (x : ι → R)
    (hbox : ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    (hb : let A := ((gapMatrix forced u v).fromRows (1 : Matrix ι ι ℤ)).fromRows
           (-1 : Matrix ι ι ℤ)
          let B := A.submatrix f id
          B.det ≠ 0 ∧ B.map (Int.castRingHom R) *ᵥ x = Int.castRingHom R ∘ b) :
    ∀ j, x j = 0 ∨ x j = 1 := by
  intro j
  obtain ⟨z, hz⟩ := integral_basis (gap_tu forced u v) f b x hb.1 hb.2 j
  have h : 0 ≤ (z : R) ∧ (z : R) ≤ 1 := hz ▸ hbox j
  have hz' : 0 ≤ z ∧ z ≤ 1 := by exact_mod_cast h
  rcases show z = 0 ∨ z = 1 by omega with rfl | rfl <;> simp [hz]

end TwoSizeCaching
