module

public import TwoSizeCaching.Defs

/-! # Binary gates and their cost

A signal is identified by its value on every input. Each construction step
makes one binary gate available for subsequent steps. Constants are free.
-/

@[expose] public section

namespace TwoSizeCaching.Net

def inputs (G : Type) : Set ((G → Bool) → Bool) := Set.range (fun i x => x i)

variable {α : Type}

def Has (S : Set (α → Bool)) (f : α → Bool) : Prop :=
  f ∈ S ∨ ∃ b, f = fun _ => b

/-- Starting with the signals in `S`, a network can produce the signals
in `T` using at most `n` binary gates when `Build S n T` holds. -/
inductive Build : Set (α → Bool) → ℕ → Set (α → Bool) → Prop
  | refl (S) : Build S 0 S
  | gate {S f g} (hf : Has S f) (hg : Has S g) (op : Bool → Bool → Bool) :
      Build S 1 (insert (fun x => op (f x) (g x)) S)
  | trans {S T U n m} : Build S n T → Build T m U → Build S (n + m) U
  | weaken {S T n m} : Build S n T → n ≤ m → Build S m T

/-- The low `w` bits are available. A range proof is needed to read the
word as the entire value. -/
def Word (S : Set (α → Bool)) (w : ℕ) (f : α → ℕ) : Prop :=
  ∀ i, i < w → Has S (fun x => (f x).testBit i)

variable {S T : Set (α → Bool)} {n w : ℕ}

lemma Build.subset (h : Build S n T) : S ⊆ T := by
  induction h with
  | refl => exact Set.Subset.rfl
  | gate => exact Set.subset_insert _ _
  | trans _ _ h k => exact h.trans k
  | weaken _ _ h => exact h

lemma Has.mono {f : α → Bool} (h : Has S f) (hst : S ⊆ T) : Has T f :=
  h.imp_left (fun hf => hst hf)

lemma Word.mono {f : α → ℕ} (h : Word S w f) (hst : S ⊆ T) : Word T w f :=
  fun i hi => (h i hi).mono hst

lemma constant (S : Set (α → Bool)) (b : Bool) : Has S (fun _ => b) :=
  .inr ⟨b, rfl⟩

lemma word_const (S : Set (α → Bool)) (w k : ℕ) : Word S w (fun _ => k) :=
  fun _ _ => constant _ _

lemma binary {f g : α → Bool} (hf : Has S f) (hg : Has S g) (op : Bool → Bool → Bool) :
    ∃ T, Build S 1 T ∧ Has T (fun x => op (f x) (g x)) :=
  ⟨_, .gate hf hg op, .inl (Set.mem_insert _ _)⟩

end TwoSizeCaching.Net
