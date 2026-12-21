module

public import TwoSizeCaching

/-! # Proofs of the offline caching statements -/

@[expose] public section

open TwoSizeCaching List

namespace Caching

variable {n m a b p q L : ℕ}

/-- The cut threshold for each policy characterizes graph colorability. -/
theorem reduction (e : Edges n m) (hne : ∀ i, (e i).1 ≠ (e i).2)
    (ha : 0 < a) (hab : a < b) (hp : 0 < p) (hq : 0 < q) (forced : Bool) :
    Meets e a b p q (Nat.lcm p q) forced ↔ ∃ c, Proper e c := by
  exact TwoSizeCaching.reduction e hne ha hab hp hq forced

theorem lock (e : Edges n m) :
    (∃ z : Tick n m → Triple n → Fin 3,
      (∀ s t, s ≤ t → ∀ v, z t v ≤ z s v) ∧ (∀ t, Pass (z t) (test e t))) ↔
    ∃ c, Proper e c := by
  exact TwoSizeCaching.lemma2 e

theorem core_credit {e : Edges n m} {A : Snap n m L → Finset (Col n)}
    (hp : 0 < p) (hq : 0 < q) (dp : p ∣ L) (dq : q ∣ L) (h : Blocks e p q A) :
    (∑ s, (A s).card) = coreSavings e p q A := by
  exact TwoSizeCaching.core_credit hp hq dp dq h

theorem checks_iff_service {n : ℕ} {ι : Type} (a b : ℕ) (hab : a ≤ b) (forced : Bool)
    (A H : ι → Finset (Col n)) (f : Flags ι) :
    Checks a b forced A H f ↔ ∀ i j,
      let s := guardSize a b (H i).card
      Service forced (b * (4 * n) + a + b : ℕ) (coreLoad a b (A i).card (A i ∩ H i).card)
        [(s, false, (f i j).1), (b, false, (f i j).2),
         (s, (f i j).1, false), (b, (f i j).2, false)] := by
  exact TwoSizeCaching.checks_iff_service a b hab forced A H f

theorem saturation {ι : Type} [Fintype ι] (M D : ℕ) (k : ι → ℕ)
    (hex : 2 * (∑ i, (k i - M)) ≤ D) :
    (∑ i, k i) ≤ M * Fintype.card ι + D ∧
      (M * Fintype.card ι + D ≤ (∑ i, k i) → D = 0 ∧ ∀ i, k i = M) := by
  exact TwoSizeCaching.saturation M D k hex

theorem chain {e : Edges n m} {A : Snap n m L → Finset (Col n)}
    (hL : 0 < L) (hb : Blocks e p q A) (hc : ∀ s, (A s).card = 4 * n)
    (hm : ∀ i, (cross A i).card ≤ 4 * n) :
    ∃ x : Snap n m L → Triple n → Fin 3,
      (∀ s, A s = state (x s)) ∧ (∀ s t, s ≤ t → ∀ v, x t v ≤ x s v) := by
  exact TwoSizeCaching.chain hL hb hc hm

theorem trace_bound (hn : 0 < n) (m L p q : ℕ) :
    let T := 6 * n + 3 * m
    let P := T * 2 * (L / p) + (8 * n + (T + 1) * (6 * n) + T * (6 * n - 2)) * (L / q)
    2 * P + 8 * (2 * P + rows n m * L) ≤ (108 * n + 8) * (rows n m * L) := by
  exact TwoSizeCaching.trace_bound hn m L p q

theorem interval_service (d : Trace n) (ho : ∀ z, d (z, false) < d (z, true))
    (size : Fin n → ℕ) (S : Finset (Fin n)) (forced : Bool) (C : ℕ) :
    Service forced C 0 (events d size S) ↔
      PathFits d size S C ∧ (forced → ∀ t, spanning d size S t + size (d.symm t).1 ≤ C) := by
  exact TwoSizeCaching.interval_service d ho size S forced C

theorem gap_tu {ι : Type} [DecidableEq ι] (forced : Bool) (u v : ι → ℕ) :
    (((gapMatrix forced u v).fromRows (1 : Matrix ι ι ℤ)).fromRows
      (-1 : Matrix ι ι ℤ)).IsTotallyUnimodular := by
  exact TwoSizeCaching.gap_tu forced u v

theorem state_bound {ι : Type} (live : Finset ι) (size : ι → ℕ) (C a : ℕ) (ha : 0 < a)
    (hs : ∀ z ∈ live, a ≤ size z) :
    (∀ S ∈ choices live size C, S.card ≤ C / a) ∧
      (choices live size C).card ≤ 2 ^ live.card ∧
      (choices live size C).card ≤ (C / a + 1) * (live.card + 1) ^ (C / a) := by
  exact TwoSizeCaching.state_bound live size C a ha hs

theorem path (d : Trace n) (ho : ∀ z, d (z, false) < d (z, true))
    (size cost : Fin n → ℕ) (C K : ℕ) :
    (∃ S, Service false C 0 (events d size S) ∧ bill d cost S ≤ K) ↔
      Packs d size cost C (2 * (∑ z, cost z) - K) := by
  exact TwoSizeCaching.corollary5 d ho size cost C K

theorem profit_transfer (d : Trace n) (cost : Fin n → ℕ) (S T : Finset (Fin n))
    (r s : ℕ) (h : r * (∑ z ∈ T, cost z) ≤ (r + s) * (∑ z ∈ S, cost z)) :
    r * bill d cost S ≤ (r + s) * bill d cost T := by
  exact TwoSizeCaching.profit_transfer d cost S T r s h

theorem root_checks (forced : Bool) (cap budget : ℤ) (trace : List (Request × ℕ))
    (load savings : LoadTree) (lp sp : ℕ)
    (hl : load.entries = (trace.map Prod.fst).flatMap (changes forced) ++ replicate lp 0)
    (hs : savings.entries =
      (trace.map fun r => if r.1.2.1 then (r.2 : ℤ) else 0) ++ replicate sp 0) :
    (load.summary.2 ≤ cap ∧ (trace.map fun r => (r.2 : ℤ)).sum - budget ≤ savings.summary.1) ↔
    (Service forced cap 0 (trace.map Prod.fst) ∧
      (trace.map fun r => if r.1.2.1 then 0 else (r.2 : ℤ)).sum ≤ budget) := by
  exact TwoSizeCaching.root_checks forced cap budget trace load savings lp sp hl hs

theorem level_bound (h : ℕ) :
    (∑ j ∈ Finset.range (h + 1), 2 ^ (h - j) * (j + 1) ^ 2) ≤ 12 * 2 ^ h := by
  exact TwoSizeCaching.level_bound h

theorem compress (B : ℤ) (hB : 0 < B) (w : Fin n → ℤ) :
    ∃ y : Fin n → ℤ, (∀ i, |y i| ≤ (2 * ((n : ℤ) + 2) * B) ^ (3 ^ (n + 1) : ℕ)) ∧
      ∀ z : Fin n → ℤ, (∀ i, |z i| ≤ B) →
        ((0 ≤ ∑ i, z i * w i) ↔ 0 ≤ ∑ i, z i * y i) ∧
        ((∑ i, z i * w i) ≤ 0 ↔ (∑ i, z i * y i) ≤ 0) := by
  exact TwoSizeCaching.compress B hB w

theorem gate_unique {d : ℕ} (g : Gates d n) (x : Fin d → Bool) :
    ∃! y, gateClauses g x y := by
  exact TwoSizeCaching.gate_unique g x

/-- **Theorem 6** (`thm:upper`), the encoding. For fixed type count the same
linear bound holds for every trace, policy, capacity, budget and choice of
weights. Forgetting auxiliary variables gives the bijection. The size
bound allows a constant formula on the empty trace for negative budgets. -/
theorem encoding (d : ℕ) :
    ∃ K : ℕ, ∀ {N P : ℕ} (page : Fin N → Fin P) (kind : Fin P → Fin d)
      (size cost : Fin d → ℕ) (forced : Bool) (C : ℕ) (B : ℤ),
      ∃ n, ∃ F : Formula (Gap page) n,
        (gaps page).card + n ≤ K * max N 1 ∧ F.length ≤ K * max N 1 ∧ F.length ≤ 4 * n ∧
        (∀ c ∈ F, c.length ≤ 3) ∧
        Set.BijOn (fun a : (Gap page → Bool) × (Fin n → Bool) => selectedGaps page a.1)
          {a | Satisfies F a.1 a.2} {A | Feasible page kind size cost forced C B A} := by
  exact TwoSizeCaching.encoding d

end Caching
