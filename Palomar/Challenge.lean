module

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Offline caching with two page sizes

Vertices and positions start at zero. Each vertex has a pair of triples.
Each test names the light columns in its row. A retained core page contributes
one credit per snapshot in its block. The target is four credits per vertex
at each snapshot plus the full value of all guards. The cut formulation tests
both snapshot selections and mixed selections during each transition.

The interval results use ordered pairs of request endpoints. Forced
service reserves space for the current request. On general traces the
encoding shares a gap variable between consecutive requests to a page.
The complexity classifications and the serialization of rows into
requests belong to the manuscript.
-/

@[expose] public section

namespace TwoSizeCaching

abbrev Triple (n : ℕ) := Fin (2 * n)
abbrev Col (n : ℕ) := Triple n × Fin 3
abbrev Edges (n m : ℕ) := Fin m → Fin n × Fin n
abbrev Tick (n m : ℕ) := Fin (6 * n + 3 * m)

variable {n m L : ℕ}

def Proper (e : Edges n m) (c : Fin n → Fin 3) : Prop :=
  ∀ i, c (e i).1 ≠ c (e i).2

def Pass (x : Triple n → Fin 3) (t : Col n × Col n) : Prop :=
  x t.1.1 ≠ t.1.2 ∨ x t.2.1 ≠ t.2.2

def rank (j : Col n) : ℕ := 3 * j.1.val + j.2.val

/-- A label specifies the omitted position in its triple. -/
def state (x : Triple n → Fin 3) : Finset (Col n) :=
  Finset.univ.filter fun j => x j.1 ≠ j.2

/-- Live selections after processing the columns of rank less than `r`. -/
def mix (A B : Finset (Col n)) (r : ℕ) : Finset (Col n) :=
  (B.filter fun j => rank j < r) ∪ (A.filter fun j => r ≤ rank j)

def Dominates (A B : Finset (Col n)) : Prop :=
  ∀ r : ℕ, (mix A B r).card ≤ 4 * n

def X {n : ℕ} (v : Fin n) : Triple n := ⟨2 * v.val, Nat.mul_lt_mul_of_pos_left v.isLt (by decide)⟩

def Y {n : ℕ} (v : Fin n) : Triple n :=
  ⟨2 * v.val + 1, by
    change 2 * v.val + 2 ≤ 2 * n
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left 2 v.isLt⟩

/-- The forbidden columns at time `t`, in the order of the test table in Section 2. -/
def test {n m : ℕ} (e : Edges n m) (t : Tick n m) : Col n × Col n :=
  let g := t.val / 3
  let k : Fin 3 := ⟨t.val % 3, Nat.mod_lt _ (by decide)⟩
  if ho : g < n then
    let v : Fin n := ⟨g, ho⟩
    ((X v, if k = 2 then 1 else 2), (Y v, if k = 1 then 1 else 2))
  else if he : g < n + m then
    let i : Fin m := ⟨g - n, (Nat.sub_lt_iff_lt_add' (Nat.le_of_not_gt ho)).mpr he⟩
    ((X (e i).1, k), (X (e i).2, k))
  else
    let v : Fin n := ⟨g - (n + m), by
      apply (Nat.sub_lt_iff_lt_add' (Nat.le_of_not_gt he)).mpr
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr
      rw [Nat.add_right_comm, ← Nat.two_mul, Nat.add_mul, Nat.mul_comm m,
        Nat.mul_comm (2 * n), ← Nat.mul_assoc]
      exact t.isLt⟩
    ((X v, if k = 0 then 1 else 0), (Y v, if k = 1 then 1 else 0))

def guardSize (a b d : ℕ) : ℕ := if d = 2 then b else a

def coreLoad (a b k l : ℕ) : ℕ := (k - l) * b + l * a

/-- Capacity at the cut between the initial and final requests of the guards. -/
def Fits (a b M k l d : ℕ) (g h : Bool) : Prop :=
  coreLoad a b k l + (if g then guardSize a b d else 0) + (if h then b else 0) ≤ b * M + a + b

/-- Savings forgone when a guard has to be fetched again. -/
def loss (p q d : ℕ) (g h : Bool) : ℕ :=
  (if g then 0 else if d = 2 then q else p) + (if h then 0 else q)

/-- At each mark the group index chooses a pair of guard selections. -/
abbrev Flags (ι : Type) := ι → Bool → Bool × Bool

/-- Total guard loss across both groups of every mark. -/
def debit {ι : Type} [Fintype ι] (p q : ℕ) (d : ι → ℕ) (f : Flags ι) : ℕ :=
  ∑ i, (loss p q (d i) (f i false).1 (f i false).2 + loss p q (d i) (f i true).1 (f i true).2)

/-- Capacity at the middle cut of each guard group. -/
def CanFit {ι : Type} (a b M : ℕ) (k l d : ι → ℕ) (f : Flags ι) : Prop :=
  ∀ i j, Fits a b M (k i) (l i) (d i) (f i j).1 (f i j).2

def rows (n m : ℕ) : ℕ := 2 * (6 * n + 3 * m) + 3

abbrev Snap (n m L : ℕ) := Fin (rows n m * L)

def row (s : Snap n m L) : ℕ := s.val / L

/-- Only the columns named by a test carry light core pages. -/
def lights (e : Edges n m) (r : ℕ) : Finset (Col n) :=
  let i := (r - 2) / 2
  if h : i < 6 * n + 3 * m ∧ r = 2 * i + 2 then
    let z := test e ⟨i, h.1⟩
    {z.1, z.2}
  else ∅

/-- The first snapshot in the row of a test. -/
def atTest (hL : 0 < L) (t : Tick n m) : Snap n m L :=
  ⟨(2 * t.val + 2) * L, Nat.mul_lt_mul_of_pos_right
    (Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left t.isLt (by decide)) (by decide : 2 < 3)) hL⟩

abbrev Boundary (n m L : ℕ) := Snap n m L × Fin (6 * n + 1)

def advance (s : Snap n m L) : Snap n m L :=
  if h : s.val + 1 < rows n m * L then ⟨s.val + 1, h⟩ else s

def cross (A : Snap n m L → Finset (Col n)) (i : Boundary n m L) : Finset (Col n) :=
  mix (A i.1) (A (advance i.1)) i.2.val

/-- A column has one selection bit per block within a row. -/
def Blocks (e : Edges n m) (p q : ℕ) (A : Snap n m L → Finset (Col n)) : Prop :=
  (∀ s, row s = 0 → A s ⊆ state (fun _ => 2)) ∧
  (∀ s, row s + 1 = rows n m → A s ⊆ state (fun _ => 0)) ∧
  ∀ s t, row s = row t → ∀ j : Col n,
    let k := if j ∈ lights e (row s) then p else q
    s.val % L / k = t.val % L / k → (j ∈ A s ↔ j ∈ A t)

/-- Guard cuts and headroom to serve a core request under forced loading. -/
def Checks {ι : Type} (a b : ℕ) (forced : Bool) (A H : ι → Finset (Col n))
    (f : Flags ι) : Prop :=
  CanFit a b (4 * n) (fun i => (A i).card) (fun i => (A i ∩ H i).card)
    (fun i => (H i).card) f ∧
  (forced → ∀ i,
    coreLoad a b (A i).card (A i ∩ H i).card + b ≤ b * (4 * n) + a + b ∧
    ∀ j, ((f i j).1 ∨ (f i j).2) →
      Fits a b (4 * n) (A i).card (A i ∩ H i).card (H i).card true true)

/-- The selections at a snapshot, extended by the empty set outside the trace. -/
def selectedAt (A : Snap n m L → Finset (Col n)) (s : ℕ) : Finset (Col n) :=
  if h : s < rows n m * L then A ⟨s, h⟩ else ∅

/-- Charge the miss cost once for each retained core page, at its first snapshot. -/
def coreSavings (e : Edges n m) (p q : ℕ) (A : Snap n m L → Finset (Col n)) : ℕ :=
  ∑ r ∈ Finset.range (rows n m), ∑ j : Col n,
    let k := if j ∈ lights e r then p else q
    k * ∑ b ∈ Finset.range (L / k), if j ∈ selectedAt A (r * L + b * k) then 1 else 0

/-- The threshold after subtracting the costs of all guards from both sides.
The flags choose which guards hit in each group. -/
def Meets (e : Edges n m) (a b p q L : ℕ) (forced : Bool) : Prop :=
  let H : Snap n m L → Finset (Col n) := fun s => lights e (row s)
  ∃ (A : Snap n m L → Finset (Col n)) (f : Flags (Snap n m L)) (g : Flags (Boundary n m L)),
    Blocks e p q A ∧ Checks a b forced A H f ∧ Checks a b forced (cross A) (cross H) g ∧
    4 * n * Fintype.card (Snap n m L) +
      (debit p q (fun s => (H s).card) f + debit p q (fun i => (cross H i).card) g)
        ≤ coreSavings e p q A

/-- Page size, incoming retention and outgoing retention at a request. -/
abbrev Request := ℕ × Bool × Bool

def changes (forced : Bool) (r : Request) : List ℤ :=
  let s : ℤ := r.1
  [if r.2.1 then -s else 0] ++ (if forced then [s, -s] else []) ++ [if r.2.2 then s else 0]

/-- Check each cut and, during forced service, the current page with all spanning pages. -/
def Service (forced : Bool) (cap : ℤ) : ℤ → List Request → Prop
  | load, [] => load ≤ cap
  | load, (s, hit, keep) :: rs =>
    let span := load - (if hit then (s : ℤ) else 0)
    load ≤ cap ∧ (forced → span + s ≤ cap) ∧
      Service forced cap (span + if keep then (s : ℤ) else 0) rs

def combine (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 + y.1, max x.2 (x.1 + y.2))

inductive LoadTree where
  | empty
  | leaf (v : ℤ)
  | node (l r : LoadTree)

def LoadTree.entries : LoadTree → List ℤ
  | .empty => []
  | .leaf v => [v]
  | .node l r => l.entries ++ r.entries

def LoadTree.summary : LoadTree → ℤ × ℤ
  | .empty => (0, 0)
  | .leaf v => (v, max 0 v)
  | .node l r => combine l.summary r.summary

/-- Gate inputs reference a gap bit or an earlier gate in topological order. -/
abbrev Wire (d i : ℕ) := Fin d ⊕ Fin i
abbrev Gates (d n : ℕ) :=
  (i : Fin n) → Wire d i.val × Wire d i.val × (Bool → Bool → Bool)

def gateClauses {d n : ℕ} (g : Gates d n) (x : Fin d → Bool) (y : Fin n → Bool) : Prop :=
  ∀ (i : Fin n) (a b : Bool),
    let read := Sum.elim x (fun j : Fin i.val => y ⟨j.val, j.isLt.trans i.isLt⟩)
    read (g i).1 ≠ a ∨ read (g i).2.1 ≠ b ∨ y i = (g i).2.2 a b

abbrev Trace (N : ℕ) := (Fin N × Bool) ≃ Fin (2 * N)

variable {N : ℕ}

/-- A selected page enters at its first request and hits at its second. -/
def events (d : Trace N) (size : Fin N → ℕ) (S : Finset (Fin N)) : List (ℕ × Bool × Bool) :=
  List.ofFn fun t =>
    let z := d.symm t
    (size z.1, decide (z.1 ∈ S ∧ z.2 = true), decide (z.1 ∈ S ∧ z.2 = false))

def bill (d : Trace N) (cost : Fin N → ℕ) (S : Finset (Fin N)) : ℕ :=
  ∑ t : Fin (2 * N), if (d.symm t).1 ∈ S ∧ (d.symm t).2 = true then 0 else cost (d.symm t).1

/-- Retained pages whose intervals strictly span the current request. -/
def spanning (d : Trace N) (size : Fin N → ℕ) (S : Finset (Fin N)) (t : Fin (2 * N)) : ℕ :=
  ∑ z ∈ S, if d (z, false) < t ∧ t < d (z, true) then size z else 0

/-- Path edge `i` joins vertex `i` to vertex `i+1`. -/
def PathFits (ends : Fin N × Bool → Fin (2 * N)) (demand : Fin N → ℕ)
    (S : Finset (Fin N)) (C : ℕ) : Prop :=
  ∀ i : Fin (2 * N - 1),
    (∑ z ∈ S, if (ends (z, false)).val ≤ i.val ∧ i.val < (ends (z, true)).val
      then demand z else 0) ≤ C

def Packs (ends : Fin N × Bool → Fin (2 * N)) (demand profit : Fin N → ℕ) (C B : ℕ) : Prop :=
  Function.Injective ends ∧ (∀ z, ends (z, false) < ends (z, true)) ∧
    ∃ S, PathFits ends demand S C ∧ B ≤ ∑ z ∈ S, profit z

variable {ι : Type}

/-- Each column represents the gap between requests `u j` and `v j`.
Forced service uses row `2*t` for the request and `2*t+1` for the cut after it.
Optional service uses row `t` for the cut alone. -/
def gapMatrix (forced : Bool) (u v : ι → ℕ) : Matrix ℕ ι ℤ :=
  Matrix.of fun i j =>
    let t := if forced then i else 2 * i + 1
    if 2 * u j + 1 ≤ t ∧ t < 2 * v j then 1 else 0

/-- The possible retained subsets of the pages live at a cut. -/
def choices (live : Finset ι) (size : ι → ℕ) (C : ℕ) : Finset (Finset ι) :=
  live.powerset.filter fun S => (∑ z ∈ S, size z) ≤ C

/-- Each literal pairs a variable with the value that makes it true.
The left summand indexes the gaps and the right summand indexes auxiliary variables. -/
abbrev Formula (G : Type) (k : ℕ) := List (List ((G ⊕ Fin k) × Bool))

def Satisfies {G : Type} {k : ℕ} (F : Formula G k) (x : G → Bool) (y : Fin k → Bool) : Prop :=
  ∀ c ∈ F, ∃ l ∈ c, Sum.elim x y l.1 = l.2

variable {P d : ℕ}

/-- A gap starts at a request with a later occurrence of the same page. -/
def gaps (page : Fin N → Fin P) : Finset (Fin N) :=
  Finset.univ.filter fun i => ∃ j, i < j ∧ page i = page j

abbrev Gap (page : Fin N → Fin P) := ↥(gaps page)

def selectedGaps (page : Fin N → Fin P) (x : Gap page → Bool) : Finset (Gap page) :=
  Finset.univ.filter fun i => x i

/-- The endpoint is the first subsequent request to the page. -/
abbrev EndsAt (page : Fin N → Fin P) (g : Gap page) (t : Fin N) : Prop :=
  g.val < t ∧ page g.val = page t ∧ ∀ j, g.val < j → j < t → page j ≠ page t

def incoming (page : Fin N → Fin P) (A : Finset (Gap page)) (t : Fin N) : Bool :=
  decide (∃ g ∈ A, EndsAt page g t)

def outgoing (page : Fin N → Fin P) (A : Finset (Gap page)) (t : Fin N) : Bool :=
  decide (∃ g ∈ A, g.val = t)

/-- Read the hit and keep flags from the selected gaps at each request. -/
def gapTrace (page : Fin N → Fin P) (kind : Fin P → Fin d) (size cost : Fin d → ℕ)
    (A : Finset (Gap page)) : List (Request × ℕ) :=
  List.ofFn fun t =>
    ((size (kind (page t)), incoming page A t, outgoing page A t), cost (kind (page t)))

def Feasible (page : Fin N → Fin P) (kind : Fin P → Fin d) (size cost : Fin d → ℕ)
    (forced : Bool) (C : ℕ) (B : ℤ) (A : Finset (Gap page)) : Prop :=
  let rs := gapTrace page kind size cost A
  Service forced C 0 (rs.map Prod.fst) ∧
    (rs.map fun r => if r.1.2.1 then 0 else (r.2 : ℤ)).sum ≤ B

end TwoSizeCaching

open TwoSizeCaching List

namespace Caching

variable {n m a b p q L : ℕ}

/-- The cut threshold for each policy characterizes graph colorability. -/
theorem reduction (e : Edges n m) (hne : ∀ i, (e i).1 ≠ (e i).2)
    (ha : 0 < a) (hab : a < b) (hp : 0 < p) (hq : 0 < q) (forced : Bool) :
    Meets e a b p q (Nat.lcm p q) forced ↔ ∃ c, Proper e c := by
  sorry

theorem lock (e : Edges n m) :
    (∃ z : Tick n m → Triple n → Fin 3,
      (∀ s t, s ≤ t → ∀ v, z t v ≤ z s v) ∧ (∀ t, Pass (z t) (test e t))) ↔
    ∃ c, Proper e c := by
  sorry

theorem core_credit {e : Edges n m} {A : Snap n m L → Finset (Col n)}
    (hp : 0 < p) (hq : 0 < q) (dp : p ∣ L) (dq : q ∣ L) (h : Blocks e p q A) :
    (∑ s, (A s).card) = coreSavings e p q A := by
  sorry

theorem checks_iff_service {n : ℕ} {ι : Type} (a b : ℕ) (hab : a ≤ b) (forced : Bool)
    (A H : ι → Finset (Col n)) (f : Flags ι) :
    Checks a b forced A H f ↔ ∀ i j,
      let s := guardSize a b (H i).card
      Service forced (b * (4 * n) + a + b : ℕ) (coreLoad a b (A i).card (A i ∩ H i).card)
        [(s, false, (f i j).1), (b, false, (f i j).2),
         (s, (f i j).1, false), (b, (f i j).2, false)] := by
  sorry

theorem saturation {ι : Type} [Fintype ι] (M D : ℕ) (k : ι → ℕ)
    (hex : 2 * (∑ i, (k i - M)) ≤ D) :
    (∑ i, k i) ≤ M * Fintype.card ι + D ∧
      (M * Fintype.card ι + D ≤ (∑ i, k i) → D = 0 ∧ ∀ i, k i = M) := by
  sorry

theorem chain {e : Edges n m} {A : Snap n m L → Finset (Col n)}
    (hL : 0 < L) (hb : Blocks e p q A) (hc : ∀ s, (A s).card = 4 * n)
    (hm : ∀ i, (cross A i).card ≤ 4 * n) :
    ∃ x : Snap n m L → Triple n → Fin 3,
      (∀ s, A s = state (x s)) ∧ (∀ s t, s ≤ t → ∀ v, x t v ≤ x s v) := by
  sorry

theorem trace_bound (hn : 0 < n) (m L p q : ℕ) :
    let T := 6 * n + 3 * m
    let P := T * 2 * (L / p) + (8 * n + (T + 1) * (6 * n) + T * (6 * n - 2)) * (L / q)
    2 * P + 8 * (2 * P + rows n m * L) ≤ (108 * n + 8) * (rows n m * L) := by
  sorry

theorem interval_service (d : Trace n) (ho : ∀ z, d (z, false) < d (z, true))
    (size : Fin n → ℕ) (S : Finset (Fin n)) (forced : Bool) (C : ℕ) :
    Service forced C 0 (events d size S) ↔
      PathFits d size S C ∧ (forced → ∀ t, spanning d size S t + size (d.symm t).1 ≤ C) := by
  sorry

theorem gap_tu {ι : Type} [DecidableEq ι] (forced : Bool) (u v : ι → ℕ) :
    (((gapMatrix forced u v).fromRows (1 : Matrix ι ι ℤ)).fromRows
      (-1 : Matrix ι ι ℤ)).IsTotallyUnimodular := by
  sorry

theorem state_bound {ι : Type} (live : Finset ι) (size : ι → ℕ) (C a : ℕ) (ha : 0 < a)
    (hs : ∀ z ∈ live, a ≤ size z) :
    (∀ S ∈ choices live size C, S.card ≤ C / a) ∧
      (choices live size C).card ≤ 2 ^ live.card ∧
      (choices live size C).card ≤ (C / a + 1) * (live.card + 1) ^ (C / a) := by
  sorry

theorem path (d : Trace n) (ho : ∀ z, d (z, false) < d (z, true))
    (size cost : Fin n → ℕ) (C K : ℕ) :
    (∃ S, Service false C 0 (events d size S) ∧ bill d cost S ≤ K) ↔
      Packs d size cost C (2 * (∑ z, cost z) - K) := by
  sorry

theorem profit_transfer (d : Trace n) (cost : Fin n → ℕ) (S T : Finset (Fin n))
    (r s : ℕ) (h : r * (∑ z ∈ T, cost z) ≤ (r + s) * (∑ z ∈ S, cost z)) :
    r * bill d cost S ≤ (r + s) * bill d cost T := by
  sorry

theorem root_checks (forced : Bool) (cap budget : ℤ) (trace : List (Request × ℕ))
    (load savings : LoadTree) (lp sp : ℕ)
    (hl : load.entries = (trace.map Prod.fst).flatMap (changes forced) ++ replicate lp 0)
    (hs : savings.entries =
      (trace.map fun r => if r.1.2.1 then (r.2 : ℤ) else 0) ++ replicate sp 0) :
    (load.summary.2 ≤ cap ∧ (trace.map fun r => (r.2 : ℤ)).sum - budget ≤ savings.summary.1) ↔
    (Service forced cap 0 (trace.map Prod.fst) ∧
      (trace.map fun r => if r.1.2.1 then 0 else (r.2 : ℤ)).sum ≤ budget) := by
  sorry

theorem level_bound (h : ℕ) :
    (∑ j ∈ Finset.range (h + 1), 2 ^ (h - j) * (j + 1) ^ 2) ≤ 12 * 2 ^ h := by
  sorry

theorem compress (B : ℤ) (hB : 0 < B) (w : Fin n → ℤ) :
    ∃ y : Fin n → ℤ, (∀ i, |y i| ≤ (2 * ((n : ℤ) + 2) * B) ^ (3 ^ (n + 1) : ℕ)) ∧
      ∀ z : Fin n → ℤ, (∀ i, |z i| ≤ B) →
        ((0 ≤ ∑ i, z i * w i) ↔ 0 ≤ ∑ i, z i * y i) ∧
        ((∑ i, z i * w i) ≤ 0 ↔ (∑ i, z i * y i) ≤ 0) := by
  sorry

theorem gate_unique {d : ℕ} (g : Gates d n) (x : Fin d → Bool) :
    ∃! y, gateClauses g x y := by
  sorry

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
  sorry

end Caching
