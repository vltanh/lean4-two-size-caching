module

public import TwoSizeCaching.Steps

/-! # Routing gap variables to signed load changes and savings -/

@[expose] public section

namespace TwoSizeCaching.Net

variable {P N : ℕ} {page : Fin N → Fin P}

/-- A gap indexed by its starting request has a unique ending request. -/
theorem gap_endpoint (g : Gap page) : ∃! t, EndsAt page g t := by
  let s := Finset.univ.filter fun t => g.val < t ∧ page g.val = page t
  have hs : s.Nonempty := by
    obtain ⟨t, hp⟩ := (Finset.mem_filter.mp g.property).2
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
  obtain ⟨t, ht, hmin⟩ := s.exists_min_image id hs
  obtain ⟨hgt, heq⟩ := (Finset.mem_filter.mp ht).2
  have least (j) (hj : g.val < j) (he : page g.val = page j) : t ≤ j :=
    hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, he⟩)
  refine ⟨t, ⟨hgt, heq, ?_⟩, ?_⟩
  · exact fun j hj hjt h => hjt.not_ge (least j hj (heq.trans h.symm))
  · rintro j ⟨hj, he, h⟩
    exact le_antisymm (le_of_not_gt (fun hlt => h t hgt hlt (heq.symm.trans he))) (least j hj he)

private lemma same_start {g h : Gap page} {t : Fin N} (hg : EndsAt page g t)
    (hh : EndsAt page h t) : g = h := by
  apply Subtype.ext
  rcases lt_trichotomy g.val h.val with hlt | heq | hgt
  · exact (hg.2.2 _ hlt hh.1 hh.2.1).elim
  · exact heq
  · exact (hh.2.2 _ hgt hg.1 hg.2.1).elim

/-- A flag at a request is either the shared variable of its incident gap or zero. -/
private lemma flag (p : Gap page → Prop) [DecidablePred p]
    (unique : ∀ g h, p g → p h → g = h) :
    Has (inputs (Gap page))
      (fun x => decide (∃ g ∈ selectedGaps page x, p g)) := by
  by_cases hp : ∃ g, p g
  · obtain ⟨g, hg⟩ := hp
    refine .inl ⟨g, ?_⟩
    funext x
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    constructor
    · exact fun h => ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, hg⟩
    · rintro ⟨i, hi, h⟩
      rw [unique g i hg h]
      exact (Finset.mem_filter.mp hi).2
  · refine .inr ⟨false, ?_⟩
    funext x
    exact decide_eq_false_iff_not.mpr fun ⟨g, _, hg⟩ => hp ⟨g, hg⟩

/-- **Theorem 6** (`thm:upper`). Trace order gives a list of signed changes and
a list of savings controlled by the same gap variables. -/
theorem gap_steps {P N d : ℕ} (page : Fin N → Fin P) (kind : Fin P → Fin d)
    (size cost : Fin d → ℕ) (forced : Bool) :
    ∃ (loads saves : List (Step (Gap page → Bool) d)) (total : ℤ),
      loads.length ≤ 4 * N ∧ saves.length ≤ 4 * N ∧
      (∀ e ∈ loads ++ saves, Has (inputs (Gap page)) e.bit) ∧
      ∀ x : Gap page → Bool,
        let rs := gapTrace page kind size cost (selectedGaps page x)
        loads.map (Step.value size x) = (rs.map Prod.fst).flatMap (changes forced) ∧
        saves.map (Step.value cost x) = (rs.map fun r => if r.1.2.1 then (r.2 : ℤ) else 0) ∧
        (rs.map fun r => (r.2 : ℤ)).sum = total := by
  let tag := fun t => kind (page t)
  let hit := fun t x => incoming page (selectedGaps page x) t
  let keep := fun t x => outgoing page (selectedGaps page x) t
  have hh (t : Fin N) : Has (inputs (Gap page)) (hit t) :=
    flag (fun g => EndsAt page g t) (fun _ _ => same_start)
  have hk (t : Fin N) : Has (inputs (Gap page)) (keep t) :=
    flag (fun g => g.val = t) (fun _ _ h h' => Subtype.ext (h.trans h'.symm))
  let load (t : Fin N) : List (Step (Gap page → Bool) d) :=
    [⟨tag t, false, hit t⟩] ++
      (if forced then [⟨tag t, true, fun _ => true⟩, ⟨tag t, false, fun _ => true⟩] else []) ++
      [⟨tag t, true, keep t⟩]
  let save (t : Fin N) : Step (Gap page → Bool) d := ⟨tag t, true, hit t⟩
  refine ⟨(List.finRange N).flatMap load, (List.finRange N).map save,
    ((List.finRange N).map fun t => (cost (tag t) : ℤ)).sum, ?_, ?_, ?_, ?_⟩
  · cases forced <;>
      simp [List.length_flatMap, load, List.map_const', List.sum_replicate, Nat.mul_comm]
    omega
  · simp only [List.length_map, List.length_finRange]
    omega
  · rw [List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map]
    refine ⟨?_, fun t _ => hh t⟩
    intro t _
    cases forced <;> simp [load, hh t, hk t, constant]
  · intro x
    cases forced <;>
      simp [gapTrace, List.ofFn_eq_map, List.map_flatMap, List.flatMap_map, List.map_map,
        Function.comp_def, load, save, Step.value, changes, tag, hit, keep]

end TwoSizeCaching.Net
