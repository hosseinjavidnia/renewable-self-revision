import RenewableSelfRevision.Boundary.Wait

/-! Any number of active clocks, including none. A clock with zero rate
is inactive irrespective of its auxiliary sampled coordinate. -/
noncomputable section
namespace RenewableSelfRevision.Boundary.Clock
open MeasureTheory Set Real Finset

variable {n : ℕ} (a : Fin (n+1) → ℝ) (j : Fin (n+1)) (t : ℝ)

theorem winning (x : Fin (n+1) → ℝ) :
    x ∈ winner a j t ↔ 0 < a j ∧ x j ≤ t ∧
      ∀ i, i ≠ j → 0 < a i → x j < x i := by
  by_cases h : 0 < a j
  · rw [winner,if_pos h,Set.mem_preimage,first_iff, and_iff_right h]
    change (x j ≤ t ∧ ∀ i, 0 < a (j.succAbove i) → x j < x (j.succAbove i)) ↔ _
    refine and_congr_right (fun _ => ⟨?_,?_⟩)
    · intro he i hi
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hi
      exact he k
    exact fun he i => he _ (j.succAbove_ne i)
  simp [winner,h]

theorem disjoint {i : Fin (n+1)} (h : i ≠ j) :
    Disjoint (winner a i t) (winner a j t) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rw [winning] at hx hy
  exact (hx.2.2 _ h.symm hy.1).not_ge (hy.2.2 _ h hx.1).le

theorem absent : Disjoint (none a t) (winner a j t) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rw [winning] at hy
  exact (hx j (Set.mem_univ _) hy.1).not_ge hy.2.1

theorem partition (ha : ∀ i, 0 ≤ a i) (ht : 0 ≤ t) :
    (clocks a).real (none a t) + ∑ i, (clocks a).real (winner a i t) = 1 := by
  simp only [gain a _ ha ht,no_event_real ha ht,← Finset.sum_mul,← Finset.sum_div]
  by_cases h : (∑ i, a i) = 0
  · simp [h]
  rw [div_self h]
  ring

theorem measurable_winner : MeasurableSet (winner a j t) := by
  unfold winner
  split
  · exact (measurable _ _).preimage (MeasurableEquiv.measurable _)
  exact MeasurableSet.empty

theorem exhaustive (ha : ∀ i, 0 ≤ a i) (ht : 0 ≤ t) :
    (clocks a).real (none a t ∪ ⋃ i, winner a i t) = 1 := by
  have hd : Disjoint (none a t) (⋃ i, winner a i t) :=
    Set.disjoint_iUnion_right.mpr (fun i => absent a i t)
  rw [measureReal_union hd (MeasurableSet.iUnion (fun i => measurable_winner a i t)),
    measureReal_iUnion_fintype (fun _ _ h => disjoint a _ t h)
      (fun i => measurable_winner a i t),partition a t ha ht]

end RenewableSelfRevision.Boundary.Clock
