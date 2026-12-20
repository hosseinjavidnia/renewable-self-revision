import RenewableSelfRevision.Supply.ResetTest

noncomputable section
namespace RenewableSelfRevision.Supply.Family
open Finset Matrix Relation Sparse Filter Topology
open scoped Classical
variable {T : Type} [Fintype T] (D : Family T) {z t R : ℝ}

theorem primary_le (M : ℕ) : D.primary M ≤ D.rate :=
  le_csSup (show BddAbove (Set.range D.primary) from
    ⟨1,Set.forall_mem_range.mpr D.bound⟩) (Set.mem_range_self M)

theorem quiet_le (M : ℕ) : D.quiet M ≤ D.d₀ :=
  le_csSup (show BddAbove (Set.range D.quiet) from
    ⟨1,Set.forall_mem_range.mpr fun M => (D.chart M).floor.trans (D.bound M)⟩)
    (Set.mem_range_self M)

theorem d₀_nn : 0 ≤ D.d₀ := (peak_nn _ _).trans (D.quiet_le 0)

theorem d₀_le : D.d₀ ≤ D.rate :=
  csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr
    fun M => (D.chart M).floor.trans (D.primary_le M))

theorem test_le (ht : t ∈ D.tests) : t ≤ D.rate := by
  rcases ht with rfl|⟨hp,hh⟩
  · exact D.d₀_nn.trans D.d₀_le
  obtain ⟨M,hM⟩ := D.realize hp hh
  exact hM.trans (D.primary_le _)

theorem witnessed (ht : t ∈ D.tests) : t ≤ D.d₁ :=
  le_csSup (show BddAbove D.tests from ⟨_,fun _ h => D.test_le h⟩) ht

theorem d₁_nn : 0 ≤ D.d₁ := D.witnessed (Or.inl rfl)

theorem d₁_le : D.d₁ ≤ D.rate := csSup_le ⟨0,Or.inl rfl⟩ (fun _ h => D.test_le h)

theorem strict (ht : D.d₀ < t) (h : t < D.rate) : D.passes t⁻¹ := by
  have hex : ∃ M, t < D.primary M := by
    by_contra! h'
    exact h.not_ge (csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr h'))
  obtain ⟨M,hM⟩ := hex
  exact D.certify (D.d₀_nn.trans_lt ht) ((D.quiet_le M).trans_lt ht) hM

theorem formula : D.rate = max D.d₀ D.d₁ := by
  refine le_antisymm ?_ (max_le D.d₀_le D.d₁_le)
  by_contra! h
  obtain ⟨t,ht,ht'⟩ := exists_between h
  obtain ⟨ha,hb⟩ := max_lt_iff.mp ht
  exact hb.not_ge (D.witnessed (Or.inr ⟨D.d₀_nn.trans_lt ha,D.strict ha ht'⟩))

theorem retained (hr : 0 < R) (hu : D.rate ≤ R) :
    D.rate = R ↔ D.d₀ = R ∨ ∀ z, R⁻¹ < z → D.passes z := by
  constructor
  · intro h
    rcases (D.d₀_le.trans hu).eq_or_lt with he|hl
    · exact Or.inl he
    right
    intro z hz
    have hz' := (inv_pos.mpr hr).trans hz
    have ht : z⁻¹ < R := by rwa [inv_lt_comm₀ hz' hr]
    obtain ⟨t,ht,ht'⟩ := exists_between (max_lt hl ht)
    obtain ⟨ha,hb⟩ := max_lt_iff.mp ht
    have hp := D.d₀_nn.trans_lt ha
    exact D.implies (inv_pos.mpr hp).le ((inv_lt_comm₀ hp hz').mpr hb).le
      (D.strict ha (ht'.trans_eq h.symm))
  rintro (he|hh)
  · exact le_antisymm hu (he ▸ D.d₀_le)
  refine le_antisymm hu ?_
  by_contra! h
  obtain ⟨t,ht,ht'⟩ := exists_between h
  have hp := (D.d₀_nn.trans D.d₀_le).trans_lt ht
  exact ht.not_ge (D.test_le (Or.inr ⟨hp,hh _ (by simpa only [one_div] using one_div_lt_one_div_of_lt hp ht')⟩))

theorem zero : D.rate = 0 ↔ (∀ M, D.quiet M = 0) ∧ ∀ z, 0 < z → ¬D.passes z := by
  constructor
  · intro h
    refine ⟨fun M => le_antisymm (((D.quiet_le M).trans D.d₀_le).trans_eq h) (peak_nn _ _),?_⟩
    intro z hz hh
    have hp := inv_pos.mpr hz
    exact hp.not_ge ((D.test_le (t:=z⁻¹) (Or.inr ⟨hp,by rwa [inv_inv]⟩)).trans_eq h)
  rintro ⟨h,hh⟩
  have hd : D.d₀ ≤ 0 := csSup_le (Set.range_nonempty _)
    (Set.forall_mem_range.mpr fun M => (h M).le)
  refine le_antisymm ?_ (D.d₀_nn.trans D.d₀_le)
  rw [D.formula]
  refine max_le hd (csSup_le ⟨0,Or.inl rfl⟩ ?_)
  rintro x (rfl|⟨hx,he⟩)
  · exact le_rfl
  exact absurd he (hh _ (inv_pos.mpr hx))

end RenewableSelfRevision.Supply.Family
