import RenewableSelfRevision.Heat.Port

/-! Squeeze at width one using comparisons at all nearby widths.
At the ceiling the upper limit is zero. No separate hitting-time or
endpoint-density theorem is needed. -/
noncomputable section
namespace RenewableSelfRevision.Heat
open Wiener RobinPass MeasureTheory Filter Topology Set
variable {σ τ x : ℝ}

theorem scalar_upper (hs : 0 < σ) (ht : 0 < τ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    survival (σ • X) L τ x ≤ u (σ^2) τ x := by
  apply ge_of_tendsto ((target_limit hs ht x).mono_left (nhdsWithin_le_nhds (s:=Ioi 1)))
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hp : 1 < w := hw
  rw [survival,← cap_eq]
  exact (measureReal_mono (cap_sub _ hp)).trans
    (upper_compare hs ht hx (zero_lt_one.trans hp) (hx'.trans hp.le))

theorem scalar_lower (hs : 0 < σ) (ht : 0 < τ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    u (σ^2) τ x ≤ strictSurvival (σ • X) L τ x := by
  rcases hx'.eq_or_lt with rfl | hx'
  · rw [u_wall]
    exact measureReal_nonneg
  apply le_of_tendsto ((target_limit hs ht x).mono_left (nhdsWithin_le_nhds (s:=Iio 1)))
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds hx')] with w h1 h2
  have hw : w < 1 := h1
  have hxw : x < w := h2
  obtain ⟨b,hb,hb'⟩ := exists_between hw
  exact (lower_compare hs ht hx (hx.trans_lt hxw) hxw.le hb).trans
    (measureReal_mono (cap_sub _ hb'))

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (R : E →L[ℝ] (Unit → ℝ)) (D : (ι → ℝ) →L[ℝ] E)

theorem scalar_test (hv : variance R D = σ^2) {A : Set C(Time τ,Unit → ℝ)}
    (ha : MeasurableSet A) :
    (window D τ).real (project R τ ⁻¹' A) =
      (window L τ).real (project (σ • X) τ ⁻¹' A) := by
  rw [Measure.real,Measure.real,← Measure.map_apply (project_continuous R τ).measurable ha,
    ← Measure.map_apply (project_continuous (σ • X) τ).measurable ha,
    project_window,project_window,window,window,scalar_law R D σ hv]

theorem strict_closed (hv : 0 < variance R D) (ht : 0 < τ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    strictSurvival R D τ x = u (variance R D) τ x ∧
      survival R D τ x = u (variance R D) τ x := by
  let σ := Real.sqrt (variance R D)
  have he : variance R D = σ^2 := (Real.sq_sqrt hv.le).symm
  have hs : 0 < σ := Real.sqrt_pos.mpr hv
  have hu : survival R D τ x ≤ u (variance R D) τ x := by
    rw [survival,scalar_test R D he
      (reflected_closed τ Service.box_geometry.compact.isClosed _).measurableSet,he]
    exact scalar_upper hs ht hx hx'
  have hl : u (variance R D) τ x ≤ strictSurvival R D τ x := by
    let J := ContinuousLinearMap.id ℝ (Unit → ℝ)
    have h := scalar_test R D he (loose_open J τ x 1).measurableSet
    rw [he]
    exact (scalar_lower hs ht hx hx').trans_eq h.symm
  have hm : strictSurvival R D τ x ≤ survival R D τ x := by
    rw [survival,← cap_eq]
    exact measureReal_mono (loose_sub R τ x 1)
  exact ⟨le_antisymm (hm.trans hu) hl,le_antisymm hu (hl.trans hm)⟩

theorem survival_eq (hv : 0 < variance R D) (ht : 0 < τ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    survival R D τ x = u (variance R D) τ x :=
  (strict_closed R D hv ht hx hx').2

theorem strict_eq (hv : 0 < variance R D) (ht : 0 < τ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    strictSurvival R D τ x = u (variance R D) τ x :=
  (strict_closed R D hv ht hx hx').1

theorem at_wall (hv : 0 < variance R D) (ht : 0 < τ) :
    survival R D τ 1 = 0 := by
  rw [survival_eq R D hv ht zero_le_one le_rfl,u_wall]

end RenewableSelfRevision.Heat
