import RenewableSelfRevision.HistoricalTransitionAudit.Transient

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit.Flux
open Predictor Matrix MeasureTheory Set Real Finset HistoricalDynamics Filter Topology
open scoped Matrix Matrix.Norms.Operator Classical ENNReal NNReal
variable {S Y : Type} [Fintype S] [Fintype Y]
    {G : Matrix S S ℝ} {B : Matrix S Y ℝ} {i : S}
    {ρ : Measure ℝ} [IsFiniteMeasure ρ] {r : Y → ℝ} {v : S → ℝ}

def density (G : Matrix S S ℝ) (i : S) (v : S → ℝ) (t : ℝ) :=
  ENNReal.ofReal ((flow G t *ᵥ v) i)

theorem measured (G : Matrix S S ℝ) (i : S) (v : S → ℝ) :
    Measurable (density G i v) := by
  have hc : Continuous (flow G) := continuous_iff_continuousAt.mpr
    (fun t => (backward G t).continuousAt)
  exact ((row v i).continuous.comp hc).measurable.ennreal_ofReal

theorem law (hk : Killed G) (hv : ∀ j,0 ≤ v j)
    (hz : ∀ t < 0,ρ (Iic t)=0)
    (hh : ∀ t ≥ 0,ρ.real (Iic t)=∫ u in (0:ℝ)..t,(flow G u *ᵥ v) i) :
    ρ = (volume.restrict (Ioi 0)).withDensity (density G i v) := by
  apply Measure.ext_of_Iic
  intro t
  rw [withDensity_apply _ measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    inter_comm,Ioi_inter_Iic]
  rcases le_or_gt 0 t with ht|ht
  · have hc : Continuous (flow G) := continuous_iff_continuousAt.mpr
      (fun t => (backward G t).continuousAt)
    have hu : Continuous (fun t => (flow G t *ᵥ v) i) := (row v i).continuous.comp hc
    rw [←ENNReal.ofReal_toReal (measure_ne_top ρ (Iic t)),←measureReal_def,hh t ht,
      intervalIntegral.integral_of_le ht]
    exact ofReal_integral_eq_lintegral_ofReal
      (hu.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      ((ae_restrict_mem measurableSet_Ioc).mono (fun u hu => sign hk hv i u hu.1.le))
  simp [hz t ht,Set.Ioc_eq_empty_of_le ht.le]

omit [Fintype S] in
theorem vector (hb : ∀ j y,0 ≤ B j y) (hr : ∀ y,0 ≤ r y) :
    ∀ j,0 ≤ (B *ᵥ r) j :=
  fun j => sum_nonneg fun y _ => mul_nonneg (hb j y) (hr y)

theorem scored (hk : Killed G) (hb : ∀ j y,0 ≤ B j y) (hr : ∀ y,0 ≤ r y)
    (hz : ∀ t < 0,ρ (Iic t)=0)
    (hh : ∀ t ≥ 0,ρ.real (Iic t)=∑ y,flow (extended G B) t (.inl i) (.inr y)*r y) :
    ρ = (volume.restrict (Ioi 0)).withDensity (density G i (B *ᵥ r)) :=
  law hk (vector hb hr) hz (fun t ht => (hh t ht).trans (scores G B t i r))

omit [IsFiniteMeasure ρ] in
theorem mass (hk : Killed G) (hv : ∀ j,0 ≤ v j) (hq : IsUnit (-G).det)
    (hl : ρ = (volume.restrict (Ioi 0)).withDensity (density G i v)) :
    ρ.real Set.univ = ((-G)⁻¹ *ᵥ v) i := by
  obtain ⟨hi,he⟩ := HistoricalSignalAudit.Occupation.computed hq hk i v
  rw [measureReal_def,hl,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,←he,
    integral_eq_lintegral_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioi).mono
      (fun t ht => sign hk hv i t ht.le)) hi.1]
  rfl

variable [Nonempty S]

omit [IsFiniteMeasure ρ] in
theorem firstMoment (hk : Killed G) (hv : ∀ j,0 ≤ v j)
    (ht : ∀ i,Tendsto (fun n : ℕ => ∑ j,flow G n i j) atTop (𝓝 0))
    (hl : ρ = (volume.restrict (Ioi 0)).withDensity (density G i v)) :
    (∫⁻ t, ENNReal.ofReal t ∂ρ) = ENNReal.ofReal (((-G)⁻¹ ^ 2 *ᵥ v) i) := by
  obtain ⟨T,hT,h⟩ := contracts hk ht
  rw [hl,lintegral_withDensity_eq_lintegral_mul _ (measured _ _ _)
    ENNReal.continuous_ofReal.measurable,←weighted hk hT h hv i]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t hu
  simp only [Pi.mul_apply,density,ENNReal.ofReal_mul hu.le,mul_comm]

end RenewableSelfRevision.HistoricalTransitionAudit.Flux
