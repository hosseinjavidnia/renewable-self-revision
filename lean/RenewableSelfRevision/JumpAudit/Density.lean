import RenewableSelfRevision.JumpAudit.Flux
noncomputable section
namespace RenewableSelfRevision.JumpAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical
open Kinetic Predictor
open scoped Matrix Matrix.Norms.Operator
variable {S : Type*} [Fintype S] {Q : Mat S} {L : ℝ → Mat S} {t : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Set Ω} {τ : Ω → ℝ} {f : ℝ → ℝ}

def sublaw (μ : Measure Ω) (A : Set Ω) (τ : Ω → ℝ) :=
  (μ.restrict A).map τ

theorem sublaw_prob (ht : Measurable τ) {s : Set ℝ} (hs : MeasurableSet s) :
    sublaw μ A τ s = μ (A ∩ τ ⁻¹' s) := by
  rw [sublaw,Measure.map_apply ht hs, Measure.restrict_apply (hs.preimage ht), inter_comm]

def clock (f : ℝ → ℝ) := (volume.restrict (Ioi 0)).withDensity (fun t => ENNReal.ofReal (f t))

theorem density_cdf (hf : Continuous f) (hn : ∀ s, 0 ≤ s → 0 ≤ f s) (h : 0 ≤ t) :
    clock f (Iic t) = ENNReal.ofReal (∫ s in (0:ℝ)..t, f s) := by
  rw [clock,withDensity_apply _ measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    inter_comm,Ioi_inter_Iic, intervalIntegral.integral_of_le h,
    ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs => hn _ (le_of_lt hs.1))]

theorem identifies [IsFiniteMeasure μ] (ht : Measurable τ) (hp : ∀ w ∈ A, 0 ≤ τ w)
    (hf : Continuous f) (hn : ∀ s, 0 ≤ s → 0 ≤ f s)
    (he : ∀ t, 0 ≤ t → μ.real (A ∩ τ ⁻¹' Iic t) = ∫ s in (0:ℝ)..t, f s) :
    sublaw μ A τ = clock f := by
  haveI : IsFiniteMeasure (sublaw μ A τ) := by unfold sublaw; infer_instance
  apply Measure.ext_of_Iic
  intro t
  rw [sublaw_prob ht measurableSet_Iic]
  rcases le_or_gt 0 t with hh|hh
  · rw [density_cdf hf hn hh,←he _ hh,measureReal_def,ENNReal.ofReal_toReal
      (measure_ne_top μ _)]
  have heq : A ∩ τ ⁻¹' Iic t = ∅ := eq_empty_of_forall_notMem
    (fun w h => hh.not_ge ((hp w h.1).trans h.2))
  rw [heq,measure_empty,clock,withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioi_inter_Iic,Ioc_eq_empty_of_le hh.le,
    setLIntegral_empty]

theorem moment (ht : Measurable τ) (hf : Continuous f)
    (h : sublaw μ A τ = clock f) :
    (∫⁻ w in A, ENNReal.ofReal (τ w) ∂μ) =
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * f t) := by
  rw [←lintegral_map ENNReal.measurable_ofReal ht,←sublaw,h,clock,
    lintegral_withDensity_eq_lintegral_mul _ (show Measurable (fun t => ENNReal.ofReal (f t)) from ENNReal.measurable_ofReal.comp hf.measurable)
      ENNReal.measurable_ofReal]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp [ENNReal.ofReal_mul (le_of_lt ht),mul_comm]
end RenewableSelfRevision.JumpAudit
