import RenewableSelfRevision.HistoricalTransitionAudit.Bridge
import Mathlib.MeasureTheory.Integral.Layercake

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit.Flux
open Predictor Matrix MeasureTheory Set Real Finset HistoricalDynamics Filter Topology
open scoped Matrix Matrix.Norms.Operator Classical ENNReal NNReal
variable {S Ω : Type} [Fintype S] [MeasurableSpace Ω]
    {G : Matrix S S ℝ} {μ : S → Measure Ω} [∀ i, IsProbabilityMeasure (μ i)]
    {τ : Ω → ℝ≥0∞}
    (hm : Measurable τ) (hf : ∀ i, ∀ᵐ w ∂μ i,τ w ≠ ⊤)
    (hs : ∀ i,∀ t ≥ 0,(μ i).real {w | ENNReal.ofReal t < τ w} = ∑ j,flow G t i j)

include hm hf hs in
theorem vanishes (i : S) :
    Tendsto (fun n : ℕ => ∑ j,flow G n i j) atTop (𝓝 0) := by
  let L (n : ℕ) := {w | (n:ℝ≥0∞) < τ w}
  have hl (n : ℕ) : MeasurableSet (L n) := measurableSet_lt measurable_const hm
  have ha : Antitone L := by
    intro i j h w hw
    exact lt_of_le_of_lt (show (i:ℝ≥0∞) ≤ j from Nat.cast_le.mpr h) hw
  have hn : μ i (⋂ n,L n)=0 := by
    refine measure_mono_null ?_ (ae_iff.mp (hf i))
    intro w hw he
    obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt he
    exact hn.not_ge (le_of_lt (mem_iInter.mp hw n))
  have ht := tendsto_measure_iInter_atTop (μ:=μ i)
    (fun n => (hl n).nullMeasurableSet) ha ⟨0,measure_ne_top _ _⟩
  rw [hn] at ht
  have hu := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
  rw [ENNReal.toReal_zero] at hu
  refine hu.congr' ?_
  filter_upwards with n
  simpa only [ENNReal.ofReal_natCast] using hs i n (by positivity)

include hm hf hs in
theorem absorption (hk : Killed G) (i : S) :
    (∫⁻ w,τ w ∂μ i).toReal = ((-G)⁻¹ *ᵥ (fun _ => 1)) i := by
  obtain ⟨_,_,hu⟩ := contracts hk (vanishes hm hf hs)
  have he : (∫⁻ w,τ w ∂μ i) =
      ∫⁻ w,ENNReal.ofReal (τ w).toReal ∂μ i :=
    lintegral_congr_ae ((hf i).mono fun _ h => (ENNReal.ofReal_toReal h).symm)
  obtain ⟨hi,ha⟩ := HistoricalSignalAudit.Occupation.computed (regular G hu)
    hk i (fun _ => 1)
  have hv : 0 ≤ᶠ[ae (volume.restrict (Set.Ioi (0:ℝ)))]
      (fun t => (flow G t *ᵥ (fun _ => 1)) i) :=
    (ae_restrict_mem measurableSet_Ioi).mono (fun t ht =>
      sign hk (fun _ => zero_le_one) i t ht.le)
  rw [he,lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    hm.ennreal_toReal.aemeasurable,←ha,integral_eq_lintegral_of_nonneg_ae hv hi.1]
  apply congrArg ENNReal.toReal
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hc : {w | t < (τ w).toReal} =ᵐ[μ i] {w | ENNReal.ofReal t < τ w} := by
    filter_upwards [hf i] with w hw
    exact propext (ENNReal.ofReal_lt_iff_lt_toReal ht.le hw).symm
  rw [measure_congr hc,←ENNReal.ofReal_toReal (measure_ne_top (μ i) _),
    ←measureReal_def,hs i t ht.le]
  simp [mulVec,dotProduct]

end RenewableSelfRevision.HistoricalTransitionAudit.Flux
