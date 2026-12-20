import RenewableSelfRevision.Family.Reward
noncomputable section
namespace RenewableSelfRevision.Family
open Predictor MeasureTheory Filter Set Finset
open scoped Matrix.Norms.Operator Classical
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {N : Ω → ℕ} {S : ℕ → Set Ω} {r : ℝ}

theorem tick_total (hN : Measurable N) {E : ℕ → Set Ω} (hE : ∀ i, MeasurableSet (E i))
    (h : ∀ᵐ w ∂μ, HasSum (fun i => (E i).indicator (1 : Ω → ℝ) w) (N w:ℝ))
    (he : HasSum (fun i => μ.real (E i)) r) :
    Integrable (fun z => (N z:ℝ)) μ ∧ mean μ N = r := by
  have hn : (0:Ω → ℝ) ≤ᵐ[μ] (fun w => (N w:ℝ)) := Eventually.of_forall fun _ => Nat.cast_nonneg _
  have hm : AEStronglyMeasurable (fun z => (N z:ℝ)) μ := ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp hN).aestronglyMeasurable
  have ht : (∫⁻ w, ENNReal.ofReal (N w:ℝ) ∂μ) = ENNReal.ofReal r := by
    have hc : (fun w => ENNReal.ofReal (N w:ℝ)) =ᵐ[μ]
        fun w => ∑' n, (E n).indicator (1 : Ω → ENNReal) w := by
      filter_upwards [h] with w hw
      rw [←hw.tsum_eq,ENNReal.ofReal_tsum_of_nonneg _ hw.summable]
      · apply tsum_congr; intro n;by_cases he' : w ∈ E n <;>simp [he']
      intro n
      by_cases he' : w ∈ E n <;>simp [he']
    rw [lintegral_congr_ae hc,lintegral_tsum (f:=fun i => (E i).indicator (1 : Ω → ENNReal)) (fun n => (measurable_const.indicator (hE n)).aemeasurable),
      ←he.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) he.summable]
    apply tsum_congr
    intro n
    rw [lintegral_indicator_one (hE n),measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)]
  refine ⟨⟨hm,(hasFiniteIntegral_iff_ofReal hn).mpr (ht.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [mean,integral_eq_lintegral_of_nonneg_ae hn hm,ht,ENNReal.toReal_ofReal]
  exact ge_of_tendsto' he fun s => sum_nonneg fun _ _ => measureReal_nonneg

end RenewableSelfRevision.Family
