import RenewableSelfRevision.HistoricalDynamics.FieldLaw

noncomputable section
namespace RenewableSelfRevision.HistoricalDynamics.Fields
open Filter Topology MeasureTheory Real
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem integrableSeries (f : ℕ → Ω → ℝ) (hi : ∀ i, Integrable (f i) μ)
    (hs : Summable fun i => ∫ ω, ‖f i ω‖ ∂μ) :
    ∀ᵐ ω ∂μ, Summable (fun i => f i ω) := by
  have he (i : ℕ) : ∫⁻ ω, ‖f i ω‖ₑ ∂μ = ‖∫ ω, ‖f i ω‖ ∂μ‖ₑ := by
    dsimp [enorm]
    rw [lintegral_coe_eq_integral _ (hi i).norm, ENNReal.coe_nnreal_eq, coe_nnnorm,
      Real.norm_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
    simp only [coe_nnnorm,Real.norm_eq_abs]
  have hm (i : ℕ) : AEMeasurable (fun ω => ‖f i ω‖ₑ) μ := (hi i).1.enorm
  have hh : ∫⁻ ω, ∑' i, ‖f i ω‖ₑ ∂μ ≠ ⊤ := by
    rw [lintegral_tsum hm,funext he]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hs.abs)
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) hh] with ω hω
  exact (ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hω.ne).of_norm

def deviation (A : Ω → ℝ → ℝ) (L : ℝ) (n : ℕ) (ω : Ω) :=
  (A ω ((n:ℝ)^2) / (n:ℝ)^2 - L)^2

theorem average (A : Ω → ℝ → ℝ) (hA : ∀ᵐ ω ∂μ, Monotone (A ω)) {L C : ℝ}
    (hi : ∀ n, Integrable (deviation A L n) μ)
    (hv : ∀ n : ℕ, 0 < n → (∫ ω, deviation A L n ω ∂μ) ≤ C/(n:ℝ)^2) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => A ω t / t) atTop (𝓝 L) := by
  have hs : Summable fun i => ∫ ω, ‖deviation A L i ω‖ ∂μ := by
    have hu := (Real.summable_nat_pow_inv.mpr (by decide : 1 < (2:ℕ))).mul_left C
    apply Summable.of_norm_bounded_eventually_nat hu
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), ← div_eq_mul_inv]
    simp only [deviation,Real.norm_of_nonneg (sq_nonneg _)]
    exact hv n hn
  filter_upwards [hA,integrableSeries _ hi hs] with ω ha hh
  apply squares ha
  have hu := hh.tendsto_atTop_zero.sqrt
  simp only [deviation, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at hu
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hu

end RenewableSelfRevision.HistoricalDynamics.Fields
