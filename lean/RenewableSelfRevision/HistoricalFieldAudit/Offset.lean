import RenewableSelfRevision.HistoricalFieldAudit.Moment
import RenewableSelfRevision.HistoricalFieldAudit.Uniform

/-! Deterministic estimates valid simultaneously for all bounded phase histories. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal
open HistoricalDynamics.Fields

variable {ι : Type*} [Fintype ι]

theorem vector_offset (m : ι → Mode) (f : ℝ → ι → ℝ)
    {c h : ℝ} (hc : 0 ≤ c) (hh : 0 ≤ h)
    (hf : ∀ s ∈ Ioc 0 h, ∑ i, f s i ^2 ≤ c^2) :
    let U : EuclideanSpace ℝ ι :=
      ∫ s in Ioc 0 h, WithLp.toLp 2 (fun i => exp (-(m i).a * (h-s)) * f s i)
    ∑ i, (U i)^2 ≤ h^2 * c^2 := by
  let G (s : ℝ) : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 (fun i => exp (-(m i).a * (h-s)) * f s i)
  have he (v : EuclideanSpace ℝ ι) : ‖v‖^2 = ∑ i, v i^2 := by
    simp [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs]
  have hg (s : ℝ) (hs : s ∈ Ioc 0 h) : ‖G s‖ ≤ c := by
    apply le_of_sq_le_sq _ hc
    rw [he]
    refine (Finset.sum_le_sum (fun i _ => ?_)).trans (hf s hs)
    change (exp (-(m i).a * (h-s)) * f s i)^2 ≤ _
    rw [mul_pow]
    have h1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (m i).ha.le) (sub_nonneg.mpr hs.2))
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (exp_pos _).le h1)
  have hu := norm_setIntegral_le_of_norm_le_const (μ:=volume) (measure_Ioc_lt_top ..) hg
  rw [volume_real_Ioc,sub_zero,max_eq_left hh] at hu
  dsimp only
  rw [← he,← mul_pow,mul_comm h c]
  exact pow_le_pow_left₀ (norm_nonneg _) hu _

theorem scalar_offset (m : Mode) (f : ℝ → ℝ)
    {c h : ℝ} (hc : 0 ≤ c) (hh : 0 ≤ h) (hf : ∀ s ∈ Ioc 0 h, |f s| ≤ c)
    (hi : IntegrableOn (fun s => exp (-m.a * (h-s)) * f s) (Ioc 0 h)) :
    |∫ s in Ioc 0 h, exp (-m.a * (h-s)) * f s| ≤ c/m.a := by
  have ha := m.ha
  have e : (∫ s in Ioc 0 h, exp (-m.a * (h-s))) ≤ 1/m.a := by
    rw [← intervalIntegral.integral_of_le hh,
      intervalIntegral.integral_comp_sub_left (fun t => exp (-m.a*t)),sub_self,sub_zero,
      intervalIntegral.integral_comp_mul_left exp (neg_ne_zero.mpr ha.ne'),
      integral_exp,mul_zero,exp_zero,smul_eq_mul]
    field_simp
    linarith [exp_pos (-(m.a*h))]
  have hg : IntegrableOn (fun s => c * exp (-m.a * (h-s))) (Ioc 0 h) :=
    (show Continuous (fun s => c * exp (-m.a * (h-s))) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on hi.abs hg
    measurableSet_Ioc fun t ht => ?_).trans ?_)
  · rw [abs_mul,abs_of_pos (exp_pos _),mul_comm]
    exact mul_le_mul_of_nonneg_right (hf t ht) (exp_pos _).le
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left e hc).trans (le_of_eq (by ring))

theorem stationary_lower {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
    {V f : A → ℝ} (hv : ∀ x, 0 ≤ V x) (hi : Integrable V μ)
    {K b : ℝ} (hk : 0 < K) (hb : 0 ≤ b) (hm : (∫ x, V x ∂μ) ≤ K) (hf : Test f)
    (he : ∀ x, V x ≤ 2*K → b ≤ f x) :
    b/2 ≤ ∫ x, f x ∂μ := by
  have hu (x) : b - (b/(2*K))*V x ≤ f x := by
    by_cases h : V x ≤ 2*K
    · exact (sub_le_self _ (mul_nonneg (by positivity) (hv _))).trans (he x h)
    have h1 := mul_le_mul_of_nonneg_left (le_of_not_ge h) (show 0 ≤ b/(2*K) by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at h1
    exact (sub_nonpos.mpr h1).trans (hf.2 x).1
  have h := integral_mono ((integrable_const b).sub (hi.const_mul (b/(2*K)))) (hf.int μ) hu
  rw [integral_sub' (integrable_const _) (hi.const_mul _),integral_const_mul,integral_const,
    measureReal_univ_eq_one,one_smul] at h
  have e : b/(2*K)*K = b/2 := by field_simp
  linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ b/(2*K) by positivity)]

end RenewableSelfRevision.HistoricalFieldAudit
