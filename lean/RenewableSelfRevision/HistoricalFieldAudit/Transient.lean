import RenewableSelfRevision.HistoricalFieldAudit.Ergodic

/-! Any exponentially decaying discrepancy between two bounded clocks vanishes in the rate. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real

variable {A : Type*} [MeasurableSpace A] {μ : Measure A}

theorem transient {f g : A → ℝ → ℝ} (hf : Test (Function.uncurry f))
    (hg : Test (Function.uncurry g)) {β C : ℝ} (hb : 0 < β) (hc : 0 ≤ C)
    (h : ∀ x t, 0 ≤ t → |f x t - g x t| ≤ C * exp (-β*t)) (x : A) (T : ℝ) :
    |occupation f x T - occupation g x T| ≤ C/β := by
  by_cases ht : 0 ≤ T
  · have hi : IntegrableOn (fun t => C * exp (-β*t)) (Ioc 0 T) :=
      (show Continuous (fun t => C * exp (-β*t)) by fun_prop).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hu : (∫ t in Ioc 0 T, exp (-β*t)) ≤ 1/β := by
      rw [← intervalIntegral.integral_of_le ht,intervalIntegral.integral_comp_mul_left exp
        (neg_ne_zero.mpr hb.ne'),integral_exp,mul_zero,exp_zero,smul_eq_mul]
      field_simp
      linarith [exp_pos (-(β*T))]
    unfold occupation
    rw [← integral_sub ((section_test hf x).int _) ((section_test hg x).int _)]
    refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on
      (((section_test hf x).int _).sub ((section_test hg x).int _)).abs hi measurableSet_Ioc
      (fun t htt => h x t htt.1.le)).trans ?_)
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hu hc).trans_eq (by ring)
  simpa [occupation,Ioc_eq_empty (not_lt.mpr (le_of_not_ge ht))] using div_nonneg hc hb.le

theorem transfer {f g : A → ℝ → ℝ} (hf : Test (Function.uncurry f))
    (hg : Test (Function.uncurry g)) {β C L : ℝ} (hb : 0 < β) (hc : 0 ≤ C)
    (h : ∀ x t, 0 ≤ t → |f x t - g x t| ≤ C * exp (-β*t))
    (hl : ∀ᵐ x ∂μ, Tendsto (fun t => occupation g x t / t) atTop (𝓝 L)) :
    ∀ᵐ x ∂μ, Tendsto (fun t => occupation f x t / t) atTop (𝓝 L) := by
  filter_upwards [hl] with x hx
  have he : Tendsto (fun t => occupation f x t / t - occupation g x t / t)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop (a:=C/β) tendsto_id)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [Real.norm_eq_abs,← sub_div,abs_div,abs_of_pos ht]
    exact div_le_div_of_nonneg_right (transient hf hg hb hc h x t) ht.le
  simpa only [sub_add_cancel,zero_add] using he.add hx

end RenewableSelfRevision.HistoricalFieldAudit
