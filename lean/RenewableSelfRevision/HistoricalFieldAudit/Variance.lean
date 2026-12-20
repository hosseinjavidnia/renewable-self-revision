import RenewableSelfRevision.HistoricalFieldAudit.Stationary
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Continuous-time variance of a bounded additive functional, without stationarity. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldAudit
open MeasureTheory Filter Set Topology Real

theorem exp_lag {a T s : ℝ} (ha : 0 < a) (hs : s ∈ Ioc 0 T) :
    (∫ t in Ioc 0 T, exp (-a*|t-s|)) ≤ 2/a := by
  have h (u : ℝ) : (∫ t in (0:ℝ)..u, exp (-a*t)) ≤ 1/a := by
    rw [intervalIntegral.integral_comp_mul_left exp (neg_ne_zero.mpr ha.ne'),
      integral_exp,mul_zero,exp_zero,smul_eq_mul]
    field_simp
    linarith [exp_pos (-(a*u))]
  have hc : Continuous (fun t => exp (-a * |t-s|)) := by fun_prop
  rw [← intervalIntegral.integral_of_le (hs.1.le.trans hs.2),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ:=volume) 0 s) (hc.intervalIntegrable s T)]
  have hl : (∫ t in (0:ℝ)..s, exp (-a*|t-s|)) ≤ 1/a := by
    have e : (∫ t in (0:ℝ)..s, exp (-a*|t-s|)) = ∫ t in (0:ℝ)..s, exp (-a*(s-t)) :=
      intervalIntegral.integral_congr (fun t ht => by
        rw [uIcc_of_le hs.1.le] at ht
        rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht.2)])
    rw [e,intervalIntegral.integral_comp_sub_left (fun t => exp (-a*t)),sub_zero,sub_self]
    exact h _
  have hr : (∫ t in s..T, exp (-a*|t-s|)) ≤ 1/a := by
    have e : (∫ t in s..T, exp (-a*|t-s|)) = ∫ t in s..T, exp (-a*(t-s)) :=
      intervalIntegral.integral_congr (fun t ht => by
        rw [uIcc_of_le hs.2] at ht
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1)])
    rw [e,intervalIntegral.integral_comp_sub_right (fun t => exp (-a*t)),sub_self]
    exact h _
  rw [show 2/a = 1/a + 1/a by ring]
  exact add_le_add hl hr

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
    {F : A → ℝ → ℝ}

theorem variance_bound (hm : Measurable (Function.uncurry F)) (hb : ∀ x t, |F x t| ≤ 1)
    {C a T : ℝ} (hc : 0 ≤ C) (ha : 0 < a) (ht : 0 ≤ T)
    (h : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      (∫ x, F x s * F x t ∂μ) ≤ C * exp (-a*(t-s))) :
    (∫ x, (∫ t in Ioc 0 T, F x t)^2 ∂μ) ≤ T * (C * (2/a)) := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 T)
  let G (x : A) (p : ℝ × ℝ) := F x p.1 * F x p.2
  have hmG : Measurable (Function.uncurry G) :=
    (hm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hi : Integrable (Function.uncurry G) (μ.prod (ν.prod ν)) := by
    refine (integrable_const 1).mono' hmG.aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_mul _ _).le.trans
      ((mul_le_mul (hb ..) (hb ..) (abs_nonneg _) zero_le_one).trans (one_mul _).le)
  have he (x : A) : (∫ t in Ioc 0 T, F x t)^2 = ∫ p, G x p ∂ν.prod ν := by
    rw [sq]
    exact (integral_prod_mul (F x) (F x)).symm
  simp_rw [he]
  rw [integral_integral_swap hi,integral_prod (fun p => ∫ x, G x p ∂μ) hi.integral_prod_right]
  let H (s t : ℝ) := ∫ x, F x s * F x t ∂μ
  have hhi (s : ℝ) : Integrable (H s) ν := by
    let J (x : A) (t : ℝ) := F x s * F x t
    have hmj : Measurable (Function.uncurry J) :=
      (hm.comp (measurable_fst.prodMk measurable_const)).mul hm
    have hj : Integrable (Function.uncurry J) (μ.prod ν) := by
      refine (integrable_const 1).mono' hmj.aestronglyMeasurable
        (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs]
      exact (abs_mul _ _).le.trans
        ((mul_le_mul (hb ..) (hb ..) (abs_nonneg _) zero_le_one).trans (one_mul _).le)
    exact hj.integral_prod_right
  have hst (s : ℝ) (hs : s ∈ Ioc 0 T) : (∫ t, H s t ∂ν) ≤ C * (2/a) := by
    have hg : Integrable (fun t => C * exp (-a * |t-s|)) ν :=
      (show Continuous (fun t => C * exp (-a * |t-s|)) by fun_prop).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    refine (setIntegral_mono_on (hhi s) hg measurableSet_Ioc (fun t ht' => ?_)).trans ?_
    · unfold H
      rcases le_total s t with hst | hst
      · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
        exact h s t hs.1.le hst
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hst)]
      simp_rw [mul_comm (F _ s)]
      exact h t s ht'.1.le hst
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (exp_lag ha hs) hc
  have hui : Integrable (fun s => ∫ t, H s t ∂ν) ν :=
    hi.integral_prod_right.integral_prod_left
  refine (setIntegral_mono_on hui (integrable_const (C * (2/a))) measurableSet_Ioc hst).trans ?_
  rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left ht,smul_eq_mul]

end RenewableSelfRevision.HistoricalFieldAudit
