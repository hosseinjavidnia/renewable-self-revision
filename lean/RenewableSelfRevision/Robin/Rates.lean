import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Finite-step sine and hyperbolic modes in units of one store. -/
noncomputable section
namespace RenewableSelfRevision.Robin
open Filter Real Topology

theorem unit_log {f : ℝ → ℝ} {a : ℝ} (h : Tendsto f atTop (𝓝 1))
    (hf : Tendsto (fun N => N^2*(f N - 1)) atTop (𝓝 a)) :
    Tendsto (fun N => N^2*log (f N)) atTop (𝓝 a) := by
  have hp := h.eventually_const_lt (show (0:ℝ) < 1 by norm_num)
  have hl := hf.div h one_ne_zero
  rw [div_one] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hf ?_ ?_
  · filter_upwards [hp] with N hn
    simp only [Pi.div_apply,mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [sub_div,div_self hn.ne',one_div]
    have he := log_le_sub_one_of_pos (inv_pos.mpr hn)
    rw [log_inv] at he
    linarith
  · filter_upwards [hp] with N hn
    exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hn) (sq_nonneg _)

theorem slope_scale {f : ℝ → ℝ} (h : HasDerivAt f 1 0) (h0 : f 0 = 0)
    {k : ℝ} (hk : 0 < k) :
    Tendsto (fun N : ℝ => N*f (k/N/2)) atTop (𝓝 (k/2)) := by
  have he : Tendsto (fun N : ℝ => k/N/2) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [zero_div] using (tendsto_id.const_div_atTop k).div_const 2
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN
      exact ne_of_gt (by positivity)
  have hf := ((hasDerivAt_iff_tendsto_slope_zero.mp h).comp he).const_mul (k/2)
  rw [mul_one] at hf
  refine hf.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN
  simp only [Function.comp_apply,zero_add,h0,sub_zero,smul_eq_mul]
  field_simp

theorem sin_rate {k : ℝ} (hk : 0 < k) :
    Tendsto (fun N : ℝ => N^2*log (cos (k/N))) atTop (𝓝 (-(k^2)/2)) := by
  apply unit_log (f := fun N => cos (k/N))
  · simpa only [Function.comp_def,cos_zero] using
      (continuous_cos.tendsto 0).comp (tendsto_id.const_div_atTop k)
  have h := ((slope_scale (f := sin) (by simpa using hasDerivAt_sin 0) sin_zero hk).pow 2).const_mul (-2)
  rw [show -2 * (k/2)^2 = -(k^2)/2 by ring] at h
  refine h.congr fun N => ?_
  have he := cos_two_mul (k/N/2)
  rw [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] at he
  rw [he]
  linear_combination -2*N^2 * sin_sq_add_cos_sq (k/N/2)

theorem hyperbolic_rate {k : ℝ} (hk : 0 < k) :
    Tendsto (fun N : ℝ => N^2*log (cosh (k/N))) atTop (𝓝 (k^2/2)) := by
  apply unit_log (f := fun N => cosh (k/N))
  · simpa only [Function.comp_def,cosh_zero] using
      (continuous_cosh.tendsto 0).comp (tendsto_id.const_div_atTop k)
  have h := ((slope_scale (f := sinh) (by simpa using hasDerivAt_sinh 0) sinh_zero hk).pow 2).const_mul 2
  rw [show 2 * (k/2)^2 = k^2/2 by ring] at h
  refine h.congr fun N => ?_
  have he := cosh_two_mul (k/N/2)
  rw [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] at he
  rw [he]
  linear_combination -N^2 * cosh_sq_sub_sinh_sq (k/N/2)

end RenewableSelfRevision.Robin
