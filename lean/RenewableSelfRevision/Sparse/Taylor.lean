import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A local cubic remainder for the pressure of an analytic scalar branch. -/
noncomputable section
namespace RenewableSelfRevision.Sparse
open Finset Filter Real Asymptotics
open scoped Topology

theorem bounded_multiplier {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    (fun p => p * f p) =O[𝓝 0] (fun p => p) := by
  apply IsBigO.of_bound (|f 0| + 1)
  filter_upwards [hf.abs.eventually (gt_mem_nhds (show |f 0| < |f 0|+1 by linarith))] with p hp
  rw [norm_mul,Real.norm_eq_abs (f p),mul_comm]
  exact mul_le_mul_of_nonneg_right hp.le (norm_nonneg _)

theorem log_remainder :
    (fun p : ℝ => -log (1-p) - (p + p^2/2)) =O[𝓝 0] (fun p => p^3) := by
  apply IsBigO.of_bound 2
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (show 0 < (1:ℝ)/2 by norm_num)] with p hp
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hp
  have hh := abs_log_sub_add_sum_range_le (show |p| < 1 by linarith) 2
  norm_num [Finset.sum_range_succ] at hh
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_pow,show -log (1-p) - (p + p^2/2) =
    -(p+p^2/2+log (1-p)) by ring,abs_neg]
  refine hh.trans ((div_le_iff₀ (by linarith)).mpr ?_)
  nlinarith [mul_le_mul_of_nonneg_left hp.le (show 0 ≤ |p| ^ 3 by positivity)]

theorem log_analytic {f : ℝ → ℝ} {a b : ℝ} (ha : f 0 = a) (hf : AnalyticAt ℝ f 0)
    (hd : HasDerivAt f b 0) :
    (fun p : ℝ => -log (1-p*f p) - (a*p + (a^2/2 + b)*p^2)) =O[𝓝 0]
      (fun p => p^3) := by
  let d := dslope f 0
  let d' := dslope d 0
  obtain ⟨_,hs⟩ := hf
  have h := hs.has_fpower_series_dslope_fslope
  have hc : ContinuousAt d 0 := h.continuousAt
  have hc' : ContinuousAt d' 0 := h.has_fpower_series_dslope_fslope.continuousAt
  have hh : ContinuousAt (fun p => d' p + d p * (f p + a) / 2) 0 :=
    hc'.add ((hc.mul (hd.continuousAt.add continuousAt_const)).div_const _)
  have he : (fun p : ℝ => p^3 * (d' p + d p * (f p+a)/2)) =O[𝓝 0] (fun p => p^3) := by
    refine ((isBigO_refl (fun p : ℝ => p^2) (𝓝 0)).mul (bounded_multiplier hh)).congr'
      (Eventually.of_forall fun p => by ring) (Eventually.of_forall fun p => by ring)
  have ht : Tendsto (fun p => p * f p) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id.mul hd.continuousAt.tendsto)
  have hlog := (log_remainder.comp_tendsto ht).trans ((bounded_multiplier hd.continuousAt).pow 3)
  refine (hlog.add he).congr' ?_ EventuallyEq.rfl
  filter_upwards with p
  have h1 : p * d p = f p - a := by
    simpa [ha,d] using sub_smul_dslope f 0 p
  have h2 : p * d' p = d p - b := by
    simpa only [d',sub_zero,smul_eq_mul,show d 0 = b from (dslope_same _ _).trans hd.deriv]
      using sub_smul_dslope d 0 p
  simp only [Function.comp_apply]
  linear_combination (p + p^2*(f p+a)/2) * h1 + p^2 * h2

end RenewableSelfRevision.Sparse
