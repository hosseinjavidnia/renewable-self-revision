import RenewableSelfRevision.Family.Charge
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace RenewableSelfRevision.Family
open Predictor Replacement Real

theorem fast :
    2 < value (exp (-(1/10))* (4/5)) 10 10 1 1 := by
  have hh := add_one_le_exp (-(1/10))
  have hl : exp (-(1*1)) < (2/5:ℝ) := by
    rw [one_mul,exp_neg,inv_lt_iff_one_lt_mul₀ (exp_pos _)]
    linarith [exp_one_gt_d9]
  have hu := exp_le_one_iff.mpr (show -((10+10+1:ℝ)*1) ≤ 0 by norm_num)
  unfold value area
  have hs : (9:ℝ)/10 ≤ exp (-(1/10)) := by linarith
  have hv := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr (hl.le.trans (show (2/5:ℝ) ≤ 1 by norm_num)))
  have hw := mul_le_mul_of_nonneg_right hu (exp_pos (-(1/10))).le
  linarith

theorem slow :
    value (exp (-(1/10))* (4/5)) 1 1 1 1 < 1 := by
  have hh := exp_le_one_iff.mpr (show -(1/10:ℝ) ≤ 0 by norm_num)
  have hv := mul_pos (exp_pos (-(1/10))) (exp_pos (-(1*1)))
  have hw := mul_pos (exp_pos (-(1/10))) (exp_pos (-((1+1+1)*1)))
  unfold value area
  linarith

theorem zero_limit {g d L s : ℝ} (hg : 0 < g) (hd : 0 < d) :
    Filter.Tendsto (fun b => value s b g d L) (nhds 0) (nhds 0) := by
  have h : ContinuousAt (fun b => value s b g d L) 0 := by
    unfold value area
    fun_prop (disch:=positivity)
  have hh : value s 0 g d L = 0 := by simp [value]
  simpa only [hh] using h.tendsto

end RenewableSelfRevision.Family
