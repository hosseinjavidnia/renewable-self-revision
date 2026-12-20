import RenewableSelfRevision.HistoricalFormation.Reach
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace RenewableSelfRevision.HistoricalFormation.Floquet
open Real Filter Topology Set

def f (k x : ℝ) := arsinh (k*sinh x)
def df (k x : ℝ) := k*cosh x / √(1+(k*sinh x)^2)

theorem rate (k x : ℝ) : HasDerivAt (f k) (df k x) x := by
  simpa only [df,smul_eq_mul,div_eq_mul_inv,mul_comm (√(1+(k*sinh x)^2))⁻¹] using
    ((hasDerivAt_sinh x).const_mul k).arsinh

theorem zero (k : ℝ) : f k 0 = 0 := by simp [f]

theorem near (k : ℝ) : Tendsto (fun x => f k x / x) (𝓝[>] 0) (𝓝 k) := by
  have hh := (hasDerivAt_iff_tendsto_slope_left_right.mp (rate k 0)).2
  rw [show slope (f k) 0 = (fun x => f k x / x) by ext x; simp [slope_def_field,zero]] at hh
  simpa [df] using hh

variable {k x y : ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
include hk

theorem slope (hx : 0 ≤ x) (h : x < y) : df k x < df k y := by
  have hp := hk.1
  have hs := sinh_nonneg_iff.mpr hx
  have ht := sinh_strictMono h
  have hu : 0 < (sinh y)^2-(sinh x)^2 := by nlinarith
  have hv : 0 < 1-k^2 := by nlinarith [hk.2]
  rw [df,df,div_lt_div_iff₀ (by positivity) (by positivity)]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  simp only [mul_pow,cosh_sq]
  rw [sq_sqrt (by positivity),sq_sqrt (by positivity)]
  nlinarith [mul_pos (sq_pos_of_pos hp) (mul_pos hu hv)]

theorem increasing (hx : 0 < x) (h : x < y) : f k x/x < f k y/y := by
  have hc : Continuous (f k) := by unfold f; fun_prop
  obtain ⟨i,hi,he⟩ := exists_hasDerivAt_eq_slope (f k) (df k) hx hc.continuousOn (fun i _ => rate k i)
  obtain ⟨j,hj,hf⟩ := exists_hasDerivAt_eq_slope (f k) (df k) h hc.continuousOn (fun j _ => rate k j)
  have hh := slope hk hi.1.le (hi.2.trans hj.1)
  rw [he,hf,zero,sub_zero,sub_zero,div_lt_div_iff₀ hx (by linarith)] at hh
  rw [div_lt_div_iff₀ hx (hx.trans h)]
  linarith

theorem between (hx : 0 < x) : k < f k x/x ∧ f k x/x < 1 := by
  have hc : Continuous (f k) := by unfold f; fun_prop
  obtain ⟨i,hi,he⟩ := exists_hasDerivAt_eq_slope (f k) (df k) hx hc.continuousOn (fun i _ => rate k i)
  have hh := slope hk le_rfl hi.1
  rw [he,zero,sub_zero,sub_zero] at hh
  refine ⟨by simpa [df] using hh,?_⟩
  rw [div_lt_iff₀ hx,one_mul,← sinh_lt_sinh,f,sinh_arsinh]
  exact mul_lt_of_lt_one_left (sinh_pos_iff.mpr hx) hk.2

theorem lower (x : ℝ) : log k + x ≤ f k x := by
  have hp := hk.1
  have hc : k*cosh x ≤ √(1+(k*sinh x)^2) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [sq_sqrt (by positivity),mul_pow,cosh_sq,mul_pow]
    nlinarith [hk.2]
  rw [← exp_le_exp,exp_add,exp_log hp,f,exp_arsinh,← cosh_add_sinh]
  linarith

theorem far : Tendsto (fun x => f k x/x) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := log k) |>.div_atTop (tendsto_id (α := ℝ))).add_const 1
  rw [zero_add] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    dsimp
    rw [← div_self hx.ne',← add_div]
    exact div_le_div_of_nonneg_right (lower hk x) hx.le
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact (between hk hx).2.le

end RenewableSelfRevision.HistoricalFormation.Floquet
