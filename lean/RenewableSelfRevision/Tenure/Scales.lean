import RenewableSelfRevision.Tenure.Crossing
import RenewableSelfRevision.Tenure.Cap

noncomputable section
namespace RenewableSelfRevision.Tenure
open Filter Real Size Ensemble Topology
variable {κ χ α : ℝ} {F : ℕ → ℕ → ℝ} {p : ℕ → ℝ}

theorem critical_scale (hk : 0 < κ) (hx : 0 < χ) (n : ℕ) :
    (1+1/2)*κ*criticalSize κ 1 χ n ^ (1:ℝ) =
    (3*(κ^2*χ/4)^(1/3:ℝ))*(n:ℝ)^(1/3:ℝ) := by
  rw [←critical_three hk hx,criticalSize,rpow_one,balancePrice,
    show 2*χ*n/(1*κ) = 2*χ/(1*κ)*n by ring,mul_rpow (by positivity) (by positivity)]
  norm_num
  ring

theorem critical_cost (hk : 0 < κ) (hx : 0 < χ)
    (h : Result p F (criticalSize κ 1 χ) 1 ((1+1/2)*κ)) :
    Tendsto (fun n : ℕ => -log (mix p F n)/(n:ℝ)^(1/3:ℝ)) atTop
      (𝓝 (3*(κ^2*χ/4)^(1/3:ℝ))) := by
  have he := h.log_cost.mul_const (3*(κ^2*χ/4)^(1/3:ℝ))
  rw [one_mul] at he
  refine he.congr' ?_
  filter_upwards with n
  rw [critical_scale hk hx]
  have hc : 0 < 3*(κ^2*χ/4)^(1/3:ℝ) := by positivity
  field_simp

theorem surplus_cost (hk : 0 < κ) (ha : 0 < α)
    (h : Result p F (surplusSize α) 1 κ) :
    Tendsto (fun n : ℕ => -log (mix p F n)/log n) atTop (𝓝 (κ/α)) := by
  have he := h.log_cost.mul_const (κ/α)
  rw [one_mul] at he
  refine he.congr' ?_
  filter_upwards with n
  rw [surplusSize,rpow_one]
  field_simp

theorem fourfold (hk : 0 < κ) (hx : 0 < χ) (n : ℕ) (a : ℝ) :
    criticalSize κ 1 (4*χ) n = 4^(1/3:ℝ)*criticalSize κ 1 χ n ∧
    balancePrice κ 1 (4*χ)/a^(4/3:ℝ) =
      4^(1/3:ℝ)*(balancePrice κ 1 χ/a^(4/3:ℝ)) := by
  constructor
  · rw [criticalSize,criticalSize,
      show 2*(4*χ)*n/(1*κ) = 4*(2*χ*n/(1*κ)) by ring,
      mul_rpow (by norm_num) (by positivity)]
    norm_num
  · rw [critical_three hk (by positivity),critical_three hk hx,
      show κ^2*(4*χ)/4 = 4*(κ^2*χ/4) by ring,mul_rpow (by norm_num) (by positivity)]
    ring

end RenewableSelfRevision.Tenure
