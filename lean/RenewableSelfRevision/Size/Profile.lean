import RenewableSelfRevision.Size.Laplace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace RenewableSelfRevision.Size
open Set Filter Topology Real
open scoped Classical
variable {p : ℕ → ℝ} {κ γ : ℝ} {F : ℕ → ℕ → ℝ} {b : ℕ → ℝ}

def profile (γ y : ℝ) := exp (γ*y) + γ/2 * exp (-2*y)

theorem profile_deriv (γ y : ℝ) :
    HasDerivAt (profile γ) (γ*(exp (γ*y)-exp (-2*y))) y := by
  convert (((hasDerivAt_id' y).const_mul γ).exp.add
    (((hasDerivAt_id' y).const_mul (-2:ℝ)).exp.const_mul (γ/2))) using 1
  ring

theorem profile_zero : profile γ 0 = 1+γ/2 := by simp [profile]

theorem profile_log {x : ℝ} (hx : 0 < x) :
    profile γ (log x) = x^γ + γ/(2*x^2) := by
  rw [profile,mul_comm γ,←rpow_def_of_pos hx,neg_mul,exp_neg,two_mul,exp_add,exp_log hx]
  ring

theorem profile_increasing (hg : 0 < γ) : StrictMonoOn (profile γ) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (fun y _ =>
    (profile_deriv γ y).continuousAt.continuousWithinAt) ?_
  rw [interior_Ici]
  intro y hy
  rw [(profile_deriv γ y).deriv]
  exact mul_pos hg (sub_pos.mpr (exp_lt_exp.mpr (mul_lt_mul_of_pos_right
    (by linarith) hy)))

theorem profile_decreasing (hg : 0 < γ) : StrictAntiOn (profile γ) (Iic 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic _) (fun y _ =>
    (profile_deriv γ y).continuousAt.continuousWithinAt) ?_
  rw [interior_Iic]
  intro y hy
  rw [(profile_deriv γ y).deriv]
  exact mul_neg_of_pos_of_neg hg (sub_neg.mpr (exp_lt_exp.mpr (mul_lt_mul_of_neg_right
    (by linarith) hy)))

theorem profile_min (hg : 0 < γ) {x : ℝ} (hx : 0 < x) :
    1+γ/2 ≤ x^γ+γ/(2*x^2) := by
  rw [←profile_zero,←profile_log hx]
  rcases le_total 0 (log x) with h|h
  · exact (profile_increasing hg).monotoneOn (le_refl (0:ℝ)) h h
  · exact (profile_decreasing hg).antitoneOn h (le_refl (0:ℝ)) h

theorem profile_gap (hg : 0 < γ) {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∃ r > 1+γ/2, ∀ x : ℝ, 0 < x → ε ≤ |x-1| → r ≤ x^γ+γ/(2*x^2) := by
  have ha := sub_pos.mpr he'
  have ht := log_neg ha (sub_lt_self 1 he)
  have hu := log_pos (lt_add_of_pos_right (1:ℝ) he)
  have hl := profile_decreasing hg (show log (1-ε) ∈ Iic 0 from ht.le) (le_refl (0:ℝ)) ht
  have hr := profile_increasing hg (le_refl (0:ℝ)) (show log (1+ε) ∈ Ici 0 from hu.le) hu
  rw [profile_zero] at hl hr
  refine ⟨_,lt_min hl hr,fun x hx hh => ?_⟩
  rw [←profile_log hx]
  rcases le_abs.mp hh with h|h
  · have hh' := log_le_log (show 0 < 1+ε by linarith) (show 1+ε ≤ x by linarith)
    exact (min_le_right _ _).trans ((profile_increasing hg).monotoneOn hu.le
      (hu.le.trans hh') hh')
  · have hh' := log_le_log hx (show x ≤ 1-ε by linarith)
    exact (min_le_left _ _).trans ((profile_decreasing hg).antitoneOn
      (hh'.trans ht.le) ht.le hh')

def criticalSize (κ γ χ : ℝ) (n : ℕ) := (2*χ*n/(γ*κ))^((γ+2)⁻¹)

theorem critical_grows {χ : ℝ} (hk : 0 < κ) (hg : 0 < γ) (hx : 0 < χ) :
    Tendsto (criticalSize κ γ χ) atTop atTop :=
  (tendsto_rpow_atTop (show 0 < (γ+2)⁻¹ by positivity)).comp
    (((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
      (show 0 < 2*χ by positivity)).atTop_div_const (mul_pos hg hk))

theorem critical_balance {χ : ℝ} (hk : 0 < κ) (hg : 0 < γ) (hx : 0 < χ)
    {n : ℕ} (hn : 0 < n) :
    let b := criticalSize κ γ χ n
    b^γ * b^2 = 2*χ*n/(γ*κ) := by
  have hp := show 0 < 2*χ*n/(γ*κ) by positivity
  have hb := rpow_pos_of_pos hp (γ+2)⁻¹
  change _^γ * (criticalSize κ γ χ n)^2 = _
  rw [criticalSize,←rpow_natCast,←rpow_add hb,Nat.cast_ofNat,rpow_inv_rpow hp.le (by positivity)]



theorem scaled_cost {χ x : ℝ} (hk : 0 < κ) (hg : 0 < γ) (hx : 0 < χ)
    {n : ℕ} (hn : 0 < n) (hp : 0 < x) (t : ℝ) :
    let b := criticalSize κ γ χ n
    (t*χ/x^2*n)/b^γ = (t*κ)*(γ/(2*(x/b)^2)) := by
  let b := criticalSize κ γ χ n
  have hb : 0 < b := rpow_pos_of_pos (by positivity) _
  have hu : b^γ * b^2 * (γ*κ) = 2*χ*n :=
    (eq_div_iff (mul_pos hg hk).ne').mp (critical_balance hk hg hx hn)
  have he : χ*n = b^γ * b^2 * (γ*κ)/2 := by linarith
  change _ / b^γ = _*(γ/(2*(x/b)^2))
  rw [show t*χ/x^2*n = t*(χ*n)/x^2 by ring,he]
  have ht := rpow_pos_of_pos hb γ
  field_simp

theorem scaled_total {χ x : ℝ} (hk : 0 < κ) (hg : 0 < γ) (hx : 0 < χ)
    {n : ℕ} (hn : 0 < n) (hp : 0 < x) (t : ℝ) :
    let b := criticalSize κ γ χ n
    (t*κ*x^γ+t*χ/x^2*n)/b^γ = (t*κ)*((x/b)^γ+γ/(2*(x/b)^2)) := by
  let b := criticalSize κ γ χ n
  have hb : 0 < b := rpow_pos_of_pos (by positivity) _
  dsimp only
  rw [add_div,scaled_cost hk hg hx hn hp, mul_add,div_rpow hp.le hb.le,mul_div_assoc]

theorem scaled_limit {χ : ℝ} (hk : 0 < κ) (hg : 0 < γ) (hx : 0 < χ) (t : ℝ) :
    let b := criticalSize κ γ χ
    Tendsto (fun n => (t*χ/(pick b 1 n:ℝ)^2*n)/b n^γ) atTop (𝓝 (t*κ*(γ/2))) := by
  have hb := critical_grows hk hg hx
  have hp := pick_limit hb zero_lt_one
  have hh := (tendsto_const_nhds (x:=γ)).div ((hp.pow 2).const_mul 2)
    (by norm_num)
  rw [one_pow,mul_one] at hh
  refine (hh.const_mul (t*κ)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (pick_grows hb zero_lt_one).eventually (eventually_gt_atTop 0)] with n hn h
  exact (scaled_cost hk hg hx hn
    (show 0 < (pick (criticalSize κ γ χ) 1 n : ℝ) by exact_mod_cast h) t).symm


end RenewableSelfRevision.Size
