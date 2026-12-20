import RenewableSelfRevision.Robin.Rates

/-! Robin parameters on the node-free oscillating and hyperbolic branches. -/
noncomputable section
namespace RenewableSelfRevision.Robin
open Filter Real Topology Set

def beta (k : ℝ) := -k * cos k / sin k
def gamma (k : ℝ) := -k * cosh k / sinh k

theorem beta_deriv {k : ℝ} (hk : k ∈ Ioo 0 π) :
    HasDerivAt beta ((k - sin k * cos k) / sin k ^ 2) k := by
  have hp := sin_pos_of_pos_of_lt_pi hk.1 hk.2
  have hd := (((hasDerivAt_id' k).neg.mul (hasDerivAt_cos k))).div (hasDerivAt_sin k) hp.ne'
  convert hd using 1
  congr 1
  dsimp
  linear_combination -k * sin_sq_add_cos_sq k

theorem gamma_deriv {k : ℝ} (hk : 0 < k) :
    HasDerivAt gamma ((k - sinh k * cosh k) / sinh k ^ 2) k := by
  have hp := sinh_pos_iff.mpr hk
  have hd := (((hasDerivAt_id' k).neg.mul (hasDerivAt_cosh k))).div (hasDerivAt_sinh k) hp.ne'
  convert hd using 1
  congr 1
  dsimp
  linear_combination -k * cosh_sq_sub_sinh_sq k

theorem beta_mono : StrictMonoOn beta (Ioo 0 π) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun k hk =>
    (beta_deriv hk).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioo]
  intro k hk
  rw [(beta_deriv hk).deriv]
  have h := sin_lt (show 0 < 2*k by linarith [hk.1])
  rw [sin_two_mul] at h
  exact div_pos (by linarith) (pow_pos (sin_pos_of_pos_of_lt_pi hk.1 hk.2) _)

theorem sinh_gt {k : ℝ} (hk : 0 < k) : k < sinh k := by
  have hs : StrictMonoOn (fun x => sinh x - x) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) (by fun_prop) ?_
    rw [interior_Ici]
    intro x hx
    refine lt_of_lt_of_eq ?_ ((hasDerivAt_sinh x).sub (hasDerivAt_id' x)).deriv.symm
    exact sub_pos.mpr (one_lt_cosh.mpr (ne_of_gt hx))
  simpa using hs (left_mem_Ici) (mem_Ici.mpr hk.le) hk

theorem gamma_anti : StrictAntiOn gamma (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi _) (fun k hk =>
    (gamma_deriv hk).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioi]
  intro k hk
  change 0 < k at hk
  rw [(gamma_deriv hk).deriv]
  have h := sinh_gt (show 0 < 2*k by linarith)
  rw [sinh_two_mul] at h
  exact div_neg_of_neg_of_pos (by linarith) (pow_pos (sinh_pos_iff.mpr hk) _)

theorem parameter_zero {f g : ℝ → ℝ} (hf : HasDerivAt f 1 0) (h0 : f 0 = 0)
    (hg : ContinuousAt g 0) (h1 : g 0 = 1) :
    Tendsto (fun k => -k*g k/f k) (𝓝[>] 0) (𝓝 (-1)) := by
  have hd := (hasDerivAt_iff_tendsto_slope_zero.mp hf).mono_left (nhdsGT_le_nhdsNE _)
  simp only [zero_add,h0,sub_zero,smul_eq_mul] at hd
  have ht := (hg.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).neg.div hd one_ne_zero
  rw [h1,div_one] at ht
  exact ht.congr (fun k => by simp [div_eq_mul_inv]; ring)

theorem beta_zero : Tendsto beta (𝓝[>] 0) (𝓝 (-1)) :=
  parameter_zero (by simpa using hasDerivAt_sin 0) sin_zero continuous_cos.continuousAt cos_zero

theorem gamma_zero : Tendsto gamma (𝓝[>] 0) (𝓝 (-1)) :=
  parameter_zero (by simpa using hasDerivAt_sinh 0) sinh_zero continuous_cosh.continuousAt cosh_zero

end RenewableSelfRevision.Robin
