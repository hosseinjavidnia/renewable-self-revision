import RenewableSelfRevision.Airy.Recessive

/-! Decay, uniqueness with the chosen normalization, and a coarse
bound for the logarithmic derivative on the positive half-line. -/
noncomputable section
namespace RenewableSelfRevision.Airy
open Filter Set Topology

theorem V_atTop : Tendsto V atTop atTop :=
  tendsto_atTop_mono' _ (eventually_ge_atTop (0:ℝ) |>.mono fun _ h => V_lower h) tendsto_id

theorem V'_atTop : Tendsto V' atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ ((tendsto_pow_atTop (α:=ℝ) (by decide : 3 ≠ 0)).atTop_div_const
    (by norm_num : (0:ℝ) < 3))
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  have he := (slope_sum 1 x).le_tsum 1 fun n _ => slope_nn hx _ n
  exact le_trans (by norm_num [slope,coef]; linarith) he

theorem decay : Tendsto ai atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (V'_atTop.const_div_atTop 1) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    exact (ai_pos hx).le
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  rw [le_div_iff₀ (V'_pos hx)]
  linarith [ai_wronskian x,mul_nonpos_of_nonpos_of_nonneg (ai'_nonpos hx) (hx.trans (V_lower hx))]

theorem unique {f g : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (t*f t) t) (h0 : f 0 = 1) (hd : Tendsto f atTop (𝓝 0)) :
    f = ai := by
  have hc {h j : ℝ → ℝ} (hh : ∀ t, HasDerivAt h (j t) t)
      (hj : ∀ t, HasDerivAt j (t*h t) t) (x : ℝ) :
      f x*j x-g x*h x = f 0*j 0-g 0*h 0 := by
    let W (t : ℝ) := f t*j t - g t*h t
    have hu (t : ℝ) : HasDerivAt W 0 t := by
      refine (((hf t).mul (hj t)).sub ((hg t).mul (hh t))).congr_deriv ?_
      ring
    exact is_const_of_deriv_eq_zero (fun t => (hu t).differentiableAt) (fun t => (hu t).deriv) _ _
  let m := g 0 - ai' 0
  have he (x : ℝ) : f x-ai x = m*V x := by
    have h := hc dV dV' x
    have h' := hc dai dai' x
    rw [h0,ai_zero] at h'
    have h1 : V 0 = 0 := by simp [V,curve_zero]
    have h2 : V' 0 = 1 := by simp [V',tangent_zero]
    rw [h0,h1,h2] at h
    unfold m
    linarith [congrArg (fun y => ai x * y) h,congrArg (fun y => V x * y) h',
      congrArg (fun y => f x * y) (ai_wronskian x)]
  have hh : Tendsto (fun x => (f x-ai x)/V x) atTop (𝓝 0) :=
    (hd.sub decay).div_atTop V_atTop
  have hu : Tendsto (fun x => (f x-ai x)/V x) atTop (𝓝 m) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [he,mul_div_cancel_right₀ _ (V_pos hx).ne']
  have hm := tendsto_nhds_unique hu hh
  exact funext fun x => sub_eq_zero.mp (by rw [he,hm,zero_mul])

theorem tangent_increasing : MonotoneOn ai' (Ici 0) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) ai'_continuous.continuousOn
    (fun t _ => (dai' t).hasDerivWithinAt)
    fun _ ht => mul_nonneg (interior_subset ht) (ai_pos (interior_subset ht)).le

theorem log_deriv_bound {x : ℝ} (hx : 0 ≤ x) : -ai' x ≤ (x+2)*ai x := by
  have hx' : x ≤ x+1 := by linarith
  have h1 : ai (x+1) - ai x ≤ ai' (x+1) * (x+1-x) := by
    refine (convex_Icc x (x+1)).image_sub_le_mul_sub_of_deriv_le
      ai_continuous.continuousOn (fun t _ => (dai t).differentiableAt.differentiableWithinAt)
      ?_ _ (left_mem_Icc.mpr hx') _ (right_mem_Icc.mpr hx') hx'
    intro t ht
    have h := interior_subset ht
    rw [(dai t).deriv]
    exact tangent_increasing (hx.trans h.1) (hx.trans hx') h.2
  have h2 : ai' (x+1) - ai' x ≤ ((x+1)*ai x)*(x+1-x) := by
    refine (convex_Icc x (x+1)).image_sub_le_mul_sub_of_deriv_le
      ai'_continuous.continuousOn (fun t _ => (dai' t).differentiableAt.differentiableWithinAt)
      ?_ _ (left_mem_Icc.mpr hx') _ (right_mem_Icc.mpr hx') hx'
    intro t ht
    have h := interior_subset ht
    rw [(dai' t).deriv]
    exact mul_le_mul h.2 (ai_decreasing hx (hx.trans h.1) h.1)
      (ai_pos (hx.trans h.1)).le (hx.trans hx')
  linarith [ai_pos (hx.trans hx')]

end RenewableSelfRevision.Airy
