import RenewableSelfRevision.Heat.Flow

/-! Strict negativity of the time derivative at zero deficit. A finite
difference on a rectangle near an earlier negative slope is propagated by
the Markov identity before taking the difference quotient limit. -/
noncomputable section
namespace RenewableSelfRevision.Heat
open Wiener RobinPass MeasureTheory Filter Topology Set
open scoped NNReal Classical
variable {v s t x h d c : ℝ}

theorem dt_nonpos (hv : 0 < v) (ht : 0 < t) (hx : x ∈ Icc 0 1) :
    dt v t x ≤ 0 := by
  apply le_of_tendsto ((hasDerivAt_iff_tendsto_slope_zero.mp (u_time_deriv hv ht x)).mono_left
    (nhdsGT_le_nhdsNE 0))
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : 0 < h := hh
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hp).le (sub_nonpos.mpr
    (time_anti hv hx ht (add_pos ht hp) (le_add_of_nonneg_right hp.le)))

theorem time_mvt (hv : 0 < v) (hs : 0 < s) (h : s < t) (x : ℝ) :
    ∃ r ∈ Ioo s t, dt v r x = (u v t x - u v s x) / (t-s) :=
  exists_hasDerivAt_eq_slope (fun a => u v a x) (fun a => dt v a x) h
    (fun _ ha => (u_time_deriv hv (hs.trans_le ha.1) x).continuousAt.continuousWithinAt)
    (fun _ ha => u_time_deriv hv (hs.trans ha.1) x)

theorem earlier (hv : 0 < v) (ht : 0 < t) : ∃ s ∈ Ioo 0 t, dt v s 0 < 0 := by
  obtain ⟨s,hs,he⟩ := time_mvt hv (half_pos ht) (half_lt_self ht) 0
  refine ⟨s,⟨(half_pos ht).trans hs.1,hs.2⟩,?_⟩
  rw [he]
  exact div_neg_of_neg_of_pos (sub_neg.mpr (time_strict hv (half_pos ht) ht (half_lt_self ht)))
    (sub_pos.mpr (half_lt_self ht))

theorem rectangle {f : ℝ × ℝ → ℝ} (hf : ContinuousAt f (s,0)) (hn : f (s,0) < 0) :
    ∃ d c : ℝ, 0 < d ∧ 0 < c ∧ ∀ p y, s < p → p < s+d →
      y ∈ Icc 0 d → f (p,y) < -c := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp (hf.tendsto.eventually_lt_const
    (show f (s,0) < f (s,0)/2 by linarith))
  refine ⟨r/2,-(f (s,0)/2),half_pos hr,by linarith,?_⟩
  intro p y hp hp' hy
  rw [neg_neg]
  apply h
  rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  exact max_lt (abs_lt.mpr ⟨by linarith,by linarith⟩)
    (abs_lt.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩)

theorem negative_rectangle (hv : 0 < v) (hs : 0 < s) (hn : dt v s 0 < 0) :
    ∃ d c : ℝ, 0 < d ∧ 0 < c ∧ ∀ h : ℝ, 0 < h → h < d →
      ∀ y ∈ Icc 0 d, c*h ≤ u v s y - u v (s+h) y := by
  obtain ⟨d,c,hd,hc,h⟩ := rectangle (dt_continuous hv hs 0) hn
  refine ⟨d,c,hd,hc,?_⟩
  intro δ hδ hδ' y hy
  obtain ⟨p,hp,he'⟩ := time_mvt hv hs (by linarith : s < s+δ) y
  have he'' : dt v p y < -c := h p y hp.1 (by linarith [hp.2]) hy
  rw [he',add_sub_cancel_left,div_lt_iff₀ hδ] at he''
  linarith

theorem flow_drop (hv : 0 < v) (ht : 0 < t) (hs : 0 < s) (hh : 0 < h)
    (hdrop : ∀ y ∈ Icc 0 d, c*h ≤ u v s y - u v (s+h) y) :
    (law L).real (near v t d) * (c*h) ≤ u v (t+s) 0 - u v (t+s+h) 0 := by
  have hm := near_measurable v d ht.le
  rw [add_assoc t s h,u_flow hv ht hs,u_flow hv ht (add_pos hs hh),
    ← integral_sub (flow_int hv ht hs) (flow_int hv ht (add_pos hs hh)),
    ← smul_eq_mul,← setIntegral_const,← integral_indicator hm]
  apply integral_mono ((integrable_const _).indicator hm)
    ((flow_int hv ht hs).sub (flow_int hv ht (add_pos hs hh)))
  intro z
  dsimp only [Pi.sub_apply]
  by_cases hz : z ∈ live v t 0
  · have hx := live_end ht.le hz
    rw [flow,flow,indicator_of_mem hz,indicator_of_mem hz]
    by_cases hn : z ∈ near v t d
    · rw [indicator_of_mem hn]
      exact hdrop _ ⟨hx.1,hn.2⟩
    · rw [indicator_of_notMem hn]
      exact sub_nonneg.mpr (time_anti hv hx hs (add_pos hs hh) (le_add_of_nonneg_right hh.le))
  · have hn : z ∉ near v t d := fun h => hz h.1
    rw [flow,flow,indicator_of_notMem hn,indicator_of_notMem hz,indicator_of_notMem hz,sub_zero]

theorem dt_zero_neg (hv : 0 < v) (ht : 0 < t) : dt v t 0 < 0 := by
  obtain ⟨s,hs,hn⟩ := earlier hv ht
  obtain ⟨d,c,hd,hc,h⟩ := negative_rectangle hv hs.1 hn
  have hp := sub_pos.mpr hs.2
  refine lt_of_le_of_lt ?_ (neg_neg_of_pos (mul_pos (near_pos hv hp hd) hc))
  apply le_of_tendsto ((hasDerivAt_iff_tendsto_slope_zero.mp (u_time_deriv hv ht 0)).mono_left
    (nhdsGT_le_nhdsNE 0))
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hd)] with δ hδ hδ'
  have hpos : 0 < δ := hδ
  have he := flow_drop hv hp hs.1 hpos (h δ hpos hδ')
  rw [sub_add_cancel] at he
  rw [smul_eq_mul,inv_mul_le_iff₀ hpos]
  linarith

end RenewableSelfRevision.Heat
