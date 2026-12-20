import RenewableSelfRevision.Heat.Slope

/-! The sign of the time derivative and the heat equation give
concavity. Strict curvature at the origin forces strict decrease
everywhere to its right, including a negative slope at the far wall. -/
noncomputable section
namespace RenewableSelfRevision.Heat
open Real Filter Topology Set
variable {v t x : ℝ}

theorem dx_anti (hv : 0 < v) (ht : 0 < t) :
    AntitoneOn (dx v t) (Icc 0 1) := by
  intro x hx y hy h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (dx v t) (fun z => 2/v * dt v t z) h
    (fun z _ => (dx_deriv hv ht z).continuousAt.continuousWithinAt)
    (fun z _ => dx_deriv hv ht z)
  have hn := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2/v)
    (dt_nonpos hv ht (x:=z) ⟨hx.1.trans hz.1.le,hz.2.le.trans hy.2⟩)
  rw [he,div_le_iff₀ (sub_pos.mpr h),zero_mul] at hn
  exact sub_nonpos.mp hn

theorem dx_neg (hv : 0 < v) (ht : 0 < t) (hx : x ∈ Ioc 0 1) : dx v t x < 0 := by
  have hn := mul_neg_of_pos_of_neg (by positivity : 0 < 2/v) (dt_zero_neg hv ht)
  have he := ((hasDerivAt_iff_tendsto_slope_zero.mp (dx_deriv hv ht 0)).mono_left
    (nhdsGT_le_nhdsNE 0)).eventually_lt_const hn
  have hu : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  obtain ⟨a,ha,h₁,h₂⟩ := (he.and (hu.and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hx.1)))).exists
  have hp : 0 < a := h₁
  have ha' : a < x := h₂
  rw [smul_eq_mul,zero_add,dx_zero,sub_zero,inv_mul_lt_iff₀ hp,mul_zero] at ha
  exact (dx_anti hv ht ⟨hp.le,ha'.le.trans hx.2⟩ ⟨hx.1.le,hx.2⟩ ha'.le).trans_lt ha

theorem u_strictAnti (hv : 0 < v) (ht : 0 < t) :
    StrictAntiOn (u v t) (Icc 0 1) := by
  intro x hx y hy h
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (u v t) (dx v t) h
    (fun z _ => (u_space_deriv hv ht z).continuousAt.continuousWithinAt)
    (fun z _ => u_space_deriv hv ht z)
  have hn := dx_neg hv ht (x:=z) ⟨hx.1.trans_lt hz.1,hz.2.le.trans hy.2⟩
  rw [he,div_lt_iff₀ (sub_pos.mpr h),zero_mul] at hn
  exact sub_neg.mp hn

theorem u_positive (hv : 0 < v) (ht : 0 < t) (hx : x ∈ Ico 0 1) :
    0 < u v t x := by
  rw [← u_wall v t]
  exact u_strictAnti hv ht ⟨hx.1,hx.2.le⟩ (right_mem_Icc.mpr zero_le_one) hx.2

theorem u_absorbing_slope (hv : 0 < v) (ht : 0 < t) : deriv (u v t) 1 < 0 := by
  rw [(u_space_deriv hv ht 1).deriv]
  exact dx_neg hv ht ⟨zero_lt_one,le_rfl⟩

theorem u_time_neg (hv : 0 < v) (ht : 0 < t) :
    deriv (fun s => u v s 0) t < 0 := by
  rw [(u_time_deriv hv ht 0).deriv]
  exact dt_zero_neg hv ht

theorem u_continuous (hv : 0 < v) (ht : 0 < t) : Continuous (u v t) :=
  continuous_iff_continuousAt.mpr fun x => (u_space_deriv hv ht x).continuousAt

end RenewableSelfRevision.Heat
