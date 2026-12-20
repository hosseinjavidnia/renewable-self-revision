import RenewableSelfRevision.Robin.Param

noncomputable section
namespace RenewableSelfRevision.Robin
open Filter Real Topology Set

theorem beta_gt {k : ℝ} (hk : k ∈ Ioo 0 π) : -1 < beta k := by
  obtain ⟨j,hj,hjk⟩ := exists_between hk.1
  refine lt_of_le_of_lt ?_ (beta_mono ⟨hj,hjk.trans hk.2⟩ hk hjk)
  refine le_of_tendsto beta_zero ?_
  filter_upwards [self_mem_nhdsWithin, eventually_lt_nhds hj |>.filter_mono nhdsWithin_le_nhds] with x hx h
  exact (beta_mono ⟨hx,lt_trans h (hjk.trans hk.2)⟩ ⟨hj,hjk.trans hk.2⟩ h).le

theorem gamma_lt {k : ℝ} (hk : 0 < k) : gamma k < -1 := by
  obtain ⟨j,hj,hjk⟩ := exists_between hk
  refine lt_of_lt_of_le (gamma_anti hj hk hjk) ?_
  refine ge_of_tendsto gamma_zero ?_
  filter_upwards [self_mem_nhdsWithin, eventually_lt_nhds hj |>.filter_mono nhdsWithin_le_nhds] with x hx h
  exact (gamma_anti hx hj h).le

theorem exists_trig {b : ℝ} (hb : -1 < b) : ∃ k ∈ Ioo 0 π, beta k = b := by
  obtain ⟨a,ha,haπ,hab⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
    ((eventually_lt_nhds pi_pos |>.filter_mono nhdsWithin_le_nhds).and
      (beta_zero.eventually_lt_const hb))).exists
  have hsa := sin_pos_of_pos_of_lt_pi ha haπ
  let f (k : ℝ) := -k * cos k - b * sin k
  have h0 : f a < 0 := sub_neg.mpr ((div_lt_iff₀ hsa).mp hab)
  have hπ : 0 < f π := by simpa [f] using pi_pos
  obtain ⟨k,⟨hak,hkπ⟩,he⟩ := intermediate_value_Icc haπ.le
    (show ContinuousOn f (Icc a π) by unfold f; fun_prop) (show (0:ℝ) ∈ Icc (f a) (f π) from ⟨h0.le,hπ.le⟩)
  have h : k ∈ Ioo 0 π :=
    ⟨ha.trans_le hak,hkπ.lt_of_ne (by rintro rfl; exact hπ.ne he.symm)⟩
  exact ⟨k,h,(div_eq_iff (sin_pos_of_pos_of_lt_pi h.1 h.2).ne').mpr (sub_eq_zero.mp he)⟩

theorem exists_hyp {b : ℝ} (hb : b < -1) : ∃ k > 0, gamma k = b := by
  have hp : (0:ℝ) < -b := by linarith
  obtain ⟨a,ha,hA,hab⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
    ((eventually_lt_nhds hp |>.filter_mono nhdsWithin_le_nhds).and
      (gamma_zero.eventually_const_lt hb))).exists
  have ht : gamma (-b) < b := by
    refine (div_lt_iff₀ (sinh_pos_iff.mpr hp)).mpr ?_
    rw [neg_neg]
    exact mul_lt_mul_of_neg_left (sinh_lt_cosh _) (by linarith)
  obtain ⟨k,hk,he⟩ := intermediate_value_Icc' hA.le
    (show ContinuousOn gamma (Icc a (-b)) from fun x hx =>
      (gamma_deriv (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
      (show b ∈ Icc (gamma (-b)) (gamma a) from ⟨ht.le,hab.le⟩)
  exact ⟨k,ha.trans_le hk.1,he⟩
end RenewableSelfRevision.Robin
