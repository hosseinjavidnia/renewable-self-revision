import RenewableSelfRevision.Robin.Iterate
noncomputable section
namespace RenewableSelfRevision.Robin
open Filter Real Topology Set RobinPass

theorem Mode.test {a u : ℝ} (m : Mode a u) {b t p w : ℝ}
    (hv : p*m.slope0 b t < 0) (hk : 0 < p*m.shape b t 1)
    (hi : ∀ x ∈ Icc 0 1, w ≤ p*m.shape b t x) :
    ∀ᶠ N in atTop, ∀ n : ℕ, w * mass b N n ≤ m.d N ^ n * (p*m.shape b t 0) := by
  have hc : Continuous (m.shape b t) := by
    exact (show Continuous (fun x => exp (-b*x)) by fun_prop).mul
      (m.cs.comp (continuous_const.sub continuous_id))
  filter_upwards [eventually_gt_atTop (0:ℝ),m.tend.eventually_const_lt one_pos,
    clip (continuous_const.mul hc) ((m.deriv0 b t).const_mul p) hv hk] with N hN hD hclip n
  rw [← massAt_init]
  refine compare (f := fun x => p*m.shape b t x) hN hD hi hclip.1 hclip.2 ?_ n 0
    ⟨le_rfl,zero_le_one⟩
  intro x
  linear_combination p * m.recurrence b t x N

theorem upper_bound (b r : ℝ) (hr : -eigen b / 2 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, ∀ n : ℕ, mass b N n ≤ c * exp ((n:ℝ)*(r/N^2)) := by
  have hc : Continuous (fun a => -eigen a / 2) := continuous_eigen.neg.div_const _
  obtain ⟨a,hab,ha⟩ := ((show ∀ᶠ a in 𝓝[<] b, a < b from self_mem_nhdsWithin).and
    (((hc.tendsto b).eventually_lt_const hr).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨m⟩ := has_mode (ground a)
  obtain ⟨t,ht,hpos⟩ := m.upper_shift hab
  have hs : Continuous (m.shape b t) :=
    (show Continuous (fun x => exp (-b*x)) by fun_prop).mul
      (m.cs.comp (continuous_const.sub continuous_id))
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hs.continuousOn
  have hp := hpos x hx
  have h0 := hpos 0 ⟨le_rfl,zero_le_one⟩
  refine ⟨(m.shape b t x)⁻¹*m.shape b t 0,mul_pos (inv_pos.mpr hp) h0,?_⟩
  have h := m.test (mul_neg_of_pos_of_neg (inv_pos.mpr hp) ht)
    (mul_pos (inv_pos.mpr hp) (hpos 1 ⟨zero_le_one,le_rfl⟩))
    (w := 1) (fun y hy => (one_le_inv_mul₀ hp).mpr (hmin hy))
  filter_upwards [h,m.logRate.eventually_lt_const ha,eventually_gt_atTop (0:ℝ),
    m.tend.eventually_const_lt one_pos] with N hw hn hN hd n
  have he : log (m.d N) ≤ r/N^2 :=
    (le_div_iff₀' (pow_pos hN 2)).mpr hn.le
  have hh := hw n
  rw [one_mul,mul_comm (m.d N ^ n)] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (mul_pos (inv_pos.mpr hp) h0).le)
  rw [← Real.log_le_log_iff (pow_pos hd _) (exp_pos _), Real.log_pow,Real.log_exp]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem lower_bound (b r : ℝ) (hr : r < -eigen b / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, ∀ n : ℕ, c * exp ((n:ℝ)*(r/N^2)) ≤ mass b N n := by
  have hc : Continuous (fun a => -eigen a / 2) := continuous_eigen.neg.div_const _
  obtain ⟨a,hab,ha⟩ := ((show ∀ᶠ a in 𝓝[>] b, b < a from self_mem_nhdsWithin).and
    (((hc.tendsto b).eventually_const_lt hr).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨m⟩ := has_mode (ground a)
  obtain ⟨t,ht,h0,h1⟩ := m.lower_shift hab
  have hs : Continuous (m.shape b t) :=
    (show Continuous (fun x => exp (-b*x)) by fun_prop).mul
      (m.cs.comp (continuous_const.sub continuous_id))
  obtain ⟨x,_,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hs.continuousOn
  have hp : 0 < m.shape b t x := h0.trans_le (hmax (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩))
  refine ⟨(m.shape b t x)⁻¹*m.shape b t 0,mul_pos (inv_pos.mpr hp) h0,?_⟩
  have hv := neg_lt_zero.mpr (inv_pos.mpr hp)
  have h := m.test (mul_neg_of_neg_of_pos hv ht)
    (mul_pos_of_neg_of_neg hv h1)
    (w := -1) (fun y hy => by rw [neg_mul,neg_le_neg_iff]; exact (inv_mul_le_one₀ hp).mpr (hmax hy))
  filter_upwards [h,m.logRate.eventually_const_lt ha,eventually_gt_atTop (0:ℝ),
    m.tend.eventually_const_lt one_pos] with N hw hn hN hd n
  have he : r/N^2 ≤ log (m.d N) :=
    (div_le_iff₀' (pow_pos hN 2)).mpr hn.le
  have hh := hw n
  rw [neg_one_mul,neg_mul,mul_neg,neg_le_neg_iff,mul_comm (m.d N ^ n)] at hh
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (mul_pos (inv_pos.mpr hp) h0).le) hh
  rw [← Real.log_le_log_iff (exp_pos _) (pow_pos hd _), Real.log_pow,Real.log_exp]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end RenewableSelfRevision.Robin
