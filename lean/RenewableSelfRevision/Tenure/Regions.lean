import RenewableSelfRevision.Size.Roster
import RenewableSelfRevision.Boundary.Population

noncomputable section
namespace RenewableSelfRevision.Tenure
open Filter Real Size Topology Entry Boundary.Population

variable {N : ℕ → ℕ} {Z : ℕ → ℝ} {a b : ℝ}

theorem fewer (hn : ∀ᶠ n in atTop, 0 < N n)
    (ht : Tendsto (fun n => log (N n)/(n:ℝ)) atTop (𝓝 a))
    (hz : ∀ᶠ n in atTop, 0 ≤ Z n ∧ Z n ≤ exp (n*b)) (h : a+b < 0) :
    Tendsto (fun n => any (Z n) (N n)) atTop (𝓝 0) := by
  obtain ⟨c,hc,hc'⟩ := exists_between (show a < -b by linarith)
  have he : Tendsto (fun n : ℕ => N n*Z n) atTop (𝓝 0) := by
    have hu := tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (show 0 < -(c+b) by linarith))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · exact hz.mono fun _ hi => mul_nonneg (Nat.cast_nonneg _) hi.1
    filter_upwards [hn,hz,ht.eventually (gt_mem_nhds hc),
      eventually_gt_atTop (0:ℕ)] with n hp hz' ht' hn'
    have h' := (div_lt_iff₀ (show (0:ℝ) < n by positivity)).mp ht'
    apply le_trans (mul_le_mul_of_nonneg_left hz'.2 (Nat.cast_nonneg _))
    simp only [Function.comp_apply]
    conv_lhs => lhs;rw [←exp_log (show (0:ℝ) < N n by positivity)]
    rw [←exp_add,exp_le_exp]
    linarith
  apply vanishing _ he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · exact hz.mono fun _ hi => hi.1
  filter_upwards [hn,hz] with n hn' hz'
  exact le_mul_of_one_le_left hz'.1 (by exact_mod_cast hn')

theorem more (hn : ∀ᶠ n in atTop, 0 < N n)
    (ht : Tendsto (fun n => log (N n)/(n:ℝ)) atTop (𝓝 a))
    (hz : ∀ᶠ n : ℕ in atTop, exp (n*b) ≤ Z n ∧ Z n ≤ 1) (h : 0 < a+b) :
    Tendsto (fun n => any (Z n) (N n)) atTop (𝓝 1) := by
  obtain ⟨c,hc,hc'⟩ := exists_between (show -b < a by linarith)
  apply growing (hz.mono fun _ hi => hi.2)
  apply tendsto_atTop_mono' _ (f₁:=fun n : ℕ => exp ((c+b)*n)) _ (tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (show 0 < c+b by linarith)))
  filter_upwards [hn,hz,ht.eventually (lt_mem_nhds hc'),
    eventually_gt_atTop (0:ℕ)] with n hp hz' ht' hn'
  have h' := (lt_div_iff₀ (show (0:ℝ) < n by positivity)).mp ht'
  apply le_trans _ (mul_le_mul_of_nonneg_left hz'.1 (Nat.cast_nonneg _))
  conv_rhs => lhs;rw [←exp_log (show (0:ℝ) < N n by positivity)]
  rw [←exp_add,exp_le_exp]
  linarith

variable {X : Experiment} {g c r : ℝ}

theorem score_ceiling (h : Scored X g c) (hr : r < c) : EventuallyBelow X g (-r) := by
  filter_upwards [h.loss.eventually (lt_mem_nhds hr),h.finite,limits X h.grow,
    eventually_gt_atTop (0:ℝ)] with B hB hf hl hb
  have he : gammaHi X B < ((g + -r/B^2:ℝ) : EReal) := by
    rw [←EReal.coe_toReal hf.1 hf.2,EReal.coe_lt_coe_iff]
    rw [neg_div,←sub_eq_add_neg,lt_sub_comm,div_lt_iff₀ (by positivity)]
    linarith
  exact (hl.1.eventually (gt_mem_nhds he)).mono fun _ h' => eventual_bound h'

end RenewableSelfRevision.Tenure
