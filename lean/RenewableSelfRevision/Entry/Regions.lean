import RenewableSelfRevision.Entry.Marks

/-! Independent-region amplification. The result uses the exact
independent no-success product and retains the critical finite product. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry
open Filter Finset Real Markov Graph Upper
open scoped Topology Classical

def successes (N : ℕ) (z : ℝ) := 1 - (1-z)^N

theorem amplification (N : ℕ) {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) :
    0 ≤ successes N z ∧ successes N z ≤ 1 ∧
    1-exp (-(N*z)) ≤ successes N z ∧ successes N z ≤ N*z := by
  have h0 := sub_nonneg.mpr hu
  have h1 := pow_le_one₀ h0 (sub_le_self 1 hz) (n := N)
  have he : (1-z)^N ≤ exp (-(N*z)) := by
    rw [← mul_neg,exp_nat_mul]
    exact pow_le_pow_left₀ h0 (by linarith [Real.add_one_le_exp (-z)]) N
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ -z by linarith) N
  rw [←sub_eq_add_neg] at hb
  unfold successes
  exact ⟨sub_nonneg.mpr h1,sub_le_self _ (pow_nonneg h0 N),sub_le_sub_left he _,by linarith⟩

theorem critical_product (N : ℕ → ℕ) (z : ℕ → ℝ) (hz : ∀ n, 0 ≤ z n)
    (ht : Tendsto z atTop (𝓝 0)) {c : ℝ} (h : Tendsto (fun n => N n*z n) atTop (𝓝 c)) :
    Tendsto (fun n => successes (N n) (z n)) atTop (𝓝 (1-exp (-c))) := by
  have hl := h.neg.div (ht.const_sub 1) (show (1:ℝ)-0 ≠ 0 by norm_num)
  rw [sub_zero,div_one] at hl
  have hh : Tendsto (fun n => (1-z n)^N n) atTop (𝓝 (exp (-c))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl.rexp h.neg.rexp ?_ ?_
    · filter_upwards [ht.eventually_lt_const zero_lt_one] with n hn
      have hp := sub_pos.mpr hn
      have hi := log_le_sub_one_of_pos (inv_pos.mpr hp)
      rw [log_inv] at hi
      have he : -(z n) / (1 - z n) ≤ log (1 - z n) := by
        rw [show -(z n)/(1-z n) = 1 - (1-z n)⁻¹ from by field_simp; ring]
        linarith
      rw [←log_le_log_iff (exp_pos _) (pow_pos hp _),log_exp,log_pow,Pi.div_apply,←mul_neg,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
    · filter_upwards [ht.eventually_lt_const zero_lt_one] with n hn
      exact (sub_le_sub_iff_left _).mp (amplification (N n) (hz n) hn.le).2.2.1
  exact hh.const_sub 1

namespace Campaign
variable {Ω X : Type*} {S E : Ω → Type*} [∀ ω, Fintype (E ω)]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype Ω] [∀ ω, Fintype (S ω)]
  (P : Campaign S E X) (C : Set X) (M a : ℕ) (u N : ℕ → ℕ) (ν : ℝ)

def regions (ε : ℝ) (k : ℕ) := successes (N (u k)) (P.Z C ε (u k))

theorem below (hc : IsClosed C) (h : P.best C M a < ((-ν:ℝ):EReal))
    (hu : Tendsto u atTop atTop) (ha : ∀ᶠ k in atTop, Nat.ModEq M (u k) a)
    (hp : ∀ ε n, P.Z C ε n ≤ 1) (hn : ∀ n, 0 < N n)
    (hN : Tendsto (fun n : ℕ => log (N n)/n) atTop (𝓝 ν)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Tendsto (P.regions C u N ε) atTop (𝓝 0) := by
  obtain ⟨q,hq,hq'⟩ := EReal.exists_between_coe_real h
  obtain ⟨d,hd,hd'⟩ := exists_between (show ν < -q by linarith [EReal.coe_lt_coe_iff.mp hq'])
  have hh := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hu
  have he := tendsto_exp_atBot.comp (hh.atTop_mul_const_of_neg (show d+q < 0 by linarith))
  filter_upwards [P.upper_estimate C M a hc hq] with ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · exact Eventually.of_forall fun k =>
      (amplification (N (u k)) (P.nonnegative ..) (hp ε _)).1
  filter_upwards [hu.eventually hε,ha,hu.eventually (eventually_gt_atTop 0),
    hu.eventually (hN.eventually_lt_const hd)] with k h1 h2 h3 h4
  have h5 : (N (u k):ℝ) ≤ exp (u k*d) := by
    exact (log_le_iff_le_exp (by exact_mod_cast hn _)).mp
      (((div_lt_iff₀' (by positivity : (0:ℝ) < u k)).mp h4).le)
  refine (amplification (N (u k)) (P.nonnegative ..) (hp ε _)).2.2.2.trans ?_
  change _ ≤ exp (u k * (d+q))
  rw [mul_add,exp_add]
  exact mul_le_mul h5 (h1 h2) (P.nonnegative ..) (exp_pos _).le

theorem above (hm : ∀ ω, Divisible (S ω) M) (h : ((-ν:ℝ):EReal) < P.best C M a)
    (hu : Tendsto u atTop atTop) (ha : ∀ᶠ k in atTop, Nat.ModEq M (u k) a)
    (hp : ∀ ε n, P.Z C ε n ≤ 1) (hn : ∀ n, 0 < N n)
    (hN : Tendsto (fun n : ℕ => log (N n)/n) atTop (𝓝 ν)) {ε : ℝ} (he : 0 < ε) :
    Tendsto (P.regions C u N ε) atTop (𝓝 1) := by
  obtain ⟨q,hq,hq'⟩ := EReal.exists_between_coe_real h
  obtain ⟨d,hd,hd'⟩ := exists_between (show -q < ν by linarith [EReal.coe_lt_coe_iff.mp hq])
  have hh := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hu
  have he' := tendsto_exp_atTop.comp (hh.atTop_mul_const (show 0 < d+q by linarith))
  have hl := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp he')).const_sub 1
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [hu.eventually (P.lower_estimate C M a hm hq' he),ha,
      hu.eventually (eventually_gt_atTop 0),
      hu.eventually (hN.eventually_const_lt hd')] with k h1 h2 h3 h4
    have h5 : exp (u k*d) ≤ (N (u k):ℝ) := by
      exact (le_log_iff_exp_le (by exact_mod_cast hn _)).mp
        (((lt_div_iff₀' (by positivity : (0:ℝ) < u k)).mp h4).le)
    refine le_trans ?_ (amplification (N (u k)) (P.nonnegative ..) (hp ε _)).2.2.1
    change 1-exp (-exp (u k*(d+q))) ≤ _
    rw [sub_le_sub_iff_left,exp_le_exp,neg_le_neg_iff,mul_add,exp_add]
    exact mul_le_mul h5 (h1 h2) (exp_pos _).le (Nat.cast_nonneg _)
  · exact Eventually.of_forall fun k =>
      (amplification (N (u k)) (P.nonnegative ..) (hp ε _)).2.1

end Campaign
end RenewableSelfRevision.Entry
