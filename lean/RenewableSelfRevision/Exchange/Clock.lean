import RenewableSelfRevision.Formation.Races

noncomputable section
namespace RenewableSelfRevision.Exchange
open Filter Topology Set Real Finset
open scoped Classical

def factor (u l h K : ℝ) : ℝ := exp (-(u * (l+h))) * (1 - exp (-(K*h)))

def cover (m l h K x : ℝ) : ℝ := factor (m * exp (-x)) l h K

variable {m l h K x : ℝ}

theorem factor_mem {u : ℝ} (hu : 0 < u) (hl : 0 ≤ l) (hh : 0 < h) (hK : 0 < K) :
    factor u l h K ∈ Ioo (0:ℝ) 1 := by
  have he : exp (-(K*h)) < 1 := exp_lt_one_iff.mpr (by exact neg_neg_of_pos (by positivity))
  have hs : exp (-(u*(l+h))) < 1 := exp_lt_one_iff.mpr (by exact neg_neg_of_pos (by positivity))
  unfold factor
  exact ⟨mul_pos (exp_pos _) (sub_pos.mpr he),
    (mul_lt_of_lt_one_right (exp_pos _) (sub_lt_self _ (exp_pos _))).trans hs⟩

theorem smooth (m l h K : ℝ) : ContDiff ℝ ⊤ (cover m l h K) := by
  unfold cover factor
  fun_prop

theorem cover_derivative (m l h K x : ℝ) :
    HasDerivAt (cover m l h K) (m*exp (-x)*(l+h)*cover m l h K x) x := by
  have hh := ((((hasDerivAt_id' x).neg.exp.const_mul m).mul_const (l+h)).neg.exp).mul_const
    (1-exp (-(K*h)))
  convert hh using 1
  simp only [cover, factor, Pi.neg_apply]
  ring

theorem log_slope (m l h K x : ℝ) (hh : 0 < h) (hK : 0 < K) :
    deriv (cover m l h K) x / cover m l h K x = m*exp (-x)*(l+h) := by
  rw [(cover_derivative m l h K x).deriv, mul_div_cancel_right₀]
  exact (mul_pos (exp_pos _) (sub_pos.mpr
    (exp_lt_one_iff.mpr (show -(K*h) < 0 from neg_neg_of_pos (by positivity))))).ne'

theorem exp10 : exp (-10) < 0.00005 := by
  have he := pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num) (by decide : (10:ℕ) ≠ 0)
  rw [← exp_nat_mul] at he
  norm_num at he
  rw [exp_neg, inv_eq_one_div, div_lt_iff₀ (exp_pos _)]
  linarith

theorem covered (hm : 0 < m) (hl : 0 ≤ l) (he : m*(l+1) ≤ 0.0012) :
    0.99875 < cover m l 1 10 0 ∧ cover m l 1 10 0 < 1 ∧
    0 < deriv (cover m l 1 10) 0 / cover m l 1 10 0 ∧
    deriv (cover m l 1 10) 0 / cover m l 1 10 0 ≤ 0.0012 ∧
    m*l ≤ deriv (cover m l 1 10) 0 / cover m l 1 10 0 := by
  rw [log_slope m l 1 10 0 (by norm_num) (by norm_num)]
  simp only [cover, neg_zero, exp_zero, mul_one]
  refine ⟨?_,(factor_mem hm hl (by norm_num) (by norm_num)).2,by positivity,he, by linarith⟩
  have e1 : 0.9988 ≤ exp (-(m*(l+1))) := by linarith [add_one_le_exp (-(m*(l+1)))]
  have e2 : 0.99995 ≤ 1 - exp (-10) := by linarith [exp10]
  unfold factor
  rw [mul_one]
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul e1 e2 (by norm_num) (exp_pos _).le)



theorem trust_interval {a b : ℝ} (hm : 0 < m) (hl : 0 ≤ l) (hh : 0 < h) (hK : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ Icc a b, c ≤ cover m l h K y ∧
      c ≤ deriv (cover m l h K) y ∧
      m*exp (-b)*(l+h) ≤ deriv (cover m l h K) y / cover m l h K y ∧
      deriv (cover m l h K) y / cover m l h K y ≤ m*exp (-a)*(l+h) := by
  let d := m * exp (-b) * (l+h)
  have hc : 0 < cover m l h K a := (factor_mem (by positivity) hl hh hK).1
  have hd : 0 < d := by unfold d; positivity
  refine ⟨min (cover m l h K a) (d * cover m l h K a), by positivity, ?_⟩
  intro y hy
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hy.2)) hm.le)
    (show 0 ≤ l+h by positivity)
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hy.1)) hm.le)
    (show 0 ≤ l+h by positivity)
  have h3 : cover m l h K a ≤ cover m l h K y := by
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg h2))
      (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  rw [log_slope m l h K y hh hK, (cover_derivative m l h K y).deriv]
  exact ⟨(min_le_left _ _).trans h3,
    (min_le_right _ _).trans (mul_le_mul h1 h3 hc.le (hd.le.trans h1)),h1,h2⟩

theorem post_strobe {T ε : ℝ} (hT : 2 < T) (hm : 0 < m)
    (hε : ε ≤ 0.05) (hlo : ε / 128 < m*T) (hhi : m*T < ε/64) :
    factor m (T+T) 1 10 = exp (-(m*T)) * cover m T 1 10 0 ∧
    0.99875 < cover m T 1 10 0 ∧ cover m T 1 10 0 < 1 ∧
    ε / 128 < deriv (cover m T 1 10) 0 / cover m T 1 10 0 ∧
    deriv (cover m T 1 10) 0 / cover m T 1 10 0 ≤ 0.0012 := by
  obtain ⟨h₁,h₂,_,h₃,h₄⟩ := covered hm (l := T) (by linarith)
    (by linarith [mul_lt_mul_of_pos_left hT hm])
  refine ⟨?_,h₁,h₂,hlo.trans_le h₄,h₃⟩
  simp only [cover, factor,neg_zero,exp_zero,mul_one,← mul_assoc,← exp_add]
  ring_nf


end RenewableSelfRevision.Exchange
