import RenewableSelfRevision.Remote.Killed

noncomputable section
namespace RenewableSelfRevision.Remote.Killed
open Markov Markov.Law RobinPass Real Set Filter Topology
open scoped Classical

variable {x d h ε σ T c : ℝ}

theorem lower (hd : 0 < d) (hh : 0 ≤ h) (hh' : 2*h ≤ d)
    (hx : x ∈ Icc (-h) (d+h)) (n : ℕ) :
    phi d x * freq d h ^ n ≤ mass d h x n := by
  have hc := freq_nonneg hd hh hh'
  induction n generalizing x with
  | zero =>
    rw [pow_zero,mul_one]
    by_cases he : x ∈ Icc 0 d
    · rw [initial he]
      exact sin_le_one _
    rw [killed he]
    exact phi_out hd he (by linarith [hx.1]) (by linarith [hx.2])
  | succ n ih =>
    by_cases he : x ∈ Icc 0 d
    · rw [step he,pow_succ',←mul_assoc,mul_comm (phi d x),←eigen,div_mul_eq_mul_div,add_mul]
      exact div_le_div_of_nonneg_right (add_le_add (ih ⟨by linarith [he.1],by linarith [he.2]⟩)
        (ih ⟨by linarith [he.1],by linarith [he.2]⟩)) (by norm_num)
    rw [killed he]
    exact mul_nonpos_of_nonpos_of_nonneg (phi_out hd he (by linarith [hx.1]) (by linarith [hx.2]))
      (pow_nonneg hc _)

def wider (d ε : ℝ) := d+2*ε

theorem floor_exists (hd : 0 < d) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc 0 d, c ≤ phi (wider d ε) (x+ε) := by
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hd.le)
    (f:=fun y => phi (wider d ε) (y+ε)) (by unfold phi; fun_prop)
  refine ⟨_,phi_positive (x:=x+ε) (d:=wider d ε) ⟨by linarith [hx.1],?_⟩,fun y hy => hmin hy⟩
  unfold wider
  linarith [hx.2]

theorem upper (hd : 0 < d) (he : 0 < ε) (hc : ∀ x ∈ Icc 0 d, c ≤ phi (wider d ε) (x+ε))
    (hh : 0 ≤ h) (hh' : h ≤ ε) (hx : x ∈ Icc (-h) (d+h)) (n : ℕ) :
    c * mass d h x n ≤ phi (wider d ε) (x+ε) * freq (wider d ε) h ^ n := by
  have hd' : 0 < wider d ε := by unfold wider; positivity
  have hp := freq_nonneg hd' hh (by unfold wider; linarith)
  have ho {y : ℝ} (hy : y ∈ Icc (-h) (d+h)) (hy' : y ∉ Icc 0 d) (n : ℕ) :
      c * mass d h y n ≤ phi (wider d ε) (y+ε) * freq (wider d ε) h ^ n := by
    rw [killed hy',mul_zero]
    exact mul_nonneg (phi_nn hd' ⟨by linarith [hy.1],by unfold wider; linarith [hy.2]⟩)
      (pow_nonneg hp _)
  induction n generalizing x with
  | zero =>
    by_cases hs : x ∈ Icc 0 d
    · rw [pow_zero,initial hs,mul_one,mul_one]
      exact hc x hs
    exact ho hx hs _
  | succ n ih =>
    by_cases hs : x ∈ Icc 0 d
    · rw [step hs,pow_succ',←mul_assoc,mul_comm (phi _ _),←eigen,
        show x+ε+h=x+h+ε by ring,show x+ε-h=x-h+ε by ring,
        div_mul_eq_mul_div,add_mul,←mul_div_assoc,mul_add]
      exact div_le_div_of_nonneg_right (add_le_add (ih ⟨by linarith [hs.1],by linarith [hs.2]⟩)
        (ih ⟨by linarith [hs.1],by linarith [hs.2]⟩)) (by norm_num)
    exact ho hx hs _

def cost (σ d : ℝ) := σ^2 * π^2 / (2*d^2)

theorem power_limit (hs : 0 < σ) (hd : 0 < d) (ht : 0 < T) :
    Tendsto (fun n : ℕ => freq d (σ/n) ^ horizon T n) atTop
      (𝓝 (exp (-(cost σ d)*T))) := by
  let k := π/d * σ
  have hk : 0 < k := by unfold k; positivity
  have hp := (((Robin.sin_rate hk).mul (Upper.horizon_tendsto ht)).rexp).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have he : -(k^2)/2 = -(cost σ d) := by unfold k cost; field_simp
  rw [he] at hp
  have hc := (continuous_cos.tendsto 0).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop k)
  rw [cos_zero] at hc
  refine hp.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),hc.eventually_const_lt one_pos] with n hn hv
  simp only [Function.comp_apply] at hv ⊢
  rw [show freq d (σ/n) = cos (k/n) by unfold freq k; rw [mul_div_assoc],
    ←exp_log (pow_pos hv (horizon T n)),log_pow]
  congr 1
  field_simp

end RenewableSelfRevision.Remote.Killed
