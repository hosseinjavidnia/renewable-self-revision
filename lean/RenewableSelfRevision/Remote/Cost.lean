import RenewableSelfRevision.Remote.Angle

noncomputable section
namespace RenewableSelfRevision.Remote
open Filter Real
open scoped Classical Topology

variable {a r p c : ℝ} {f g : ℕ → ℝ}

theorem cosine_cost (hg : Tendsto g atTop (𝓝 0))
    (h : Tendsto (fun n : ℕ => (n:ℝ)*g n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * (1 - cos (g n))) atTop (𝓝 (c^2/2)) := by
  have ht := hg.div_const 2
  rw [zero_div] at ht
  have hh := ((((continuous_sinc.tendsto 0).comp ht).mul (h.div_const 2)).pow 2).const_mul 2
  rw [sinc_zero,one_mul,show 2*(c/2)^2 = c^2/2 by ring] at hh
  refine hh.congr fun n => ?_
  have hi := cos_two_mul (g n/2)
  rw [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] at hi
  simp only [Function.comp_apply]
  by_cases hn : g n/2 = 0
  · simp [show g n = 0 by linarith]
  rw [show (n:ℝ)*g n / 2 = g n/2 * n by ring,sinc_of_ne_zero hn,
    ←mul_assoc,div_mul_cancel₀ _ hn,hi]
  linear_combination 2*(n:ℝ)^2 * sin_sq_add_cos_sq (g n/2)

theorem log_cost (hf : Tendsto f atTop (𝓝 1)) (hr : 0 < r)
    (h : Tendsto (fun n : ℕ => (n:ℝ)^2*(1-f n)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n:ℝ)^2*log (r/(r*f n))) atTop (𝓝 c) := by
  have hv := hf.eventually_const_lt zero_lt_one
  have h' := h.div hf one_ne_zero
  rw [div_one] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h h' ?_ ?_
  · filter_upwards [hv] with n hn
    rw [log_div hr.ne' (mul_pos hr hn).ne',log_mul hr.ne' hn.ne']
    exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos hn]) (sq_nonneg _)
  filter_upwards [hv] with n hn
  simp only [Pi.div_apply]
  rw [mul_div_assoc,div_mul_eq_div_div,div_self hr.ne',sub_div,div_self hn.ne']
  exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) (sq_nonneg _)

theorem discrete_cost (hp : 0 < p) (hp' : p < 1) :
    Tendsto (fun B : ℕ => (B:ℝ)^2*(1-root B p (angle p B))) atTop (𝓝 (π^2/2 * variance p)) := by
  have hr := root_one hp hp'
  have hs := hr.sub_const (1-2*p)
  have he : 0 < 1 - (1-2*p) := by linarith
  have ht := (((cosine_cost (angle_zero hp hp') (angle_scale hp hp')).mul hr).const_mul
    (2*(1-p))).div hs he.ne'
  rw [show 2*(1-p)*(π^2/2*1)/(1-(1-2*p)) = π^2/2 * variance p by
    unfold variance
    field_simp
    ring] at ht
  refine ht.congr' ?_
  filter_upwards [hs.eventually_const_lt he,large_exists hp hp'] with B hB hm
  simp only [Pi.div_apply]
  rw [div_eq_iff hB.ne',mul_assoc ((B:ℝ)^2) (1-root B p (angle p B)),hm.1.polynomial]
  ring

theorem swap_cost (ha : 0 < a) (hr : 0 < r) (hp : 0 < p) (hp' : p < 1) (s : Bool) :
    Tendsto (fun B : ℕ => (B:ℝ)^2*log (r / renewal a r p s B)) atTop
      (𝓝 (π^2/2 * ((1-p)/p))) := by
  refine (log_cost (root_one hp hp') hr (discrete_cost hp hp')).congr' ?_
  filter_upwards [large_exists hp hp'] with B hB
  rw [hB.1.factor_eq ha hr]

end RenewableSelfRevision.Remote
