import RenewableSelfRevision.Ensemble.Wave

open Real Set Matrix Finset Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Sparse
noncomputable section
namespace RenewableSelfRevision.Ensemble.Profiles

variable {b u q v t : ℝ} {M i n : ℕ}

theorem log_cost {A a : ℝ} (hA : 0 < A) (ha : 0 < a) :
    (A-a)/A ≤ log (A/a) ∧ log (A/a) ≤ (A-a)/a := by
  have he := log_le_sub_one_of_pos (div_pos ha hA)
  have hh := log_le_sub_one_of_pos (div_pos hA ha)
  constructor
  all_goals
    rw [log_div ha.ne' hA.ne'] at he
    rw [log_div hA.ne' ha.ne'] at hh
    simp only [sub_div,div_self hA.ne',div_self ha.ne',log_div hA.ne' ha.ne']
    linarith

theorem mode_loss (L : Law b u q v) (hd : q = demand b u v) (ht : 0 < t) :
    Tendsto (fun M : ℕ => (M:ℝ)^2*log (ideal b u v / mode b u q v t M))
      atTop (𝓝 (q*(1-q)*t^2)) := by
  have hs : Tendsto (fun M : ℕ => (M:ℝ)*gap t M) atTop (𝓝 t) := by
    have hh := ((gap_limit t).div_const 2).const_sub t
    rw [zero_div,sub_zero] at hh
    exact hh.congr fun M => by dsimp [gap];field_simp;ring
  have hk := (continuous_sinc.tendsto (0/2)).comp ((gap_limit t).div_const 2)
  have hk' : Tendsto (fun M : ℕ => sinc (gap t M/2)) atTop (𝓝 1) := by
    simpa using hk
  have he : Tendsto (fun M : ℕ => (M:ℝ)^2*(ideal b u v - mode b u q v t M))
      atTop (𝓝 (debit u q v*t^2)) := by
    have hh := ((hs.mul hk').pow 2).const_mul (debit u q v)
    rw [mul_one] at hh
    refine hh.congr fun M => ?_
    have hp : 0 < gap t M := by unfold gap;positivity
    have hcos : 1-cos (gap t M) = 2*(sin (gap t M/2))^2 := by
      have hw := cos_two_mul (gap t M/2)
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hw
      linarith [sin_sq_add_cos_sq (gap t M/2)]
    dsimp [mode]
    rw [hcos,sinc_of_ne_zero (half_pos hp).ne']
    field_simp
    ring
  have he' : debit u q v*t^2/ideal b u v = q*(1-q)*t^2 := by
    rw [activity L,←hd]
    have := L.pos
    field_simp
  have hu := he.div (mode_limit b u q v t) L.pos.ne'
  have hl := he.div_const (ideal b u v)
  rw [he'] at hl hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  all_goals
    filter_upwards [(mode_limit b u q v t).eventually_const_lt L.pos] with M hm
    try rw [Pi.div_apply]
    rw [mul_div_assoc]
    first | exact mul_le_mul_of_nonneg_left (log_cost L.pos hm).1 (sq_nonneg _)
          | exact mul_le_mul_of_nonneg_left (log_cost L.pos hm).2 (sq_nonneg _)

def cost (q : ℝ) := π^2*q*(1-q)/4

theorem critical_window (L : Law b u q v) (hd : q = demand b u v)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Set.Ioo (0:ℝ) (π/2), ∀ᶠ M : ℕ in atTop,
      cost q - δ < (M:ℝ)^2 * log (ideal b u v / mode b u q v t M) ∧
      (M:ℝ)^2 * log (ideal b u v / mode b u q v (π/2) M) < cost q + δ := by
  have he : q*(1-q)*(π/2)^2 = cost q := by unfold cost;ring
  have hh : Continuous (fun t : ℝ => q*(1-q)*t^2) := by fun_prop
  obtain ⟨t,⟨ht,hg⟩,hp⟩ := (((eventually_nhdsWithin_of_eventually_nhds
    (eventually_gt_nhds pi_div_two_pos)).and (show ∀ᶠ t : ℝ in 𝓝[<] (π/2), t < π/2
      from self_mem_nhdsWithin)).and
    ((hh.continuousWithinAt (x:=π/2) (s:=Set.Iio _)).eventually
      (lt_mem_nhds (show cost q - δ < q*(1-q)*(π/2)^2 by linarith)))).exists
  exact ⟨t,⟨ht,hg⟩,((mode_loss L hd ht).eventually_const_lt hp).and
    ((mode_loss L hd pi_div_two_pos).eventually_lt_const (by linarith))⟩

theorem sharp (L : Law b u q v) (hd : q = demand b u v) :
    Tendsto (fun M : ℕ => (M:ℝ)^2 * log (ideal b u v / rho (stock b u q v M)))
      atTop (𝓝 (π^2*q*(1-q)/4)) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨t,ht,he⟩ := critical_window L hd hδ
  filter_upwards [he,critical_lower L hd,critical_upper L hd ht] with M h hl hu
  have hp := hl.1.trans_le hl.2.1
  have h₁ := mul_le_mul_of_nonneg_left (log_le_log (div_pos L.pos hu.1)
    (div_le_div_of_nonneg_left L.pos.le hp hu.2.1)) (sq_nonneg (M:ℝ))
  have h₂ := mul_le_mul_of_nonneg_left (log_le_log (div_pos L.pos hp)
    (div_le_div_of_nonneg_left L.pos.le hl.1 hl.2.1)) (sq_nonneg (M:ℝ))
  rw [Real.dist_eq,abs_lt]
  unfold cost at h
  constructor <;> linarith [h.1,h.2]
end RenewableSelfRevision.Ensemble.Profiles
