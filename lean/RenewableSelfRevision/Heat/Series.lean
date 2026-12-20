import RenewableSelfRevision.Heat.Limit

/-! Continuity at every positive time, with a summable envelope locally
uniform in time and independent of the initial deficit. -/
noncomputable section
namespace RenewableSelfRevision.Heat
open Real Filter Topology
variable {v τ δ x : ℝ}

theorem term_bound (hδ : 0 < δ) (ht : δ ≤ τ) (x : ℝ) (j : ℕ) :
    ‖term 1 τ x j‖ ≤ 4 * exp (-δ*j) := by
  have hk : 2*((j:ℝ)+1/2) ≤ k j := by
    rw [k,mul_comm 2]
    exact mul_le_mul_of_nonneg_left two_le_pi (by positivity)
  have he : (j:ℝ) ≤ (k j)^2/2 := by
    have hu := pow_le_pow_left₀ (by positivity) hk 2
    nlinarith [sq_nonneg (j:ℝ),Nat.cast_nonneg (α:=ℝ) j]
  have hp := k_pos j
  rw [term,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (exp_pos _)]
  refine (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans ?_
  apply mul_le_mul _ _ (exp_pos _).le (by norm_num)
  · rw [abs_div,abs_of_pos hp,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,
      abs_of_pos two_pos,div_le_iff₀ hp]
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  · rw [exp_le_exp]
    linarith [mul_le_mul he ht hδ.le (by positivity)]

theorem term_time (v τ x : ℝ) (j : ℕ) : term v τ x j = term 1 (v*τ) x j := by
  unfold term
  ring_nf

theorem u_time (v τ x : ℝ) : u v τ x = u 1 (v*τ) x := tsum_congr (term_time v τ x)

theorem term_summable (hv : 0 < v) (ht : 0 < τ) (x : ℝ) : Summable (term v τ x) :=
  Summable.of_norm_bounded (tail_sum (mul_pos hv ht)) fun j => by
    rw [term_time]
    exact term_bound (mul_pos hv ht) le_rfl _ _

theorem u_limit {α : Type*} {l : Filter α} {s y : α → ℝ} (ht : 0 < τ)
    (hs : Tendsto s l (𝓝 τ)) (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun n => u 1 (s n) (y n)) l (𝓝 (u 1 τ x)) := by
  apply tendsto_tsum_of_dominated_convergence (f:=fun n j => term 1 (s n) (y n) j)
    (g:=term 1 τ x) (tail_sum (half_pos ht))
  · intro j
    have hh : Tendsto (fun n => term 1 (s n) (y n) j) l (𝓝 (term 1 τ x j)) := by
      unfold term
      refine Tendsto.mul (Tendsto.const_mul _ ?_) ?_
      · exact (continuous_exp.tendsto _).comp (((hs.const_mul (1*(k j)^2)).neg).div_const 2)
      · exact (continuous_cos.tendsto _).comp (hy.const_mul (k j))
    exact hh
  · exact (hs.eventually_const_lt (half_lt_self ht)).mono
      (fun a ha j => term_bound (half_pos ht) ha.le _ _)

theorem u_wall (v τ : ℝ) : u v τ 1 = 0 := by
  have he (j : ℕ) : cos (k j) = 0 := by
    rw [show k j = π/2+j*π by unfold k; ring,cos_add_nat_mul_pi,cos_pi_div_two,mul_zero]
  simp [u,term,he]

end RenewableSelfRevision.Heat
