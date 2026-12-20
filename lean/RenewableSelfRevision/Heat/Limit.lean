import RenewableSelfRevision.Heat.Tails
import RenewableSelfRevision.Robin.Rates

/-! Each fixed low mode converges. Its high partner vanishes by the
coefficient bound, even with arbitrary parity of the horizon. -/
noncomputable section
namespace RenewableSelfRevision.Heat
open Real Finset Filter Topology

theorem d_atTop : Tendsto d atTop atTop :=
  tendsto_atTop_mono (fun n => show (n:ℝ) ≤ d n by unfold d; linarith)
    tendsto_natCast_atTop_atTop

theorem angle_zero (j : ℕ) : Tendsto (fun N => angle N j) atTop (𝓝 0) :=
  d_atTop.const_div_atTop (k j)

theorem coeff_limit (j : ℕ) :
    Tendsto (fun N => coeff N j) atTop (𝓝 (2*(-1:ℝ)^j/k j)) := by
  have he := (Robin.slope_scale (f:=sin) (by simpa using hasDerivAt_sin 0) sin_zero
    (k_pos j)).comp d_atTop
  have ht := ((continuous_cos.tendsto _).comp ((angle_zero j).div_const 2)).const_mul ((-1:ℝ)^j)
  have hk := k_pos j
  rw [zero_div,cos_zero,mul_one] at ht
  have h := ht.div he (by positivity)
  rw [show (-1:ℝ)^j/(k j/2) = 2*(-1:ℝ)^j/k j by ring] at h
  exact h

variable {τ x : ℝ} {n i : ℕ → ℕ}

theorem power_limit (hn : Tendsto (fun N => (n N:ℝ)/(d N)^2) atTop (𝓝 τ)) (j : ℕ) :
    Tendsto (fun N => cos (angle N j)^(n N)) atTop
      (𝓝 (exp (-(1*(k j)^2*τ)/2))) := by
  have he := hn.mul ((Robin.sin_rate (k_pos j)).comp d_atTop)
  rw [show τ * (-(k j)^2/2) = -(1*(k j)^2*τ)/2 by ring] at he
  have hc := (continuous_cos.tendsto _).comp (angle_zero j)
  rw [cos_zero] at hc
  refine Tendsto.congr' ?_ ((continuous_exp.tendsto _).comp he)
  filter_upwards [hc.eventually_const_lt zero_lt_one] with N hN
  change 0 < cos (angle N j) at hN
  simp only [Function.comp_apply]
  have hd := d_pos N
  rw [show (n N:ℝ)/(d N)^2 * ((d N)^2 * log (cos (k j/d N))) =
      n N * log (cos (angle N j)) by unfold angle; field_simp,exp_nat_mul,exp_log hN]

theorem basis_limit (hi : Tendsto (fun N => (i N:ℝ)/d N) atTop (𝓝 x)) (j : ℕ) :
    Tendsto (fun N => basis N j (i N)) atTop (𝓝 (cos (k j*x))) := by
  have he := hi.add (d_atTop.const_div_atTop (1/2:ℝ))
  rw [add_zero] at he
  refine Tendsto.congr' ?_ ((continuous_cos.tendsto _).comp (he.const_mul (k j)))
  exact Eventually.of_forall fun _ => by simp only [Function.comp_apply,basis,angle]; ring_nf

theorem partner_limit (i n : ℕ → ℕ) (j : ℕ) :
    Tendsto (fun N => mode N (n N) (i N) (N-j)) atTop (𝓝 0) := by
  have ha : Tendsto (fun N : ℕ => N-j) atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [eventually_ge_atTop (k+j)] with N hN
    omega
  have hd : Tendsto (fun N : ℕ => (↑(N-j):ℝ)+1/2) atTop atTop :=
    tendsto_atTop_mono (fun N => le_add_of_nonneg_right (by norm_num))
      (tendsto_natCast_atTop_atTop.comp ha)
  apply squeeze_zero_norm' _ (hd.const_div_atTop 1)
  apply Eventually.of_forall
  intro N
  rw [Real.norm_eq_abs]
  refine (mode_bound ..).trans ?_
  rw [abs_pow]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _))).trans (coeff_bound (Nat.sub_le ..))

theorem pair_limit (hn : Tendsto (fun N => (n N:ℝ)/(d N)^2) atTop (𝓝 τ))
    (hi : Tendsto (fun N => (i N:ℝ)/d N) atTop (𝓝 x)) (j : ℕ) :
    Tendsto (fun N => pair N (n N) (i N) j) atTop (𝓝 (term 1 τ x j)) := by
  have he := (((coeff_limit j).mul (power_limit hn j)).mul (basis_limit hi j)).add
    (partner_limit i n j)
  rw [add_zero] at he
  refine Tendsto.congr' ?_ he
  filter_upwards [eventually_gt_atTop (2*j)] with N hN
  simp only [pair,if_pos hN,if_pos hN.le,mode]

theorem tail_sum (ht : 0 < τ) : Summable (fun j : ℕ => 4 * exp (-τ*j)) := by
  simp_rw [mul_comm (-τ),exp_nat_mul]
  exact (summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).mul_left _

theorem finite_limit (ht : 0 < τ) (hn : Tendsto (fun N => (n N:ℝ)/(d N)^2) atTop (𝓝 τ))
    (hi : Tendsto (fun N => (i N:ℝ)/d N) atTop (𝓝 x))
    (hi' : ∀ᶠ N in atTop, i N ≤ N+1) :
    Tendsto (fun N => walk N (n N) (i N)) atTop (𝓝 (u 1 τ x)) := by
  have he := tendsto_tsum_of_dominated_convergence (f:=fun N j => pair N (n N) (i N) j)
    (g:=term 1 τ x) (tail_sum ht) (pair_limit hn hi)
    ((hn.eventually_const_lt (half_lt_self ht)).mono
      (fun N hN j => pair_bound ht hN.le (i N) j))
  exact he.congr' (hi'.mono fun _ hN => (walk_tsum hN _).symm)

end RenewableSelfRevision.Heat
