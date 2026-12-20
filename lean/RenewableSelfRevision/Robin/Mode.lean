import RenewableSelfRevision.Robin.Continuous

/-! Extend exact finite-difference modes to a slightly larger interval. -/
noncomputable section
namespace RenewableSelfRevision.Robin
open Filter Real Topology Set

structure Mode (a u : ℝ) where
  s : ℝ → ℝ
  v : ℝ → ℝ
  d : ℝ → ℝ
  deriv : ∀ t, HasDerivAt s (v t) t
  cv : Continuous v
  bc : -v 1 = a * s 1
  pos : ∀ t ∈ Ioc 0 1, 0 < s t
  ext : ∀ᶠ t in 𝓝[<] 0, s t < 0
  avg : ∀ t N, s (t-1/N) + s (t+1/N) = 2*d N*s t
  tend : Tendsto d atTop (𝓝 1)
  logRate : Tendsto (fun N => N^2*log (d N)) atTop (𝓝 (-u/2))

theorem has_mode {a u : ℝ} (h : Ground a u) : Nonempty (Mode a u) := by
  cases h with
  | @wave k hk =>
    have hp := hk.1
    refine ⟨⟨fun t => sin (k*t),fun t => k*cos (k*t),fun N => cos (k/N),
      ?_,by fun_prop,?_,?_,?_,?_,?_,sin_rate hp⟩⟩
    · intro t
      simpa only [mul_one,mul_comm (cos _)] using ((hasDerivAt_id' t).const_mul k).sin
    · simp only [mul_one,beta,div_mul_cancel₀ _ (sin_pos_of_pos_of_lt_pi hk.1 hk.2).ne',neg_mul]
    · intro t ht
      exact sin_pos_of_pos_of_lt_pi (mul_pos hp ht.1)
        ((mul_le_of_le_one_right hp.le ht.2).trans_lt hk.2)
    · filter_upwards [self_mem_nhdsWithin,
        (eventually_gt_nhds (show (-1:ℝ) < 0 by norm_num)).filter_mono nhdsWithin_le_nhds] with t ht ht'
      have hl := sin_pos_of_pos_of_lt_pi (x := -(k*t))
        (neg_pos.mpr (mul_neg_of_pos_of_neg hp ht))
        (by nlinarith [hk.2])
      simpa using hl
    · intro t N
      simp only [mul_sub,mul_add,mul_one_div,sin_sub,sin_add]
      ring
    · simpa only [Function.comp_def,cos_zero] using
        (continuous_cos.tendsto 0).comp (tendsto_id.const_div_atTop k)
  | flat =>
    refine ⟨⟨fun t => t,fun _ => 1,fun _ => 1,hasDerivAt_id',by fun_prop,
      by norm_num,fun _ ht => ht.1,self_mem_nhdsWithin,fun _ _ => by ring,
      tendsto_const_nhds,?_⟩⟩
    simp
  | @decay k hk =>
    refine ⟨⟨fun t => sinh (k*t),fun t => k*cosh (k*t),fun N => cosh (k/N),
      ?_,by fun_prop,?_,?_,?_,?_,?_,by simpa using hyperbolic_rate hk⟩⟩
    · intro t
      simpa only [mul_one,mul_comm (cosh _)] using ((hasDerivAt_id' t).const_mul k).sinh
    · simp only [mul_one,gamma,div_mul_cancel₀ _ (sinh_pos_iff.mpr hk).ne',neg_mul]
    · intro t ht
      exact sinh_pos_iff.mpr (mul_pos hk ht.1)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using (sinh_pos_iff.mpr (neg_pos.mpr (mul_neg_of_pos_of_neg hk ht)))
    · intro t N
      simp only [mul_sub,mul_add,mul_one_div,sinh_sub,sinh_add]
      ring
    · simpa only [Function.comp_def,cosh_zero] using
        (continuous_cosh.tendsto 0).comp (tendsto_id.const_div_atTop k)

end RenewableSelfRevision.Robin
