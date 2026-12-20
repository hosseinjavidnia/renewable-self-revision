import RenewableSelfRevision.JointLearning.Episode

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning RenewableSelfRevision.Response MeasureTheory ProbabilityTheory
open RenewableSelfRevision.Response.Assay
variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m} [IsProbabilityMeasure μ]
    {τ α δ n : ℝ}

def releaseCount (ε δ p x : ℝ) :=
  32/(3*δ^2)*(log (4/(ε*(1-exp (-x)))) + log (1/p))

theorem exact_split {ε x p : ℝ} (δ : ℝ) :
    let a := ε*(1-exp (-x))/2
    a+a = ε*(1-exp (-x)) ∧
    releaseCount ε δ p x = 32/(3*δ^2)*(log (2/a)+log (1/p)) := by
  dsimp only
  constructor
  · ring
  rw [releaseCount,div_div_eq_mul_div]
  norm_num

theorem sufficient (T : Assay μ F) (hτ : 0 < τ) (hδ : 0 < δ)
    (hd : T.Drift δ 2) {ε x : ℝ} (he : 0 < ε) (hx : 0 < x)
    (hn : releaseCount ε δ ((half τ).real (band δ)) x ≤ n)
    (v : ℕ → Ω → ℝ)
    (hv : ∀ k ω, T.count k ω = n → formula τ n (T.total k ω)/2 ≤ v k ω) :
    let a := ε*(1-exp (-x))/2
    μ.real (T.miss n (fun k ω => 1/a ≤ v k ω)) ≤ exp (-(n*δ^2/8)) := by
  have hh := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hx))
  rw [(exact_split δ).2] at hn
  simpa only [show (2:ℝ)*2^2 = 8 by norm_num] using
    T.half_power hτ hδ (by norm_num) hd (by positivity) hn hv

theorem logarithmic {ε : ℝ} (he : 0 < ε) (δ p : ℝ) :
    Tendsto (fun x => releaseCount ε δ p x - 32/(3*δ^2)*log (1/x)) (𝓝[>] 0)
      (𝓝 (32/(3*δ^2)*(log (4/ε)+log (1/p)))) := by
  have hd : HasDerivAt (fun x : ℝ => 1-exp (-x)) 1 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).neg.exp).const_sub 1)
  have ht : Tendsto (fun x => (1-exp (-x))/x) (𝓝[>] 0) (𝓝 1) := by
    simpa [div_eq_inv_mul] using hd.tendsto_slope_zero_right
  have h := ((((ht.log one_ne_zero).const_sub (log (4/ε))).add_const
    (log (1/p))).const_mul (32/(3*δ^2)))
  rw [log_one,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  have hp := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hx'))
  rw [releaseCount,log_div hp.ne' hx'.ne',log_div (by positivity) he.ne',
    log_div (by positivity) (mul_pos he hp).ne',log_mul he.ne' hp.ne',
    log_div one_ne_zero hx'.ne',log_one]
  ring

theorem finite_levels {ε x : ℝ} (he : 0 < ε) (hx : 0 < x) :
    ∃ (s a : ℚ), exp (-x) < s ∧ (s:ℝ) < 1 ∧ 0 < (a:ℝ) ∧
      (a:ℝ)+a < ε*(1-s)/2 := by
  obtain ⟨s,hs,hs'⟩ := exists_rat_btwn (exp_lt_one_iff.mpr (neg_neg_of_pos hx))
  have hh := sub_pos.mpr hs'
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (show 0 < ε*(1-s)/4 by positivity)
  exact ⟨s,a,hs,hs',ha,by linarith⟩

theorem impossible_split {a b ε : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ¬ a+b ≤ ε*(1-exp (-0)) := by simp;linarith

theorem spare {a b ε s D : ℝ} (hs : s < 1) (he : 0 < ε)
    (ha : a+b < ε*(1-s)/2) :
    ∀ᶠ u in 𝓝 (0:ℝ), (a+b+(1-exp (-(u*D))))/(1-s) < ε := by
  have hh : ContinuousAt (fun u => (a+b+(1-exp (-(u*D))))/(1-s)) 0 := by fun_prop
  refine hh.eventually_lt continuousAt_const ?_
  rw [div_lt_iff₀ (sub_pos.mpr hs),zero_mul,neg_zero,exp_zero,sub_self,add_zero]
  linarith [mul_pos he (sub_pos.mpr hs)]

end RenewableSelfRevision.JointLearning

