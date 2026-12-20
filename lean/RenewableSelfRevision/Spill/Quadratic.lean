import RenewableSelfRevision.Spill.Response
noncomputable section
namespace RenewableSelfRevision.Spill
open Set MeasureTheory Filter Topology Real Coefficient LogConcave
open scoped NNReal Classical
variable {ι κ E : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T γ : ℝ} (X : E →L[ℝ] (κ → ℝ)) (G : Set (κ → ℝ)) (L : (ι → ℝ) →L[ℝ] E)

omit [Fintype κ] in
theorem scale (g : E →L[ℝ] ℝ) (u : ℝ) :
    quadratic L (u • g) = u^2 * quadratic L g := by
  simp only [quadratic,Wiener.energy_real,ContinuousLinearMap.smul_apply, smul_eq_mul,
    mul_pow,←Finset.mul_sum,mul_div_assoc]

theorem origin : quadratic L 0 = 0 := by simp [quadratic,Wiener.energy_real]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
variable (hd : Joint.Geometry G γ) (ht : 0 < T)

include hd ht in
theorem majorant (g : E →L[ℝ] ℝ) :
    rate X G L T g - rate X G L T 0 ≤ response X G L ht g + quadratic L g := by
  have hh : Tendsto (fun u : ℝ => response X G L ht g + (1+u)*quadratic L g)
      (𝓝[>] 0) (𝓝 (response X G L ht g + quadratic L g)) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).add
      (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))).mul_const (quadratic L g)
      |>.const_add (response X G L ht g)
  apply ge_of_tendsto hh
  filter_upwards [self_mem_nhdsWithin] with u hu
  have h : 0 < u := hu
  have hc : u/(1+u) + 1/(1+u) = 1 := by field_simp; ring
  have he := (upper_shape X G L hd ht).2 (mem_univ g) (mem_univ ((-u) • g))
    (show 0 ≤ u/(1+u) by positivity) (show (0:ℝ) ≤ 1/(1+u) by positivity) hc
  have hz : (u/(1+u)) • g + (1/(1+u)) • ((-u) • g) = 0 := by
    rw [smul_smul,←add_smul,show u/(1+u)+1/(1+u)*(-u) = 0 by ring,zero_smul]
  simp only [hz,smul_eq_mul,origin,sub_zero,scale] at he
  have hs := supporting X G L hd ht ((-u) • g)
  rw [rescale] at hs
  have hp := mul_le_mul_of_nonneg_left he (show 0 ≤ 1+u by positivity)
  have heq : (1+u) * (u/(1+u)) = u := by field_simp
  have hq : (1+u) * (1/(1+u)) = 1 := by field_simp
  rw [mul_add,←mul_assoc,heq,←mul_assoc (1+u) (1/(1+u)),hq] at hp
  apply le_of_mul_le_mul_left _ h
  linarith

end RenewableSelfRevision.Spill
