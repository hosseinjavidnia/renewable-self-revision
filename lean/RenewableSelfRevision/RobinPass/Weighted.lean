import RenewableSelfRevision.RobinPass.Cuts

/-! Squeeze the weighted walk mass between a strict event and a closed
event with allowance 2/N. The terminal price uses the actual endpoint. -/
noncomputable section
namespace RenewableSelfRevision.RobinPass
open Markov Markov.Law Reserve Coefficient Service Upper MeasureTheory Filter Topology
open scoped Classical
variable {N T : ℝ} (ht : 0 ≤ T) (b : ℝ) {w : List Bool}

theorem strict_open (T : ℝ) : IsOpen (strictEvent X T) := by
  let G := {v : C(Wiener.Time T, Unit → ℝ) | ∃ d : ℝ, d < 1 ∧ ∀ t j,
    Wiener.reflectionAt 0 v t j ≤ d}
  suffices IsOpen G from this.preimage (Wiener.project_continuous X T)
  apply Metric.isOpen_iff.mpr
  rintro v ⟨d,hd,h⟩
  refine ⟨(1-d)/4,by linarith,?_⟩
  intro u hu
  rw [Metric.mem_ball] at hu
  refine ⟨(1+d)/2,by linarith,fun t j => ?_⟩
  have he := (Wiener.reflection_lipschitz 0 t j).dist_le_mul u v
  rw [Real.dist_eq] at he
  simp only [NNReal.coe_ofNat] at he
  linarith [(abs_le.mp he).2,h t j]

include ht in
theorem strict_ae :
    strictEvent X T =ᵐ[Wiener.window L T]
      Wiener.project X T ⁻¹' Wiener.reflectedEvent T (box Unit) 0 := by
  apply ae_eq_of_subset_of_measure_ge (strict_sub X) _ (strict_open T).measurableSet.nullMeasurableSet
    (measure_ne_top (Wiener.window L T) _)
  apply (ENNReal.toReal_le_toReal (measure_ne_top (Wiener.window L T) _) (measure_ne_top (Wiener.window L T) _)).mp
  exact (no_ceiling_mass X L ht).ge

def strictWeight := (strictEvent X T).indicator (Wiener.terminalWeight ht (price b))

theorem strict_integral :
    (∫ v, strictWeight ht b v ∂Wiener.window L T) =
      fullMass X (box Unit) L (price b) T := by
  rw [strictWeight,integral_indicator (strict_open T).measurableSet,
    full_eq X _ _ _ ht box_geometry.compact.isClosed,brownianMass]
  exact setIntegral_congr_set (strict_ae ht)

theorem weight_endpoint (hw : w.length = horizon T N) :
    Wiener.terminalWeight ht (price b) (Q.scaledPath Y () T N w) =
      Real.exp (b * Q.accumulated Y () w / N) := by
  rw [Wiener.terminalWeight,Wiener.lastTime,Q.full_endpoint Y () ht N hw]
  simp only [price,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,
    smul_eq_mul,div_eq_mul_inv]
  ring_nf

theorem walk_lower (hN : 0 < N) :
    (∫ v, strictWeight ht b v ∂(Q.sequenceLaw (T:=T) Y () N : Measure C(Time T,ℝ))) ≤
      mass b N (horizon T N) := by
  rw [sequenceLaw,distribution_integral]
  refine Q.expect_mono fun w hw => ?_
  by_cases h : Q.scaledPath Y () T N w ∈ strictEvent X T
  · rw [strictWeight,Set.indicator_of_mem h,if_pos (continuous_safe ht hN hw h),
      weight_endpoint ht b hw]
  · rw [strictWeight,Set.indicator_of_notMem h]
    split <;> positivity

theorem walk_upper (hN : 0 < N) :
    mass b N (horizon T N) ≤
      ∫ v, Upper.weight ht (price b) (relaxed T (box Unit) X) (2/N,v)
        ∂(Q.sequenceLaw (T:=T) Y () N : Measure C(Time T,ℝ)) := by
  rw [sequenceLaw,distribution_integral]
  refine Q.expect_mono fun w hw => ?_
  split_ifs with h
  · rw [Upper.weight,Set.indicator_of_mem (safe_relaxed ht hN hw h)]
    exact (weight_endpoint ht b hw).symm.le
  · exact weight_nn ..

end RenewableSelfRevision.RobinPass
