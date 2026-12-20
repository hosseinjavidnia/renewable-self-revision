import RenewableSelfRevision.Upper.Pressure

/-! A capped coordinate of positive variance gives strict loss already at
zero terminal price. No joint density or positive determinant is needed. -/
noncomputable section
namespace RenewableSelfRevision.Upper
open Markov.Law MeasureTheory ProbabilityTheory Coefficient Filter Topology
open scoped NNReal
variable {ι κ E : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (X : E →L[ℝ] (κ → ℝ)) (G : Set (κ → ℝ))
    (L : (ι → ℝ) →L[ℝ] E)

theorem tail_positive (f : E →L[ℝ] ℝ) (hv : 0 < Wiener.energy L f) (b : ℝ) :
    0 < (Wiener.window L 1).real
      {w | b < f (w (Wiener.lastTime zero_le_one))} := by
  let t := Wiener.lastTime zero_le_one
  have h : b+1 ∈ (gaussianReal 0 (1*Wiener.energy L f)).support :=
    (gaussianReal_absolutelyContinuous' 0 (mul_pos one_pos hv).ne').support_mono
      (by rw [Measure.support_eq_univ]; trivial)
  have a := (Measure.mem_support_iff_forall _).mp h (Set.Ioi b)
    (isOpen_Ioi.mem_nhds (show b < b+1 by linarith))
  rw [← (Wiener.endpoint_projection L f 1).map_eq,
    Measure.map_apply (show Measurable (fun w : C(ℝ≥0,E) => f (w 1)) from
      f.continuous.measurable.comp (Wiener.eval_measurable _))
      measurableSet_Ioi] at a
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  rw [Wiener.window,Measure.map_apply (Wiener.restrictPath_measurable _)
    (show MeasurableSet {w : C(Time 1,E) | b < f (w (Wiener.lastTime zero_le_one))} from
      measurableSet_lt measurable_const (f.continuous.measurable.comp (Wiener.window_eval t)))]
  exact a.ne'

theorem unit_strict (hc : IsClosed G) (j : κ) {b : ℝ}
    (hb : ∀ y ∈ G, y j ≤ b)
    (hv : 0 < Wiener.energy L ((ContinuousLinearMap.proj j).comp X)) :
    fullMass X G L 0 1 < 1 := by
  let t := Wiener.lastTime zero_le_one
  let f := (ContinuousLinearMap.proj j).comp X
  let A := {w : C(Time 1,E) | b < f (w t)}
  have hm : MeasurableSet A :=
    measurableSet_lt measurable_const (f.continuous.measurable.comp (Wiener.window_eval t))
  have hp := tail_positive L f hv b
  have sub : Wiener.project X 1 ⁻¹' Wiener.reflectedEvent 1 G 0 ⊆ Aᶜ := by
    intro w hw h
    let v := Wiener.project X 1 w
    have e := (reflected_bounds (Wiener.prefix_bounded v t j) 0 (v t j)).1
    rw [zero_add] at e
    exact (not_lt.mpr (e.trans (hb _ (hw t)))) h
  rw [full_eq X G L 0 zero_le_one hc,brownianMass]
  simp only [Wiener.terminalWeight,ContinuousLinearMap.zero_apply,
    Real.exp_zero,setIntegral_const,smul_eq_mul,mul_one]
  refine lt_of_le_of_lt (measureReal_mono sub) ?_
  rw [measureReal_compl hm]
  simpa [A,t] using sub_lt_self (1:ℝ) hp

variable [CompleteSpace E]
theorem zero_price_negative (hd : Downward G) (hn : ∀ y ∈ G, 0 ≤ y) (hc : IsClosed G)
    {γ : ℝ} (hγ : 0 < γ) (hg : (fun _ => γ) ∈ G) (j : κ) {b : ℝ}
    (hb : ∀ y ∈ G, y j ≤ b)
    (hv : 0 < Wiener.energy L ((ContinuousLinearMap.proj j).comp X)) :
    fullPressure X G L 0 < 0 := by
  have ht : fullPressure X G L 0 ≤ Real.log (fullMass X G L 0 1) / 1 :=
    pressure_le (resources X) 0 L (region_down G hd) (region_nonneg G hn)
      (region_closed G hc) hγ hg one_pos
  rw [div_one] at ht
  exact ht.trans_lt (Real.log_neg (full_pos X G L 0 hd hn hc hγ hg zero_le_one)
    (unit_strict X G L hc j hb hv))

end RenewableSelfRevision.Upper
