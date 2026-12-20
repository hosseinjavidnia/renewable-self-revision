import RenewableSelfRevision.Upper.Dilate

/-! The finite-time identity precedes the limiting pressure identity. -/
noncomputable section
namespace RenewableSelfRevision.Upper
open Markov.Law MeasureTheory Coefficient Filter Topology
open scoped NNReal
variable {ι κ E : Type*} [Fintype κ] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] {b T : ℝ} (hb : 0 < b)
    (X : E →L[ℝ] (κ → ℝ)) (G : Set (κ → ℝ))
    (L : (ι → ℝ) →L[ℝ] E) (g : E →L[ℝ] ℝ)

include hb in
theorem shrink_law : MeasurePreserving (shrink b) (Wiener.law L) (Wiener.law L) := by
  let a : ℝ≥0 := ⟨b^2,sq_nonneg b⟩
  have ha : 0 < a := NNReal.coe_lt_coe.mp (sq_pos_of_pos hb)
  have he := Wiener.rescale_law L ha
  rw [show (a:ℝ) = b^2 from rfl,Real.sqrt_sq hb.le] at he
  exact he

omit [CompleteSpace E] in
theorem mass_map {f : C(ℝ≥0,E) → C(ℝ≥0,E)}
    (hf : MeasurePreserving f (Wiener.law L) (Wiener.law L))
    (hc : IsClosed G) (ht : 0 ≤ T) :
    fullMass X G L g T =
      ∫ w, (Wiener.project X T ⁻¹' Wiener.reflectedEvent T G 0).indicator
        (Wiener.terminalWeight ht g) (Wiener.restrictPath T (f w)) ∂Wiener.law L := by
  have ha := (Wiener.project_continuous X T).measurable
    (Wiener.reflected_closed T hc 0).measurableSet
  have h : Wiener.window L T = (Wiener.law L).map (Wiener.restrictPath T ∘ f) := by
    rw [← Measure.map_map (Wiener.restrictPath_measurable T) hf.measurable,hf.map_eq]
    rfl
  rw [full_eq X G L g ht hc,brownianMass,← integral_indicator ha,h,
    integral_map ((Wiener.restrictPath_measurable T).comp hf.measurable).aemeasurable
      ((Wiener.terminal_measurable ht g).indicator ha).aestronglyMeasurable]
  rfl

include hb in
theorem mass_scale (hc : IsClosed G) (ht : 0 ≤ T) :
    fullMass X (dilate b G) L g (b^2*T) = fullMass X G L (b • g) T := by
  rw [mass_map _ _ _ _ (MeasurePreserving.id _) (dilate_closed hc)
      (mul_nonneg (sq_nonneg b) ht),
    mass_map _ _ _ _ (shrink_law hb L) hc ht]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun w => ?_
  have e := event_shrink (T:=T) hb X w G
  by_cases h : Wiener.restrictPath T (shrink b w) ∈
      Wiener.project X T ⁻¹' Wiener.reflectedEvent T G 0
  · simp only [id_eq,Set.indicator_of_mem h,Set.indicator_of_mem (e.mp h)]
    exact (weight_shrink g ht w hb).symm
  · simp only [id_eq,Set.indicator_of_notMem h,Set.indicator_of_notMem (mt e.mpr h)]

include hb in
theorem pressure_scale (hd : Downward G) (hn : ∀ y ∈ G, 0 ≤ y) (hc : IsClosed G)
    {γ : ℝ} (hγ : 0 < γ) (hg : (fun _ => γ) ∈ G) :
    fullPressure X (dilate b G) L g = fullPressure X G L (b • g) / b^2 := by
  have hg' : (fun _ => b*γ) ∈ dilate b G := by
    rw [dilate_image hb]
    exact ⟨_,hg,rfl⟩
  have h := full_limit X _ L g (dilate_down hb hd) (dilate_nonneg hb hn)
    (dilate_closed hc) (mul_pos hb hγ) hg'
  have h1 := h.comp (tendsto_id.const_mul_atTop (sq_pos_of_pos hb))
  refine tendsto_nhds_unique h1 ?_
  refine Tendsto.congr' ?_ ((full_limit X G L (b • g) hd hn hc hγ hg).div_const (b^2))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [Function.comp_apply,id_eq,mass_scale hb X G L g hc ht.le]
  field_simp

end RenewableSelfRevision.Upper
