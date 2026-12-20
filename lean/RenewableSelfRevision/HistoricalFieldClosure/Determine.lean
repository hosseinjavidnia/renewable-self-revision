import RenewableSelfRevision.HistoricalFieldClosure.Stop

/-! Continuous [0,1] tests determine the full Borel restart law. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
namespace Stopping
variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ}

open scoped NNReal
open HistoricalFieldAudit
variable [TopologicalSpace E] [BorelSpace E] [HasOuterApproxClosed E]

omit [MeasurableSpace E] [BorelSpace E] [HasOuterApproxClosed E] in
theorem normalize (f : BoundedContinuousFunction E ℝ≥0) :
    ∃ (g : E → ℝ) (c : ℝ), 0 < c ∧ Continuous g ∧ (∀ x, g x ∈ Icc 0 1) ∧
      ∀ x, (f x : ℝ≥0∞) = ENNReal.ofReal c * ENNReal.ofReal (g x) := by
  by_cases hn : Nonempty E
  · obtain ⟨x⟩ := hn
    obtain ⟨B,hB⟩ := f.bounded
    let c := |B| + f x + 1
    have hc : 0 < c := by unfold c;positivity
    refine ⟨fun y => (f y : ℝ)/c,c,hc,
      (NNReal.continuous_coe.comp f.continuous).div_const _,?_,?_⟩
    · intro y
      refine ⟨div_nonneg (f y).coe_nonneg hc.le,(div_le_one hc).mpr ?_⟩
      have he := hB y x
      rw [NNReal.dist_eq] at he
      unfold c
      linarith [(abs_le.mp he).2,le_abs_self B]
    intro y
    rw [← ENNReal.ofReal_mul hc.le,mul_div_cancel₀ _ hc.ne',ENNReal.ofReal_coe_nnreal]
  · exact ⟨fun _ => 0,1,zero_lt_one,continuous_const,fun _ => ⟨le_rfl,zero_le_one⟩,
      fun x => (hn ⟨x⟩).elim⟩

theorem determine {ν ξ : Measure E} [IsFiniteMeasure ν]
    (h : ∀ g : E → ℝ, Continuous g → (∀ x, g x ∈ Icc 0 1) →
      (∫⁻ y, ENNReal.ofReal (g y) ∂ν) = ∫⁻ y, ENNReal.ofReal (g y) ∂ξ) : ν = ξ := by
  refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_
  obtain ⟨g,c,_,hg,hp,he⟩ := normalize f
  simp_rw [he,lintegral_const_mul _ hg.measurable.ennreal_ofReal,h g hg hp]

theorem restart_law {Y X : Ω → E} (hy : Measurable Y) (hx : Measurable X)
    (Q : Kernel E E) [IsMarkovKernel Q] (A : Set Ω)
    (h : ∀ g : E → ℝ, Continuous g → (∀ x, g x ∈ Icc 0 1) →
      (∫ ω in A, g (Y ω) ∂μ) = ∫ ω in A, ∫ z, g z ∂Q (X ω) ∂μ) :
    (μ.restrict A).map Y = (μ.restrict A).bind (fun ω => Q (X ω)) := by
  refine determine fun g hg hp => ?_
  have hq : Measurable (fun ω => Q (X ω)) := Q.measurable.comp hx
  have hf : Test g := ⟨hg.measurable,hp⟩
  have hh : Test (fun ω => g (Y ω)) := ⟨hg.measurable.comp hy,fun _ => hp _⟩
  have hk : Test (fun ω => ∫ z, g z ∂Q (X ω)) :=
    ⟨(hg.measurable.stronglyMeasurable.integral_kernel (κ:=Q)).measurable.comp hx,
      fun _ => hf.bounds _⟩
  rw [lintegral_map hg.measurable.ennreal_ofReal hy,
    Measure.lintegral_bind hq.aemeasurable hg.measurable.ennreal_ofReal.aemeasurable]
  have e (ω) : (∫⁻ z, ENNReal.ofReal (g z) ∂Q (X ω)) =
      ENNReal.ofReal (∫ z, g z ∂Q (X ω)) :=
    (ofReal_integral_eq_lintegral_ofReal (hf.int _) (Eventually.of_forall fun x => (hp x).1)).symm
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (hh.int _)
    (Eventually.of_forall fun ω => (hh.2 ω).1),
    ← ofReal_integral_eq_lintegral_ofReal (hk.int _)
    (Eventually.of_forall fun ω => (hk.2 ω).1),h g hg hp]

end Stopping
end RenewableSelfRevision.HistoricalFieldClosure
