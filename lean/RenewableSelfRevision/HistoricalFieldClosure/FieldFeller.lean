import RenewableSelfRevision.HistoricalFieldClosure.ChannelRegular

/-! Continuity after integrating the independent driver. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal

namespace Channels
open HistoricalFieldAudit
open scoped NNReal
variable {I X ι : Type*} [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I]
    [DiscreteTopology I] [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι]

variable (C : Channels I) (G : Gate (X × (ι → ℝ))) (b : Background X)
    (m : ι → Mode) (c : I → ι → ℝ)

theorem feller {f : State I X ι → ℝ} (hf : Continuous f) (h : ∀ x, f x ∈ Icc 0 1)
    {t : ℝ} (ht : 0 ≤ t) : Continuous (fun x => ∫ y, f y ∂C.kernel G b m c t x) := by
  by_cases hn : Nonempty (State I X ι)
  · let S := C.law G b m c
    let j (p : (ι → Path) × State I X ι) := (((0:ℝ),p.1),p.2)
    have hj : Continuous j :=
      (continuous_const.prodMk continuous_fst).prodMk continuous_snd
    let F (z : Lift (ι → Path) (State I X ι)) := f z.2
    have hc : Continuous F := hf.comp continuous_snd
    obtain ⟨g,hg,hp,he⟩ := S.run.regular_total (C.regular G b m c) j hj
      (fun _ => rfl) hc (fun z => (h z.2).1) (fun z => (h z.2).2) ht
    have hg' (w x) : ENNReal.ofReal (g (w,x)) =
        ∫⁻ y, ENNReal.ofReal (f y) ∂S.conditional t (w,x) :=
      (he (w,x)).trans (S.conditional_test t w x hf.measurable.ennreal_ofReal).symm
    have hh : Test f := ⟨hf.measurable,h⟩
    have hu (w x) : ‖g (w,x)‖ ≤ 1 := by
      rw [Real.norm_eq_abs,abs_of_nonneg (hp _)]
      refine (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp ?_
      rw [hg',← ofReal_integral_eq_lintegral_ofReal (hh.int _)
        (Eventually.of_forall fun y => (h y).1)]
      exact ENNReal.ofReal_le_ofReal (hh.bounds _).2
    have gm (x) : Measurable (fun w => g (w,x)) :=
      hg.measurable.comp (measurable_id.prodMk measurable_const)
    have gi (x) : Integrable (fun w => g (w,x)) (Noise.law ι) :=
      ⟨(gm x).aestronglyMeasurable,HasFiniteIntegral.of_bounded
        (Eventually.of_forall fun w => hu w x)⟩
    have eq (x) : (∫ y, f y ∂C.kernel G b m c t x) = ∫ w, g (w,x) ∂Noise.law ι := by
      have hh' (y) := (h y).1
      apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hh')
        (integral_nonneg fun w => hp (w,x))).mp
      rw [ofReal_integral_eq_lintegral_ofReal (hh.int _) (Eventually.of_forall hh'),
        ofReal_integral_eq_lintegral_ofReal (gi x) (Eventually.of_forall fun w => hp (w,x))]
      simp_rw [hg']
      exact S.P_test _ _ _ hf.measurable.ennreal_ofReal
    rw [funext eq]
    exact continuous_of_dominated (F:=fun x w => g (w,x))
      (fun x => (gm x).aestronglyMeasurable) (fun x => Eventually.of_forall fun w => hu w x)
      (integrable_const 1) (Eventually.of_forall fun w =>
        hg.comp (continuous_const.prodMk continuous_id))
  · letI := not_nonempty_iff.mp hn
    exact continuous_iff_continuousAt.mpr fun x => isEmptyElim x

end Channels
end RenewableSelfRevision.HistoricalFieldClosure
