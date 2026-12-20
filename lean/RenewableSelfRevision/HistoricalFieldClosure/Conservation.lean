import RenewableSelfRevision.HistoricalFieldClosure.Transport

/-! Material marks preserve the driver, elapsed time, reference field and mode coordinates. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal

namespace Marks
variable {E : Type*} [MeasurableSpace E] (M : Marks E)

theorem weighted_ae (F : E → E) (hf : Measurable F) {a : E → ℝ} (ha : Measurable a)
    (x : E) {Q : E → Prop} (hq : MeasurableSet {y | Q y}) (h : Q (F x)) :
    ∀ᵐ y ∂weighted F hf a x, Q y := by
  have hm : Measurable (Function.uncurry (fun x (_ : E) => ENNReal.ofReal (a x))) :=
    ha.ennreal_ofReal.comp measurable_fst
  rw [weighted,Kernel.withDensity_apply _ hm,Kernel.deterministic_apply]
  exact (withDensity_absolutelyContinuous _ _).ae_le ((ae_dirac_iff hq).mpr h)

theorem mark_ae (x : E) {Q : E → Prop} (hq : MeasurableSet {y | Q y}) (hp : Q (M.progress x))
    (hd : Q (M.death x)) : ∀ᵐ y ∂M.mark x, Q y := by
  rw [mark,Kernel.add_apply,ae_add_measure_iff]
  exact ⟨weighted_ae _ _ M.ratio_meas x hq hp,
    weighted_ae _ _ (measurable_const.sub M.ratio_meas) x hq hd⟩
end Marks

namespace Channels
open HistoricalFieldAudit
open scoped NNReal
variable {I X ι : Type*} [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I]
    [DiscreteTopology I] [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι]

variable (C : Channels I) (G : Gate (X × (ι → ℝ))) (b : Background X)
    (m : ι → Mode) (c : I → ι → ℝ)

abbrev law := Field.process b m c (C.marks G) (C.rate_cont G)

theorem conserve (z : Lift (ι → Path) (State I X ι)) :
    ∀ᵐ y ∂(C.law G b m c).run.mark z, y.1 = z.1 ∧ y.2.2.2 = z.2.2.2 := by
  change ∀ᵐ y ∂(Kernel.id ∥ₖ (C.marks G).mark) z, _
  rw [Kernel.parallelComp_apply,Kernel.id_apply,Measure.dirac_prod]
  have hm : Measurable (Prod.mk z.1 : State I X ι → Lift (ι → Path) (State I X ι)) :=
    measurable_const.prodMk measurable_id
  have he : MeasurableSet {y : Lift (ι → Path) (State I X ι) |
      y.1 = z.1 ∧ y.2.2.2 = z.2.2.2} := (measurableSet_eq_fun
        measurable_fst measurable_const).inter
          (measurableSet_eq_fun (measurable_snd.comp (measurable_snd.comp measurable_snd))
            measurable_const)
  apply (ae_map_iff hm.aemeasurable he).mpr
  exact (C.marks G).mark_ae z.2 (hm he) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩

end Channels
end RenewableSelfRevision.HistoricalFieldClosure
