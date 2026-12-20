import RenewableSelfRevision.HistoricalFieldClosure.Feller

/-! Continuity of the weighted material jumps even at zero total intensity. -/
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

theorem regular : (C.law G b m c).run.Regular := by
  let M := C.marks G
  have hp : Continuous M.progress :=
    ((show Continuous C.go from continuous_of_discreteTopology).comp continuous_fst).prodMk
      continuous_snd
  have hd : Continuous M.death :=
    ((show Continuous C.loss from continuous_of_discreteTopology).comp continuous_fst).prodMk
      continuous_snd
  have hh : Continuous M.h := C.h_cont G
  have hw : Continuous M.d :=
    (show Continuous C.ω from continuous_of_discreteTopology).comp continuous_fst
  refine ⟨continuous_fst.comp continuous_fst,
    (continuous_snd.prodMk (continuous_snd.comp (continuous_fst.comp continuous_fst))).prodMk
      (Field.cont b m c),(C.rate_cont G).comp continuous_snd,?_⟩
  intro f hf hf'
  let k (z : Lift (ι → Path) (State I X ι)) := M.h z.2 * f (z.1,M.progress z.2) +
      M.d z.2 * f (z.1,M.death z.2)
  have hc : Continuous k :=
    ((hh.comp continuous_snd).mul
      (hf.comp (continuous_fst.prodMk (hp.comp continuous_snd)))).add
        ((hw.comp continuous_snd).mul
          (hf.comp (continuous_fst.prodMk (hd.comp continuous_snd))))
  refine ⟨k,hc,fun z => add_nonneg (mul_nonneg (M.pos _) (hf' _))
    (mul_nonneg (M.nonneg _) (hf' _)),?_⟩
  rintro ⟨⟨s,w⟩,x⟩
  have hm := hf.measurable.ennreal_ofReal
  dsimp only [k]
  rw [(C.law G b m c).mark_test _ _ _ hm,
    ENNReal.ofReal_add (mul_nonneg (M.pos x) (hf' _)) (mul_nonneg (M.nonneg x) (hf' _)),
    ENNReal.ofReal_mul (M.pos x),ENNReal.ofReal_mul (M.nonneg x)]
  exact (M.intensity x (show Measurable (fun y => ENNReal.ofReal (f ((s,w),y)))
    from hm.comp (measurable_const.prodMk measurable_id))).symm

end Channels
end RenewableSelfRevision.HistoricalFieldClosure
