import RenewableSelfRevision.HistoricalFieldForward.Slices
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

namespace Reaction
open HistoricalFieldAudit (Mode Path)
open scoped NNReal
variable {I X ι : Type*} [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I]
    [DiscreteTopology I] [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι]

variable (C : Channels I) (G : Gate (X × (ι → ℝ))) (b : Background X)
    (m : ι → Mode) (c : I → ι → ℝ)

local notation "E" => State I X ι
local notation "H" => Lift (ι → Path) (State I X ι)
local notation "M" => C.marks G
local notation "S" => C.law G b m c
local notation "L" => Switch.run (C.law G b m c)

open HistoricalFieldPaths
open HistoricalFieldClosure.Stopping
variable [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X]

variable (x : State I X ι) {t : ℝ} (ht : 0 < t)
    {Q : I → PDE.Data ι} (hQ : ∀ i, ∀ᵐ y, Q i y = (q C G b m c x i t y).toReal)

def exchange (Q : I → PDE.Data ι) (j : I) (y : ι → ℝ) :=
  ∑ i, Q i y * flow C G {j} (i,b.step t x.2.1,y)

omit [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X] in
theorem split_source (j : I) (ξ : ι → ℝ) (y : E) :
    source C G (mode (pick j) ξ) y = flow C G {j} y • PDE.W ξ y.2.2 := by
  simp only [source,mode,pick,flow,PDE.W,Channels.marks,Complex.real_smul,
    Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub]
  ring

omit [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X] in
theorem source_int (j : I) (ξ : ι → ℝ) :
    Integrable (source C G (mode (pick j) ξ)) (C.kernel G b m c t x) := by
  rw [funext (split_source C G j ξ)]
  have he := (PDE.nice ξ).comp (continuous_snd.comp (continuous_snd (X:=I) (Y:=X × (ι → ℝ))))
  refine Integrable.of_bound ((flow_cont C G {j}).smul he).aestronglyMeasurable (M).B ?_
  exact Eventually.of_forall fun y => by simpa [PDE.modulus] using flow_bound C G {j} y

omit [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X] in
omit [TopologicalSpace X] [BorelSpace X] [SecondCountableTopology X] [Fintype ι] in
theorem pieces {f : E → ℂ} {ν : Measure E} (hf : Integrable f ν) :
    (∫ y, f y ∂ν) = ∑ i, ∫ y in {y : E | y.1=i}, f y ∂ν := by
  classical
  have hm i : MeasurableSet {y : E | y.1=i} := measurable_fst (measurableSet_singleton i)
  simp_rw [← integral_indicator (hm _)]
  rw [← integral_finset_sum _ (fun i _ => hf.indicator (hm i))]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [Finset.sum_eq_single y.1]
  · simp
  · intro j _ hj
    simp [hj.symm]
  simp

include ht hQ in
theorem exchange_slice (j i : I) (ξ : ι → ℝ) :
    (∫ y in {y : E | y.1=i}, source C G (mode (pick j) ξ) y ∂C.kernel G b m c t x) =
    ∫ y, (Q i y * flow C G {j} (i,b.step t x.2.1,y)) • PDE.W ξ y := by
  let f (y : ι → ℝ) := flow C G {j} (i,b.step t x.2.1,y) • PDE.W ξ y
  have hf : Measurable f := ((flow_cont C G {j}).measurable.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))).smul (PDE.nice ξ).measurable
  refine Eq.trans ?_ ((slice C G b m c x ht hQ i hf).trans ?_)
  · have hi : MeasurableSet {y : E | y.1=i} := measurable_fst (measurableSet_singleton i)
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (background C G b m c x ht.le),
      ae_restrict_mem hi] with y hy hy'
    rw [split_source]
    unfold f
    rw [← hy,← show y.1 = i from hy']
  exact integral_congr_ae (Eventually.of_forall fun y => (mul_smul ..).symm)


end Reaction

end RenewableSelfRevision.HistoricalFieldForward
