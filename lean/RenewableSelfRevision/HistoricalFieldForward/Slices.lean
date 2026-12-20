import RenewableSelfRevision.HistoricalFieldForward.Adjoint
import RenewableSelfRevision.HistoricalFieldForward.Entry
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

include ht hQ in
omit [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X] in
theorem slice (i : I) {f : (ι → ℝ) → ℂ} (hf : Measurable f) :
    (∫ y in {y : E | y.1 = i}, f y.2.2 ∂C.kernel G b m c t x) =
      ∫ z, Q i z • f z := by
  have hm : Measurable (fun z : E => z.2.2) := measurable_snd.comp measurable_snd
  have he := integral_map (μ:=(C.kernel G b m c t x).restrict {y | y.1=i})
    hm.aemeasurable hf.aestronglyMeasurable
  refine he.symm.trans ?_
  change (∫ z, f z ∂law C G b m c x i t) = _
  conv_lhs => rw [← density C G b m c x i ht]
  unfold q
  rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
    (Measure.rnDeriv_lt_top _ _)]
  unfold q at hQ
  exact integral_congr_ae (by filter_upwards [hQ i] with y hy;rw [hy])

def pick (j : I) (i : I) : ℂ := flag {j} i
omit [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I] [DiscreteTopology I]
    [Fintype I] in
theorem pick_le (j i : I) : ‖pick j i‖ ≤ 1 := by
  by_cases h : i = j <;> simp [pick,flag,h]

include ht hQ in
omit [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X] in
theorem selected (j : I) {f : (ι → ℝ) → ℂ} (hf : Measurable f) :
    (∫ y, pick j y.1 * f y.2.2 ∂C.kernel G b m c t x) =
      ∫ z, Q j z • f z := by
  have hm : MeasurableSet {y : E | y.1=j} := measurable_fst (measurableSet_singleton j)
  rw [← slice C G b m c x ht hQ j hf,← integral_indicator hm]
  exact integral_congr_ae (Eventually.of_forall fun y => by
    by_cases h : y.1 = j <;> simp [pick,flag,h])

include ht hQ in
omit [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X] in
theorem transform_selected (j : I) (ξ : ι → ℝ) :
    PDE.FT (Q j) ξ = mean C G b m c (mode (pick j) ξ) t x :=
  (selected C G b m c x ht hQ j (PDE.nice ξ).measurable).symm


end Reaction

end RenewableSelfRevision.HistoricalFieldForward
