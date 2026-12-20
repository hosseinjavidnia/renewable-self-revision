import RenewableSelfRevision.HistoricalFieldForward.Weights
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
theorem exchange_eq (hI : ∀ i, Integrable (Q i)) (j : I) (ξ : ι → ℝ) :
    PDE.FT (exchange C G b x (t:=t) Q j) ξ =
      ∫ y, source C G (mode (pick j) ξ) y ∂C.kernel G b m c t x := by
  have hi (i : I) (_ : i ∈ Finset.univ) : Integrable (fun y =>
      (Q i y * flow C G {j} (i,b.step t x.2.1,y)) • PDE.W ξ y) := by
    refine PDE.finite ?_ ξ
    have hc : Continuous (fun y => flow C G {j} (i,b.step t x.2.1,y)) :=
      (flow_cont C G {j}).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    refine ((hI i).abs.mul_const (M).B).mono'
      ((hI i).aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa using flow_bound C G {j} (i,b.step t x.2.1,y)) (abs_nonneg _)
  rw [pieces (source_int C G b m c x j ξ),PDE.FT]
  simp_rw [exchange_slice C G b m c x ht hQ,exchange,Finset.sum_smul]
  exact integral_finset_sum _ hi

omit [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X] in
include ht in
theorem kernel_drift (j : I) (ξ : ι → ℝ) :
    Integrable (fun y => mode (pick j) ξ y * gen m c ξ y) (C.kernel G b m c t x) := by
  have hc : Continuous (gen (X:=X) m c ξ) := by
    have hh : Continuous c := continuous_of_discreteTopology
    unfold gen Wave.gen
    fun_prop
  refine (integrable_bound C G b m c ξ x ht.le).mono'
    ((mode_cont _ _).mul hc).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  refine le_of_tendsto (limit_free C G b m c (pick j) ξ y).norm ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact speed C G b m c (pick j) ξ (pick_le j) hu y

include ht hQ in
omit [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X] in
theorem kernel_select (j : I) (ξ : ι → ℝ) :
    (∫ y, mode (pick j) ξ y * gen m c ξ y ∂C.kernel G b m c t x) =
    ∫ y, Q j y • (PDE.W ξ y * ∑ l, Wave.gen (m l) (c j l) (y l) (ξ l)) := by
  let f (y : ι → ℝ) := PDE.W ξ y * ∑ l, Wave.gen (m l) (c j l) (y l) (ξ l)
  have hc : Continuous f := by unfold f; exact (PDE.nice ξ).mul (by unfold Wave.gen;fun_prop)
  refine Eq.trans ?_ (selected C G b m c x ht hQ j hc.measurable)
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hh : y.1 = j
  · simp only [mode,gen,hh,PDE.W,mul_assoc]
  simp [mode,pick,flag,hh]


end Reaction

end RenewableSelfRevision.HistoricalFieldForward
