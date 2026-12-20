import RenewableSelfRevision.HistoricalFieldForward.Closed

/-! The exact successful-entry CDF as an integral over the final live
precursor. No independence of the realized field and jump times is used. -/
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
local notation "μ" => Construction.law C G b m c

variable {J D : Set I} (hd : ∀ y, 0 ≤ flow C G D y) (hj : Disjoint J D)
    {i : I} (hg : ∀ j, flag J (C.go j) - flag J j = flag {i} j)
    (hl : ∀ j, C.ω j * (flag J (C.loss j)-flag J j) = 0)

include hg hl
omit [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X] in
theorem flux_flow (y : E) :
    flow C G J y = {z : E | z.1 = i}.indicator (M).h y := by
  change (M).h y * (flag J (C.go y.1) - flag J y.1) +
      C.ω y.1 * (flag J (C.loss y.1) - flag J y.1) = _
  rw [hg,hl]
  by_cases h : y.1 = i <;> simp [flag,h]

include hd hj in
theorem flux (x : E) (hx : x.1 ∉ J) {t : ℝ} (ht : 0 ≤ t) :
    let B := {z : E | z.1 ∈ J}
    let A := {z : E | z.1 ∈ D}
    (μ x).real (Hit.success B A ∩ {z | Hit.τ B z ≤ t}) =
      ∫ s in Ioc 0 t, ∫ y in {z : E | z.1 = i}, C.k y.1 * G.read y.2 ∂C.kernel G b m c s x := by
  intro B A
  have hm : MeasurableSet B := measurable_fst (Set.toFinite J).measurableSet
  have hi (y : E) : 0 ≤ flow C G J y := by
    rw [flux_flow C G hg hl]
    exact indicator_nonneg (fun _ _ => (M).pos _) _
  have he : (Hit.success B A ∩ {z | Hit.τ B z ≤ t} : Set _) =ᵐ[μ x]
      (fun z => Sample.X z t) ⁻¹' B := by
    filter_upwards [reached C G b m c hi x ht,reached C G b m c hd x ht] with z h₁ h₂
    refine propext ⟨fun h => h₁.mp ⟨h.1.1,h.2⟩,fun h => ?_⟩
    have hu := h₁.mpr h
    exact Hit.win B A le_rfl ⟨hu,fun e => Set.disjoint_left.mp hj h (h₂.mp e)⟩
  have he' := Stopping.marginal (Construction.realization C G b m c x)
    (Construction.initial C G b m c x) ht
  rw [Measure.real_def,measure_congr he,← Measure.map_apply (Sample.at_time _) hm,he']
  change (C.kernel G b m c t x).real {y | y.1 ∈ J} = _
  rw [balance C G b m c x J ht,flag,indicator_of_notMem hx,zero_add]
  have hI : MeasurableSet {z : E | z.1 = i} := measurable_fst (measurableSet_singleton i)
  simp_rw [flux_flow C G hg hl,integral_indicator hI]
  rfl

end Reaction

end RenewableSelfRevision.HistoricalFieldForward
