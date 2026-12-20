import RenewableSelfRevision.HistoricalFieldClosure.CycleOccupation

/-! Conditional Borel restart for a realization of any of the three field kernels. -/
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

theorem strong [HasOuterApproxClosed (State I X ι)]
    {Ω' : Type*} [mΩ : MeasurableSpace Ω'] {μ : Measure Ω'} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {Y : Ω' → ℝ → State I X ι}
    (h : Stopping.Realization μ ℱ Y (C.kernel G b m c)) (u : ℝ) (hu : 0 ≤ u)
    {τ : Ω' → ℝ} {A : Set Ω'} (ht : Measurable τ) (hp : ∀ ω, 0 ≤ τ ω)
    (ha : Stopping.AtTime ℱ τ A) :
    (μ.restrict A).map (fun ω => Y ω (τ ω+u)) =
      (μ.restrict A).bind (fun ω => C.kernel G b m c u (Y ω (τ ω))) :=
  Stopping.strong h u hu (fun _ hf hx => C.feller G b m c hf hx hu) ht hp ha

end Channels
end RenewableSelfRevision.HistoricalFieldClosure
