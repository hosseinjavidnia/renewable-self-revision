import RenewableSelfRevision.HistoricalFieldForward.Mature
import RenewableSelfRevision.HistoricalFieldPaths.Occupation
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

namespace Recorder
open HistoricalFieldPaths HistoricalFieldAudit Cycle
open HistoricalDynamics.Fields
variable {ι : Type*} [Fintype ι] [Nonempty ι]
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (w : Profile X) (φ : ι → Profile X)
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {k : ℝ} (hk : 0 < k)
    (m : ι → Mode) (c : Fin 6 → ι → ℝ)
    {r : ℝ} (hr : 0 < r)

theorem feedback {a B l : ℝ} (ha : 0 < a) (hm : ∀ i, a ≤ (m i).a)
    (hb : 0 ≤ B) (hc : ∀ phase, ∑ i, c phase i ^ 2 ≤ B^2) (hl : ∀ x, l ≤ w x) :
    ∃ π₀ : Measure (E ι), IsProbabilityMeasure π₀ ∧ Stationary m c (signal w φ μ hk) hr π₀ ∧
      (∀ ν, IsProbabilityMeasure ν → Stationary m c (signal w φ μ hk) hr ν → ν = π₀) ∧
      0 < ligand k (l-length φ * Real.sqrt (2*K m a B)) / 2 ∧
      ligand k (l-length φ * Real.sqrt (2*K m a B)) / 2 ≤ ∫ z, Cycle.read w φ μ hk z ∂π₀ ∧
      ∀ x, ∀ᵐ z ∂Mature.law w φ μ hk m c hr x, ∀ j k' : Fin 6,
        Tendsto (fun t => Pay.labels j k' (visits z t) / t) atTop
          (𝓝 (r*(∫ y, Cycle.read w φ μ hk y ∂π₀)/3)) := by
  obtain ⟨π₀,hp,hs,hu,h₀,h₁,hav⟩ := Mature.activity w φ μ hk m c hr ha hm hb hc hl
  refine ⟨π₀,hp,hs,hu,h₀,h₁,fun x => ?_⟩
  filter_upwards [mature (signal w φ μ hk) (fixed Unit) m c hr x
    (h₀.trans_le h₁) (hav x)] with z hz
  exact hz.2

end Recorder

end RenewableSelfRevision.HistoricalFieldForward
