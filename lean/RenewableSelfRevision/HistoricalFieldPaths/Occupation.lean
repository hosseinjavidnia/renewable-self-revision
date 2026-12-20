import RenewableSelfRevision.HistoricalFieldPaths.Physical

/-! The W05 activity bound holds on a constructed process for every start. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldPaths
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
open HistoricalFieldAudit
open HistoricalFieldClosure.Cycle
open HistoricalDynamics.Fields
namespace Mature
variable {ι : Type*} [Fintype ι] [Nonempty ι]
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (w : Profile X) (φ : ι → Profile X)
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {k : ℝ} (hk : 0 < k)
    (m : ι → Mode) (c : Fin 6 → ι → ℝ)
    {r : ℝ} (hr : 0 < r)

abbrev law := Construction.law (channels hr) (signal w φ μ hk) (fixed Unit) m c

theorem activity {a B l : ℝ} (ha : 0 < a) (hm : ∀ i, a ≤ (m i).a)
    (hb : 0 ≤ B) (hc : ∀ phase, ∑ i, c phase i ^ 2 ≤ B^2) (hl : ∀ x, l ≤ w x) :
    ∃ π₀ : Measure (E ι), IsProbabilityMeasure π₀ ∧ Stationary m c (signal w φ μ hk) hr π₀ ∧
      (∀ ν, IsProbabilityMeasure ν → Stationary m c (signal w φ μ hk) hr ν → ν = π₀) ∧
      0 < ligand k (l-length φ * Real.sqrt (2*K m a B)) / 2 ∧
      ligand k (l-length φ * Real.sqrt (2*K m a B)) / 2 ≤ ∫ z, Cycle.read w φ μ hk z ∂π₀ ∧
      ∀ x, ∀ᵐ z ∂law w φ μ hk m c hr x,
        Tendsto (fun t => (∫ u in Ioc 0 t, Cycle.read w φ μ hk (Sample.X z u)) / t)
          atTop (𝓝 (∫ y, Cycle.read w φ μ hk y ∂π₀)) := by
  obtain ⟨π₀,hp,hs,hu,h₀,h₁⟩ := result w φ μ hk m c hr ha hm hb hc hl
  refine ⟨π₀,hp,hs,hu,h₀,h₁,fun x => ?_⟩
  let G := signal w φ μ hk
  let C := channels hr
  have he := Construction.realization C G (fixed Unit) m c x
  have hi := Construction.initial C G (fixed Unit) m c x
  exact Cycle.occupation m c G hr he Sample.adapted hi
    (fun z => (signal_in w φ μ hk z).2.le) (fun z => (signal_in w φ μ hk z).1)
    ha hm hb hc hs (G.hc.comp continuous_snd) (read_test w φ μ hk)

end Mature

end RenewableSelfRevision.HistoricalFieldPaths
