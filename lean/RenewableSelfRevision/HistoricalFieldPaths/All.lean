import RenewableSelfRevision.HistoricalFieldPaths.Occupation
import RenewableSelfRevision.HistoricalFieldPaths.RawRestart
import RenewableSelfRevision.HistoricalFieldPaths.Tail
import RenewableSelfRevision.HistoricalFieldPaths.Target

/-! The full path restart law and its application at successful formation.
No positivity of the success probability is needed for either identity. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldPaths
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace Construction
open HistoricalFieldAudit
open scoped NNReal
variable {I X ι : Type*} [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I]
    [DiscreteTopology I] [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι]
variable (C : Channels I) (G : Gate (X × (ι → ℝ))) (b : Background X)
    (m : ι → Mode) (c : I → ι → ℝ)

variable [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X]

theorem single : Future.Single (law C G b m c) (C.kernel G b m c) :=
  fun x u hu _ _ ht hp ha => restart C G b m c x u hu ht hp ha

theorem whole (x : State I X ι) {τ : Ω I X ι → ℝ} {A : Set (Ω I X ι)}
    (ht : Measurable τ) (hp : ∀ ω, 0 ≤ τ ω) (ha : Stopping.AtTime (Sample.filtration _) τ A) :
    ((law C G b m c x).restrict A).map (Future.path τ) =
      (((law C G b m c x).restrict A).bind
        (fun z => law C G b m c (Sample.X z (τ z)))).map (Future.path 0) :=
  Future.restart _ _ (single C G b m c) (initial C G b m c)
    ((sys C G b m c).measurable_law _) x ht hp ha

theorem after_formation (x : State I X ι)
    {B D : Set (State I X ι)} (hb : IsClopen B) (hd : IsClopen D)
    {F : Set (ℝ≥0 → State I X ι)} (hF : MeasurableSet F)
    (hf : ∀ y ∈ B, ∀ᵐ z ∂law C G b m c y, Future.path 0 z ∈ F) :
    ∀ᵐ z ∂(law C G b m c x).restrict (Hit.success B D), Future.path (Hit.τ B) z ∈ F :=
  Future.transfer _ _ (single C G b m c) (initial C G b m c)
    ((sys C G b m c).measurable_law _) x (Hit.measurable B hb) (Hit.nonneg B)
    (Hit.successful B D hb hd) (fun _ hz => Hit.attained B hb.isClosed hz.1) hF hf

end Construction

end RenewableSelfRevision.HistoricalFieldPaths
