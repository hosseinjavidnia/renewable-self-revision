import RenewableSelfRevision.HistoricalFieldPaths.Realize

/-! Specialization to finite material channels with an autonomous background,
OU amplitudes and phase-dependent uptake. -/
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

abbrev Ω (I X ι : Type*) [TopologicalSpace I] [TopologicalSpace X] :=
  ℕ → Memory (State I X ι)

def sys : System (ι → Path) (State I X ι) where
  base := C.law G b m c
  cont w s x := (Field.cont b m c).comp
    (show Continuous (fun t : ℝ => (((s,w),x),t)) by fun_prop)

def join (s : ℝ) (hs : 0 ≤ s) :
    (sys C G b m c).base.Splice (Noise.law ι) s :=
  Field.glue b m c (C.marks G) (C.rate_cont G) ⟨s,hs⟩

abbrev law := (sys C G b m c).law (Noise.law ι)
variable [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X]

omit [TopologicalSpace.PseudoMetrizableSpace X] in
theorem initial (x : State I X ι) :
    ∀ᵐ z ∂law C G b m c x, Sample.X z 0 = x :=
  (sys C G b m c).initial _ (join C G b m c) x

theorem realization (x : State I X ι) :
    Stopping.Realization (law C G b m c x) (Sample.filtration _) Sample.X
      (C.kernel G b m c) :=
  (sys C G b m c).realize _ (join C G b m c) x

theorem restart (x : State I X ι) (u : ℝ) (hu : 0 ≤ u)
    {τ : Ω I X ι → ℝ} {A : Set (Ω I X ι)} (ht : Measurable τ) (hp : ∀ ω, 0 ≤ τ ω)
    (ha : Stopping.AtTime (Sample.filtration _) τ A) :
    ((law C G b m c x).restrict A).map (fun z => Sample.X z (τ z+u)) =
      ((law C G b m c x).restrict A).bind
        (fun z => C.kernel G b m c u (Sample.X z (τ z))) :=
  C.strong G b m c (realization C G b m c x) u hu ht hp ha

end Construction

end RenewableSelfRevision.HistoricalFieldPaths
