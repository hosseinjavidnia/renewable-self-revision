import RenewableSelfRevision.HistoricalTransitionAudit.Marks
import RenewableSelfRevision.HistoricalSignalAudit.Theorem

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit
open EntranceAudit MeasureTheory ProbabilityTheory Set Filter Topology HistoricalSignalAudit
open scoped ENNReal Classical ProbabilityTheory

variable {S Ω : Type*} [MetricSpace S] [MeasurableSpace S] [MeasurableSpace Ω]
    (P : Process S Ω) (x : S) (K : Kernel S Ω)
    {A D C : Set S} {E : Set Ω} {r b t s : ℝ≥0∞}
    [PolishSpace S] [BorelSpace S]
    (hk : ∀ s,K s=P.law s) (hm : Measurable (P.hit A))
    (hf : Measurable (P.hit D)) (hu : Measurable (P.hit C))
    (hs : (P.view x).Down (P.hit A)) (hd : (P.view x).Down (P.hit D))
    (hr : (P.view x).Down (P.hit C))

include hk hm hf hs hd in
theorem post (he : MeasurableSet E)
    (hb : b ≤ P.law x {w | P.hit A w ≤ s ∧ P.hit A w < P.hit D w})
    (hl : ∀ᵐ w ∂(P.law x).restrict {w | P.hit A w ≤ s ∧ P.hit A w < P.hit D w},
        r ≤ K (P.Z w (P.hit A w).toReal) E) :
    b*r ≤ P.law x (witnessed P A D s E) := by
  let V := {w | P.hit A w ≤ s}
  let L := live (P.hit A) (P.hit D)
  let f := fun w => K (P.Z w (P.hit A w).toReal) E
  have hv : MeasurableSet V := measurableSet_le hm measurable_const
  have hi : b*r ≤ ∫⁻ w in V ∩ L,f w ∂P.law x :=
    HistoricalDynamics.sublaw hl (by rwa [Measure.restrict_apply_univ])
  rw [←Measure.restrict_restrict hv,←lintegral_indicator hv] at hi
  rw [atActivation P x K s hk hm hf hs hd he]
  simpa only [Set.indicator,V,L,f,mem_setOf_eq] using hi

include hk hu hf hr hd in
theorem start (he : MeasurableSet E)
    (hb : b ≤ P.law x {w | P.hit C w ≤ t ∧ P.hit C w < P.hit D w})
    (hl : ∀ᵐ w ∂(P.law x).restrict {w | P.hit C w ≤ t ∧ P.hit C w < P.hit D w},
        r ≤ K (P.Z w (P.hit C w).toReal) E) :
    b*r ≤ P.law x (witnessed P C D t E) :=
  post P x K hk hu hf hr hd he hb hl

include hk hu hf hr hd hm in
theorem hybrid (he : MeasurableSet E)
    (hw : MeasurableSet (witnessed P A D s E))
    (hb : b ≤ P.law x {w | P.hit C w ≤ t ∧ P.hit C w < P.hit D w})
    {p d : ℝ} (hp : 0 < p) (hd' : 0 ≤ d) (n : ℕ)
    (hl : ∀ᵐ w ∂(P.law x).restrict {w | P.hit C w ≤ t ∧ P.hit C w < P.hit D w},
      let y := P.Z w (P.hit C w).toReal
      (P.view y).Down (P.hit A) ∧ (P.view y).Down (P.hit D) ∧
      (∃ J : Starts p d, ENNReal.ofReal (J.total n) ≤
        P.law y {z | P.hit A z ≤ s ∧ P.hit A z < P.hit D z}) ∧
      ∀ᵐ z ∂(P.law y).restrict {z | P.hit A z ≤ s ∧ P.hit A z < P.hit D z},
        r ≤ K (P.Z z (P.hit A z).toReal) E) :
    let a := min d (1-p)
    b*(ENNReal.ofReal (p/(p+a)*(1-(1-p-a)^n))*r) ≤
      P.law x (witnessed P C D t (witnessed P A D s E)) := by
  apply start P x K hk hf hu hd hr hw hb
  filter_upwards [hl] with w h
  obtain ⟨ha,hD,⟨J,hJ⟩,hE⟩ := h
  rw [hk]
  exact post P _ K hk hm hf ha hD he
    ((ENNReal.ofReal_le_ofReal (J.positive hp hd' n)).trans hJ) hE

end RenewableSelfRevision.HistoricalTransitionAudit
