import RenewableSelfRevision.TrialAudit.Asymptotic
noncomputable section
namespace RenewableSelfRevision.TrialAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped Classical

open WitnessAudit.Graph
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Type} [Fintype S] {d : Ω → Net S} {seed : S}
    {s η f p r t h q : ℝ} {A : Set Ω}

theorem visible (L : Law d seed A μ s η p r t h q f)
    (ha : MeasurableSet A) (hs : MeasurableSet {w | (d w).shell seed}) :
    MeasurableSet (⋂ i, qualify d seed A i) := by
  let E := fun w => (d w).arcs
  have he (v : Finset S) : MeasurableSet (WitnessAudit.Graph.closed E v) := by
    rw [noexit]
    exact .iInter fun t => .iInter fun _ => L.graph.meas t
  have hb : MeasurableSet (bad E) :=
    .iUnion fun _ => .iUnion fun _ => .iUnion fun _ => .iUnion fun _ =>
      (he _).union (he _)
  have ex {ι : Type} [Fintype ι] {M : Ω → ι → Prop} {a : ℝ}
      (hm : Bits μ (fun i => {w | M w i}) a) : MeasurableSet {w | ∃ i, M w i} := by
    rw [show {w | ∃ i, M w i} = ⋃ i, {w | M w i} by ext; simp]
    exact .iUnion hm.read
  have hp : MeasurableSet (⋂ i, pattern d i) := by
    refine .iInter (fun i => ?_)
    fin_cases i
    · exact (L.enable _ _).1
    · exact (L.enable _ _).1
    · exact (L.enable _ _).1.compl
    exact (L.enable _ _).1.compl
  refine .iInter (fun i => ?_)
  fin_cases i
  · exact ha
  · exact hb.compl
  · exact hs
  · exact ex L.extra
  · exact ex (L.mount false)
  · exact ex (L.mount true)
  · exact ex L.intake
  · exact ex (L.change false)
  · exact ex (L.change true)
  exact hp

theorem realised (L : Law d seed A μ s η p r t h q f)
    (ha : MeasurableSet A) (hs : MeasurableSet {w | (d w).shell seed})
    (hm : 1 < Fintype.card S) (hu : p ≤ 1) (hl : 4*log (Fintype.card S)/Fintype.card S ≤ p) :
    ∃ B, MeasurableSet B ∧ lowerRate (Fintype.card S) s η r t h q f ≤ μ.real B ∧
      ∀ w ∈ B, w ∈ A ∧ (d w).Capable ∧ (d w).renewable := by
  haveI := L.mask.isProbabilityMeasure
  refine ⟨_,visible L ha hs,?_,?_⟩
  · have hc : Fintype.card {i // i ≠ seed} = Fintype.card S - 1 := by
      simp [Fintype.card_subtype_compl]
    have h1 := (show 0 ≤ μ.real _ from measureReal_nonneg).trans_eq L.extra.chance
    rw [hc] at h1
    have h2 := (show 0 ≤ μ.real _ from measureReal_nonneg).trans_eq L.intake.chance
    have h3 := (show 0 ≤ μ.real _ from measureReal_nonneg).trans_eq L.shell
    have h4 := (show 0 ≤ μ.real _ from measureReal_nonneg).trans_eq L.activated
    rw [product L]
    exact mul_le_mul_of_nonneg_right (L.graph.high hm hu hl) (by unfold other; positivity)
  intro w hw
  have hcap := drawn (L.start w) (L.gate w) (L.damaged w) (L.need w) (L.fits w) hw
  exact ⟨Set.mem_iInter.mp hw 0,hcap,Net.renewable_of hcap⟩
end RenewableSelfRevision.TrialAudit
