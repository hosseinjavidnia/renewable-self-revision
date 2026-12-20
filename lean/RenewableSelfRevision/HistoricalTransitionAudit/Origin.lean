import RenewableSelfRevision.HistoricalTransitionAudit.Episode
import RenewableSelfRevision.HistoricalDynamics.Entrance

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit
open EntranceAudit MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical ProbabilityTheory

variable {S Ω : Type*} [MetricSpace S] [MeasurableSpace S] [MeasurableSpace Ω]
    (P : Process S Ω) (x : S) (K : Kernel S Ω) [IsMarkovKernel K]
    (T : ℝ≥0∞) {A D R : Set S} {E : Set Ω}
    [PolishSpace S] [BorelSpace S]
    (hk : ∀ s,K s=P.law s) (hm : Measurable (P.hit A))
    (hf : Measurable (P.hit D)) (hu : Measurable (P.hit R))
    (hs : (P.view x).Down (P.hit A)) (hd : (P.view x).Down (P.hit D))
    (hr : (P.view x).Down (P.hit R)) (h : A ⊆ R)

include hk hm hf hu hs hd hr h in
theorem origin (he : MeasurableSet E) :
    P.law x (witnessed P A D T E) =
      ∫⁻ z,chance P A D K T (fun y => K y E) z ∂entrance P x (P.hit R) (P.hit D) := by
  let g := fun y => K y E
  let f := fun w => if P.hit A w ≤ T then g (P.Z w (P.hit A w).toReal) else 0
  have ha : MeasurableSet (live (P.hit A) (P.hit D)) := measurableSet_lt hm hf
  have hc : MeasurableSet (live (P.hit R) (P.hit D)) := measurableSet_lt hu hf
  have ht : live (P.hit A) (P.hit D) ⊆ live (P.hit R) (P.hit D) :=
    fun w hw => lt_of_le_of_lt (order h) hw
  have hp := integrate P x K hk hu hr hd (seen P T hm hf (K.measurable_coe he))
  rw [atActivation P x K T hk hm hf hs hd he]
  refine Eq.trans ?_ hp
  change (∫⁻ w in live (P.hit A) (P.hit D), f w ∂P.law x) = _
  calc
    _ = ∫⁻ w in live (P.hit R) (P.hit D),
          (live (P.hit A) (P.hit D)).indicator f w ∂P.law x := by
      rw [lintegral_indicator ha,Measure.restrict_restrict ha,inter_eq_self_of_subset_left ht]
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hc] with w hw
      have hh := after P T h w hw g
      simpa only [Set.indicator,live,mem_setOf_eq,f] using hh.symm

include hk hm hf hu hs hd hr h in
theorem activation :
    P.law x {w | P.hit A w ≤ T ∧ P.hit A w < P.hit D w} =
      ∫⁻ z,K z.2 {w | P.hit A w < P.hit D w ∧ z.1 + P.hit A w ≤ T}
        ∂entrance P x (P.hit R) (P.hit D) := by
  have hh := origin P x K T hk hm hf hu hs hd hr h MeasurableSet.univ
  simp only [witnessed,mem_univ,and_true,live,inter_def,mem_setOf_eq,measure_univ] at hh
  refine hh.trans ?_
  apply lintegral_congr
  intro z
  have hc : MeasurableSet {w | P.hit A w < P.hit D w ∧ z.1 + P.hit A w ≤ T} :=
    (measurableSet_lt hm hf).inter (measurableSet_le (measurable_const.add hm) measurable_const)
  simpa only [chance,localScore,Set.indicator,mem_setOf_eq,Pi.one_apply] using
    (lintegral_indicator_one (μ:=K z.2) hc)

include hm hf in
omit [PolishSpace S] [BorelSpace S] [IsMarkovKernel K] in
theorem chanceLower {r m s t : ℝ≥0∞} {z : ℝ≥0∞ × S} (ht : z.1 ≤ t)
    {g : S → ℝ≥0∞}
    (hmass : m ≤ K z.2 {w | P.hit A w < P.hit D w ∧ P.hit A w ≤ s})
    (hg : ∀ᵐ w ∂(K z.2).restrict {w | P.hit A w < P.hit D w ∧ P.hit A w ≤ s},
      r ≤ g (P.Z w (P.hit A w).toReal)) :
    m*r ≤ chance P A D K (t+s) g z := by
  let B := {w | P.hit A w < P.hit D w ∧ P.hit A w ≤ s}
  have hb : MeasurableSet B := (measurableSet_lt hm hf).inter (measurableSet_le hm measurable_const)
  apply le_trans _ (setLIntegral_le_lintegral B _)
  apply HistoricalDynamics.sublaw _ (by rwa [Measure.restrict_apply_univ])
  filter_upwards [ae_restrict_mem hb,hg] with w hw hu
  rw [localScore,if_pos ⟨hw.1,add_le_add ht hw.2⟩]
  exact hu

include hk hm hf hu hs hd hr h in
theorem product {r m s t b : ℝ≥0∞}
    (he : MeasurableSet E)
    (hb : b ≤ P.law x {w | P.hit R w ≤ t ∧ P.hit R w < P.hit D w})
    (hl : ∀ᵐ z ∂(entrance P x (P.hit R) (P.hit D)).restrict {z | z.1 ≤ t},
      m ≤ K z.2 {w | P.hit A w < P.hit D w ∧ P.hit A w ≤ s} ∧
      ∀ᵐ w ∂(K z.2).restrict {w | P.hit A w < P.hit D w ∧ P.hit A w ≤ s},
        r ≤ K (P.Z w (P.hit A w).toReal) E) :
    b*m*r ≤ P.law x (witnessed P A D (t+s) E) := by
  let L : Set (ℝ≥0∞ × S) := {z | z.1 ≤ t}
  have hw : MeasurableSet L := measurableSet_le measurable_fst measurable_const
  have hc : b ≤ entrance P x (P.hit R) (P.hit D) L := by
    rw [entrance,Measure.map_apply (stopped hu P.state P.cad) hw,
      Measure.restrict_apply ((stopped hu P.state P.cad) hw)]
    exact hb
  rw [origin P x K _ hk hm hf hu hs hd hr h he,mul_assoc]
  apply le_trans _ (setLIntegral_le_lintegral L _)
  apply HistoricalDynamics.sublaw _ (by rwa [Measure.restrict_apply_univ])
  filter_upwards [ae_restrict_mem hw,hl] with z hz he'
  exact chanceLower P K hm hf hz he'.1 he'.2

omit [PolishSpace S] [BorelSpace S] in
theorem covered {Y : Type*} [MeasurableSpace Y] {U : Set Y}
    {ξ : Ω → Y} {label : Y → Prop} (hu : MeasurableSet U)
    (he : MeasurableSet E) (hξ : Measurable ξ)
    (hw : ∀ y ∈ U,label y) :
    MeasurableSet (E ∩ (ξ ⁻¹' U)) ∧
      P.law x (witnessed P A D T (E ∩ (ξ ⁻¹' U))) ≤
        P.law x (witnessed P A D T (E ∩ {v | label (ξ v)})) :=
  ⟨he.inter (hξ hu),measure_mono <| fun _ hv => ⟨⟨hv.1.1,hv.1.2.1,hw _ hv.1.2.2⟩,hv.2⟩⟩

end RenewableSelfRevision.HistoricalTransitionAudit
