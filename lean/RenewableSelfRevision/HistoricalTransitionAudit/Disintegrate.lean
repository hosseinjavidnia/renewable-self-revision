import RenewableSelfRevision.HistoricalTransitionAudit.Stopping

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit
open EntranceAudit MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical ProbabilityTheory

variable {S Ω : Type*} [MetricSpace S] [MeasurableSpace S] [MeasurableSpace Ω]
    (P : Process S Ω) (x : S) (τ σ : Ω → ℝ≥0∞)

def live := {w | τ w < σ w}

def shift (w : Ω) := P.next w (τ w).toReal

def entrance := ((P.law x).restrict (live τ σ)).map (stamp P.Z τ)

instance finite : IsFiniteMeasure (entrance P x τ σ) := by unfold entrance;infer_instance

variable [PolishSpace S] [BorelSpace S]
    {τ σ} (K : Kernel S Ω) [IsMarkovKernel K] (hk : ∀ s,K s=P.law s)
    (ht : Measurable τ) (hs : (P.view x).Down τ) (hd : (P.view x).Down σ)

omit [IsMarkovKernel K] in
include hk ht hs hd in
theorem rectangle {A : Set (ℝ≥0∞ × S)} {B : Set Ω} (ha : MeasurableSet A)
    (hb : MeasurableSet B) :
    (P.law x).restrict (live τ σ)
      ((stamp P.Z τ ⁻¹' A) ∩ (shift P τ ⁻¹' B)) =
      ∫⁻ z in A,K z.2 B ∂(entrance P x τ σ) := by
  let C := (stamp P.Z τ ⁻¹' A) ∩ live τ σ
  have hc : (P.view x).Known τ C := knows hs hd (P.adapted x) P.cad ha
  obtain ⟨hl,hm,hw⟩ := P.markov x τ C hs hc (fun _ h => ne_top_of_lt h.2)
  have he := congrArg (fun μ : Measure Ω => μ B) hw
  dsimp only at he
  rw [Measure.map_apply_of_aemeasurable hm hb,Measure.bind_apply hb hl] at he
  rw [inter_comm,←Measure.restrict_apply' ((stopped ht P.state P.cad) ha),
    entrance,setLIntegral_map (f:=fun z : ℝ≥0∞ × S => K z.2 B) ha ((K.measurable_coe hb).comp measurable_snd)
    (stopped ht P.state P.cad),Measure.restrict_restrict ((stopped ht P.state P.cad) ha)]
  simp only [hk,stamp]
  exact he

include hk ht hs hd in
theorem joint :
    ((P.law x).restrict (live τ σ)).map
      (fun w => (stamp P.Z τ w,shift P τ w)) =
       (entrance P x τ σ) ⊗ₘ (K.comap Prod.snd measurable_snd) := by
  let C := live τ σ
  have hc : (P.view x).Known τ C := by
    simpa [C,live] using knows hs hd (P.adapted x) P.cad
      (MeasurableSet.univ : MeasurableSet (univ : Set (ℝ≥0∞ × S)))
  have hm : AEMeasurable (shift P τ) ((P.law x).restrict C) :=
    (P.markov x τ C hs hc (fun _ h => ne_top_of_lt h)).2.1
  apply Measure.ext_prod
  intro A B ha hb
  rw [Measure.map_apply_of_aemeasurable
    ((stopped ht P.state P.cad).aemeasurable.prodMk hm) (ha.prod hb),
    Measure.compProd_apply_prod ha hb]
  exact rectangle P x K hk ht hs hd ha hb

include hk ht hs hd in
theorem integrate {f : (ℝ≥0∞ × S) × Ω → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w in live τ σ,f (stamp P.Z τ w,shift P τ w) ∂P.law x) =
    ∫⁻ z,∫⁻ w,f (z,w) ∂K z.2 ∂entrance P x τ σ := by
  let C := live τ σ
  have hc : (P.view x).Known τ C := by
    simpa [C,live] using knows hs hd (P.adapted x) P.cad
      (MeasurableSet.univ : MeasurableSet (univ : Set (ℝ≥0∞ × S)))
  have hm : AEMeasurable (shift P τ) ((P.law x).restrict C) :=
    (P.markov x τ C hs hc (fun _ h => ne_top_of_lt h)).2.1
  have hj : AEMeasurable (fun w => (stamp P.Z τ w,shift P τ w)) ((P.law x).restrict C) :=
    (stopped ht P.state P.cad).aemeasurable.prodMk hm
  have he := lintegral_map' hf.aemeasurable hj
  rw [joint P x K hk ht hs hd,Measure.lintegral_compProd hf] at he
  exact he.symm

end RenewableSelfRevision.HistoricalTransitionAudit
