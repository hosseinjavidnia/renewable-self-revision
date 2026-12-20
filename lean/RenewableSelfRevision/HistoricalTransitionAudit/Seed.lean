import RenewableSelfRevision.HistoricalTransitionAudit.Episode

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit
open EntranceAudit MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical ProbabilityTheory

variable {S Ω : Type*} [MetricSpace S] [MeasurableSpace S] [MeasurableSpace Ω]
    (P : Process S Ω) (x : S) (τ σ : Ω → ℝ≥0∞) (b : S)

def seeded (A : Set ℝ≥0∞) (E : Set Ω) :=
  (P.law x).restrict (live τ σ)
      ((stamp P.Z τ ⁻¹' (A ×ˢ {b})) ∩ (shift P τ ⁻¹' E))

variable [PolishSpace S] [BorelSpace S]
    {τ σ} (K : Kernel S Ω) (hk : ∀ s,K s=P.law s)
    (ht : Measurable τ) (hs : (P.view x).Down τ) (hd : (P.view x).Down σ)
    {A : Set ℝ≥0∞} {E : Set Ω} (ha : MeasurableSet A) (he : MeasurableSet E)

include hk ht hs hd ha he in
theorem factor :
    seeded P x τ σ b A E =
      entrance P x τ σ (A ×ˢ {b}) * (P.law b E) := by
  let D := A ×ˢ {b}
  have hm : MeasurableSet D := ha.prod (measurableSet_singleton _)
  rw [seeded,rectangle P x K hk ht hs hd hm he,mul_comm,←setLIntegral_const]
  refine setLIntegral_congr_fun hm fun z hz => ?_
  have h : z.2=b := hz.2
  rw [h,hk]

include hk ht hs hd ha he in
theorem sameTime (hb : 0<entrance P x τ σ (Set.univ ×ˢ {b}))
    (hu : 0<P.law b E) :
    0 < seeded P x τ σ b univ E ∧
    seeded P x τ σ b A E / seeded P x τ σ b univ E =
      entrance P x τ σ (A ×ˢ {b}) / entrance P x τ σ (univ ×ˢ {b}) := by
  rw [factor P x b K hk ht hs hd ha he,
    factor P x b K hk ht hs hd MeasurableSet.univ he]
  exact ⟨ENNReal.mul_pos hb.ne' hu.ne', ENNReal.mul_div_mul_right _ _ hu.ne' (measure_ne_top _ _)⟩

end RenewableSelfRevision.HistoricalTransitionAudit
