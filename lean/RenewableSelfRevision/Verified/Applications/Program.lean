import RenewableSelfRevision.Admission.Evidence

/-! A single simultaneous event for Theorem 21.1. The transfer radius
is path dependent. A zero completion count incurs no test. -/
noncomputable section
namespace RenewableSelfRevision.Admission
open MeasureTheory ProbabilityTheory Set Learning
variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m}
    {ι : Type*} [Fintype ι] [Nonempty ι] [IsProbabilityMeasure μ]

theorem program_test (T : ι → Trials μ F) {η : ℝ} (hη : 0 < η) (h1 : η ≤ 1) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - η ≤ μ.real G ∧
    ∀ ω ∈ G, ∀ i k, 0 < retained (T i) k ω →
      ∀ d β, valid (T i) k ω d β →
      let x := average (T i) k ω
      let w := a (Fintype.card ι) η (retained (T i) k ω) +
        cost (T i) k ω β / retained (T i) k ω
      x - w ≤ d ∧ d ≤ x + w ∧
      (d ≤ 0 → x - w ≤ 0) ∧ (∀ δ, δ ≤ d → 2*w < δ → 0 < x-w) := by
  let S := toMeasurable μ (Bad T η)
  have hm : MeasurableSet S := measurableSet_toMeasurable _ _
  refine ⟨Sᶜ,hm.compl,?_,?_⟩
  · rw [measureReal_compl hm,measureReal_univ_eq_one]
    apply sub_le_sub_left
    have e : μ S = μ (Bad T η) := measure_toMeasurable _
    rw [Measure.real,e]
    exact simultaneous T hη h1
  · intro ω hω i k hk d β hβ
    have he : ω ∉ Bad T η := fun h => hω (subset_toMeasurable μ _ h)
    have h := enclosure T he i k hk hβ
    have hs := screen h
    rw [abs_le] at h
    unfold width at h
    exact ⟨by linarith, by linarith, fun hd => le_of_not_gt (fun hp =>
      (not_lt_of_ge hd) (hs.1 hp)), fun _ he' ht => hs.2 (ht.trans_le he')⟩

end RenewableSelfRevision.Admission
