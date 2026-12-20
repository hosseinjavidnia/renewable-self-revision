import RenewableSelfRevision.JointLearning.Episode
import RenewableSelfRevision.JointLearning.Validation
import RenewableSelfRevision.JointLearning.Nulls

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning RenewableSelfRevision.Response MeasureTheory ProbabilityTheory
open RenewableSelfRevision.Response.Assay
variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m} [IsProbabilityMeasure μ]
    {τ α δ n : ℝ}

theorem branch_bound {B E : Set Ω} (hm : MeasurableSet B)
    (h : μ B ≠ 0 → (ProbabilityTheory.cond μ B).real E ≤ α) :
    μ.real (B ∩ E) ≤ α * μ.real B := by
  by_cases hb : μ B = 0
  · have hh := measureReal_mono (μ:=μ) (Set.inter_subset_left (s:=B) (t:=E))
    simpa [measureReal_def,hb] using hh
  have hc := h hb
  rw [measureReal_def,cond_apply hm,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ←measureReal_def,←measureReal_def,←div_eq_inv_mul] at hc
  exact (div_le_iff₀ (ENNReal.toReal_pos hb (measure_ne_top μ _))).mp hc

theorem paid_release (B E : Set Ω) (hm : MeasurableSet B) (hτ : 0 < τ) (ha : 0 < α)
    (h : μ B ≠ 0 → ∃ T : Assay (ProbabilityTheory.cond μ B) F,
      T.Null ∧ ∀ ω ∈ B ∩ E, ∃ k, 1/α ≤ formula τ (T.count k ω) (T.total k ω)) :
    μ.real (B ∩ E) ≤ α * μ.real B := by
  have he : B ∩ E = B ∩ (B ∩ E) := by simp
  rw [he]
  refine branch_bound hm (fun hb => ?_)
  letI := cond_isProbabilityMeasure hb
  obtain ⟨T,ht,hE⟩ := h hb
  exact (fresh T hτ ht ha _ (fun _ _ => le_rfl) _ hE).2

theorem paid_admission (B E : Set Ω) (hm : MeasurableSet B)
    (ha : 0 < α) (ha' : α ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1)
    (h : μ B ≠ 0 → ∃ (T : Trials (ProbabilityTheory.cond μ B) F)
      (U : Predictor.Assay (ProbabilityTheory.cond μ B) F)
      (β : ℕ → Ω → ℝ), ∀ ω ∈ B ∩ E,
      (∃ i d, passes T δ β i ω ∧ d ≤ 0 ∧ meanScore T i ω ≤ retained T i ω*d + β i ω) ∨
      (∃ k, 0 < Predictor.count U k ω ∧
        Predictor.empirical U k ω + rad α (Predictor.count U k ω) < Predictor.average U k ω)) :
    μ.real (B ∩ E) ≤ (δ+α) * μ.real B := by
  have he : B ∩ E = B ∩ (B ∩ E) := by simp
  rw [he]
  refine branch_bound hm (fun hb => ?_)
  letI := cond_isProbabilityMeasure hb
  obtain ⟨T,U,β,hE⟩ := h hb
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
    (add_le_add (Learning.coverage T hd hd') (validate U ha ha')))
  intro ω hω
  rcases hE ω hω with ⟨i,d,hp,hz,hi⟩|h'
  · exact Or.inl (false_forces_miss T hp hz hi)
  exact Or.inr h'

theorem histories {I : Type*} [Fintype I] (B : I → Set Ω) {A E : Set Ω}
    (hm : ∀ i, MeasurableSet (B i)) (hp : Pairwise (fun i j => Disjoint (B i) (B j)))
    (ha : 0 ≤ α) (hr : ∀ i, B i ⊆ A) (he : E ⊆ ⋃ i, B i)
    (h : ∀ i, μ.real (B i ∩ E) ≤ α * μ.real (B i)) :
    μ.real E ≤ α * μ.real A := by
  have hi : E ⊆ ⋃ i, B i ∩ E := by
    intro ω hω
    obtain ⟨i,hi⟩ := mem_iUnion.mp (he hω)
    exact mem_iUnion.mpr ⟨i,hi,hω⟩
  refine (measureReal_mono hi).trans ((measureReal_iUnion_fintype_le _).trans
    ((sum_le_sum (fun i _ => h i)).trans ?_))
  rw [←mul_sum,←measureReal_biUnion_finset
    (fun i _ j _ hij => hp hij) (fun i _ => hm i)]
  exact mul_le_mul_of_nonneg_left (measureReal_mono (Set.iUnion₂_subset fun i _ => hr i)) ha

end RenewableSelfRevision.JointLearning

