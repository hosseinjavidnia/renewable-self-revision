import RenewableSelfRevision.Recovery.Partition
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}

open MeasureTheory ProbabilityTheory RenewableSelfRevision.Response RenewableSelfRevision.Response.Assay
variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m}
    {α τ : ℝ} {n : ℕ}

namespace Series
variable [IsProbabilityMeasure μ]

def tested (I E : ℕ → Set Ω) := ⋃ i, I i ∩ E i

theorem selected (I E : ℕ → Set Ω) (hi : ∀ i, MeasurableSet (I i))
    (hf : ∀ i, μ.real (I i ∩ E i) ≤ ε*μ.real (I i))
    (he : 0 ≤ ε) (k : ℕ)
    (h : ∀ n ω, (∑ i ∈ Finset.range n, Set.indicator (I i) (fun _ => (1:ℝ)) ω) ≤ k) :
    μ.real (tested I E) ≤ k*ε := by
  apply spending _ _ hf
  intro n
  let f := fun i => Set.indicator (I i) (fun _ => (1:ℝ))
  have hg (i : ℕ) : Integrable (f i) μ := (integrable_const _).indicator (hi i)
  have hc : ∫ ω, ∑ i ∈ Finset.range n, f i ω ∂μ ≤ ∫ _ : Ω, (k:ℝ) ∂μ :=
    integral_mono (integrable_finset_sum _ (fun i _ => hg i)) (integrable_const _) (h n)
  rw [integral_finset_sum _ (fun i _ => hg i)] at hc
  have hh (i : ℕ) : ∫ ω, f i ω ∂μ = μ.real (I i) := by
    rw [show f i = _ from rfl,integral_indicator (hi i),setIntegral_const]
    simp
  simp only [hh,integral_const,measureReal_univ_eq_one,one_smul] at hc
  rw [←Finset.mul_sum,mul_comm (k:ℝ)]
  exact mul_le_mul_of_nonneg_left hc he

theorem after_selection (I E : ℕ → Set Ω) (hi : ∀ i, MeasurableSet (I i))
    (hf : ∀ i, μ.real (I i ∩ E i) ≤ ε*μ.real (I i))
    (he : 0 ≤ ε) (k : ℕ)
    (h : ∀ n ω, (∑ i ∈ Finset.range n, Set.indicator (I i) (fun _ => (1:ℝ)) ω) ≤ k)
    {G : Set Ω} (hg : MeasurableSet G) (hp : 0 < μ.real G) :
    (cond μ G).real (tested I E) ≤ min 1 (k*ε/μ.real G) :=
  conditional_bound ((measureReal_mono inter_subset_left).trans
    (selected I E hi hf he k h)) hg hp

theorem miss_all (R E : ℕ → Set Ω) (he : 0 ≤ ε)
    (hh : ∀ i, R (i+1) ⊆ R i ∩ E i)
    (hp : ∀ i, μ.real (R i ∩ E i) ≤ ε*μ.real (R i)) (n : ℕ) :
    μ.real (R n) ≤ ε^n := by
  induction n with
  | zero => rw [pow_zero];exact measureReal_le_one
  | succ n ih =>
    rw [pow_succ']
    exact (measureReal_mono (hh n)).trans ((hp n).trans (mul_le_mul_of_nonneg_left ih he))

omit [IsProbabilityMeasure μ] in
theorem conditional_failure {A B : Set Ω} (hb : MeasurableSet B)
    (hp : 0 < μ.real B) (h : B ⊆ A) :
    (cond μ B).real A = 1 := by
  rw [conditional_ratio hb,inter_eq_self_of_subset_right h,div_self hp.ne']

end Series
end RenewableSelfRevision.Recovery
