import RenewableSelfRevision.HistoricalFieldClosure.Round

/-! Equality of bounded conditional tests passes from deterministic cuts to
all stopping events, without a bounded-horizon assumption. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
namespace Stopping
variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ}

open HistoricalFieldAudit
variable {τ : Ω → ℝ} {A : Set Ω} {F G : Ω → ℝ → ℝ}

theorem random_test (hF : Test (Function.uncurry F)) (h : Measurable τ) :
    Test (fun ω => F ω (τ ω)) :=
  ⟨hF.1.comp (measurable_id.prodMk h),fun ω => hF.2 (ω,τ ω)⟩

theorem frozen (hF : Test (Function.uncurry F)) (hG : Test (Function.uncurry G))
    (h : ∀ t : ℝ, 0 ≤ t → ∀ B : Set Ω, MeasurableSet[ℱ t] B →
      (∫ ω in B, F ω t ∂μ) = ∫ ω in B, G ω t ∂μ)
    (ht : Measurable τ) (ha : AtTime ℱ τ A) (n : ℕ) :
    (∫ ω in A, F ω (upper n (τ ω)) ∂μ) = ∫ ω in A, G ω (upper n (τ ω)) ∂μ := by
  have hm (k) : MeasurableSet (part τ A n k) := ℱ.le _ _ (part_at ha n k)
  have he {f : Ω → ℝ → ℝ} (k) :
      (∫ ω in part τ A n k, f ω (upper n (τ ω)) ∂μ) =
      ∫ ω in part τ A n k, f ω (atGrid n k) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (hm k)] with ω hw
    rw [upper,hw.2]
  have hh : Measurable (fun ω => upper n (τ ω)) := (upper_meas n).comp ht
  rw [← partition τ A n,integral_iUnion hm (disjoint τ A n)
    (random_test hF hh |>.int _),integral_iUnion hm (disjoint τ A n)
    (random_test hG hh |>.int _)]
  refine tsum_congr fun k => ?_
  rw [he,he]
  exact h _ (by unfold atGrid;positivity) _ (part_at ha n k)

def Right (μ : Measure Ω) (F : Ω → ℝ → ℝ) :=
  ∀ᵐ ω ∂μ, ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (F ω) (Ici t) t

theorem take_limit (hF : Test (Function.uncurry F)) (hc : Right μ F)
    (ht : Measurable τ) (hp : ∀ ω, 0 ≤ τ ω) :
    Tendsto (fun n => ∫ ω in A, F ω (upper n (τ ω)) ∂μ) atTop
      (𝓝 (∫ ω in A, F ω (τ ω) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (random_test hF ((upper_meas n).comp ht)).1.aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun ω => ?_) ?_
  · have hh : F ω (upper n (τ ω)) ∈ Icc 0 1 := hF.2 (ω,upper n (τ ω))
    rw [Real.norm_eq_abs,abs_of_nonneg hh.1]
    exact hh.2
  filter_upwards [ae_restrict_of_ae hc] with ω hw
  have he : Tendsto (fun n => upper n (τ ω)) atTop (𝓝[≥] (τ ω)) := by
    simpa using upper_right (hp ω) 0
  exact (hw _ (hp ω)).tendsto.comp he

theorem stop (hF : Test (Function.uncurry F)) (hG : Test (Function.uncurry G))
    (hc : Right μ F) (hd : Right μ G)
    (h : ∀ t : ℝ, 0 ≤ t → ∀ B : Set Ω, MeasurableSet[ℱ t] B →
      (∫ ω in B, F ω t ∂μ) = ∫ ω in B, G ω t ∂μ)
    (ht : Measurable τ) (hp : ∀ ω, 0 ≤ τ ω) (ha : AtTime ℱ τ A) :
    (∫ ω in A, F ω (τ ω) ∂μ) = ∫ ω in A, G ω (τ ω) ∂μ := by
  have e := take_limit (A:=A) hF hc ht hp
  simp_rw [frozen hF hG h ht ha] at e
  exact tendsto_nhds_unique e (take_limit hG hd ht hp)

end Stopping
end RenewableSelfRevision.HistoricalFieldClosure
