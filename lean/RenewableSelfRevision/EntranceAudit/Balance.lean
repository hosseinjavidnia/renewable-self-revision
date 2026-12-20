import RenewableSelfRevision.EntranceAudit.Repeated
noncomputable section
namespace RenewableSelfRevision.EntranceAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical

open ProbabilityTheory
variable {Ω I S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Fintype I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {π : Measure S}
    {X : ℝ → Ω → S} {u : S → ℝ} {a g : S → ℝ} {b : I → S → ℝ}

theorem generator_zero (hs : ∀ t : ℝ, 0 ≤ t → Measure.map (X t) μ = π)
    (hx : ∀ t : ℝ, 0 ≤ t → AEMeasurable (X t) μ)
    (hu : Measurable u) (hn : ∀ x, 0 ≤ u x)
    (hi : Integrable (fun w => u (X 1 w)-u (X 0 w)) μ)
    (hg : Integrable g π)
    (hd : (∫ w, u (X 1 w)-u (X 0 w) ∂μ) = ∫ t in Ioc (0:ℝ) 1, ∫ w, g (X t w) ∂μ) :
    (∫ x, g x ∂π) = 0 := by
  have he : IdentDistrib (X 0) (X 1) μ μ :=
    ⟨hx _ le_rfl,hx _ zero_le_one,(hs _ le_rfl).trans (hs _ zero_le_one).symm⟩
  have hh := Shared.truncate _ _ (he.comp hu)
    (Eventually.of_forall fun _ => hn _) (Eventually.of_forall fun _ => hn _) hi
  simp only [Function.comp_apply] at hh
  rw [hd] at hh
  have hm (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : (∫ w, g (X t w) ∂μ) = ∫ x, g x ∂π := by
    have hh := hs t ht.1.le
    rw [← integral_map (hx t ht.1.le) (hh.symm ▸ hg.aestronglyMeasurable),hh]
  rw [setIntegral_congr_fun measurableSet_Ioc hm] at hh
  simpa using hh

theorem paid_balance (hz : (∫ x, g x ∂π) = 0)
    (ha : Integrable a π) (hb : ∀ i, Integrable (b i) π)
    (he : ∀ᵐ x ∂π, g x = a x - ∑ i, b i x) :
    (∫ x, a x ∂π) = ∑ i, ∫ x, b i x ∂π := by
  have hh := integrable_finset_sum Finset.univ fun i _ => hb i
  rw [integral_congr_ae he,integral_sub ha hh,integral_finset_sum _ (fun i _ => hb i)] at hz
  exact sub_eq_zero.mp hz
end RenewableSelfRevision.EntranceAudit
