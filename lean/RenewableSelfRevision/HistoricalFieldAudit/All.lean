import RenewableSelfRevision.HistoricalFieldAudit.Entrance
import RenewableSelfRevision.HistoricalFieldAudit.Gaussian
import RenewableSelfRevision.HistoricalFieldAudit.Hazard
import RenewableSelfRevision.HistoricalFieldAudit.Counts
import RenewableSelfRevision.HistoricalFieldAudit.Offset
import RenewableSelfRevision.HistoricalFieldAudit.Transient

/-! Uniqueness and convergence of the invariant law for the field skeleton. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldAudit.Skeleton
open MeasureTheory

theorem conclusion {E : Type*} [MeasurableSpace E] (S : Skeleton E) (x : E) :
    ∃ (δ ρ : ℝ) (π : Measure E), S.Geometric δ ρ ∧ IsProbabilityMeasure π ∧
      S.Limit π ∧ S.Invariant π ∧ Integrable S.V π ∧
      (∫ y, S.V y ∂π) ≤ S.K ∧
      (∀ ν : Measure E, IsProbabilityMeasure ν → S.Invariant ν → ν = π) ∧
      ∀ z f, Test f → ∀ n : ℕ,
      |S.eval n f z - (∫ y, f y ∂π)| ≤ ρ^n / 2 * (2 + δ*(2*S.V z + S.K)) := by
  obtain ⟨δ,ρ,hd,hp,hu,hb⟩ := S.mixing
  have h : S.Geometric δ ρ := ⟨hd,hp,hu,hb⟩
  obtain ⟨π,hπ,ht⟩ := h.converge x
  have hl : S.Limit π := ht
  have hm := hl.moment x
  exact ⟨δ,ρ,π,h,hπ,hl,hl.stationary x,hm.1,hm.2,
    fun _ _ hi => hl.unique hi,fun z _ hf n => h.rate hl z hf n⟩

end RenewableSelfRevision.HistoricalFieldAudit.Skeleton
