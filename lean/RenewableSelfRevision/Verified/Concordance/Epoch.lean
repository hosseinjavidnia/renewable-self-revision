import RenewableSelfRevision.HistoricalTransitionAudit.Funding

namespace RenewableSelfRevision.ProcessConcordance
open HistoricalTransitionAudit.Counts HistoricalDynamics.Token

/-- Here the epoch length is n+1. For one through three operations the
    first insult alone is fatal even without an initial switch. -/
theorem funded_epochs (n : ℕ) :
    (∀ k (w : Fin k → Fin 3), ∃ y, Executes ⟨12,1,0⟩ (events 7 1 n w 0) y) ↔
    7 ≤ n + 1 := by
  by_cases hn : 3 ≤ n
  · simpa using universal 7 1 n (by decide) (by decide) (by decide) hn
  rw [iff_false_intro (show ¬ 7 ≤ n + 1 by omega), iff_false]
  intro h
  obtain ⟨y,hy⟩ := h 1 (fun _ => 0)
  have hc : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hc with rfl|rfl|rfl <;>
    simp [events, epoch, matched, Executes, Allowed, projected, Live, price, List.replicate_succ] at hy

end RenewableSelfRevision.ProcessConcordance
