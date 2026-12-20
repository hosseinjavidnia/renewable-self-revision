import RenewableSelfRevision.HistoricalTransitionAudit.Activated
import RenewableSelfRevision.HistoricalTransitionAudit.Alternating
import RenewableSelfRevision.HistoricalTransitionAudit.Beliefs
import RenewableSelfRevision.HistoricalTransitionAudit.Challenges
import RenewableSelfRevision.HistoricalTransitionAudit.Changes
import RenewableSelfRevision.HistoricalTransitionAudit.Core
import RenewableSelfRevision.HistoricalTransitionAudit.Hybrid
import RenewableSelfRevision.HistoricalTransitionAudit.Preload
import RenewableSelfRevision.HistoricalTransitionAudit.Seed
import RenewableSelfRevision.HistoricalTransitionAudit.Tests
import RenewableSelfRevision.HistoricalTransitionAudit.Tight
import RenewableSelfRevision.HistoricalDynamics.Path

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit
open HistoricalDynamics Shared Real

theorem singleRegime :
    (Shifts.R (fun _ => 2))⁻¹=1/2 ∧
    ¬(∀ n : ℕ, ∃ i≥n,(fun _ : ℕ => ()) (i+1)≠(fun _ : ℕ => ()) i) := by
  constructor
  · rw [Shifts.Rsum (fun _ => by norm_num)]
    simp only [Shared.product,Finset.prod_const,Finset.card_range,←inv_pow]
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  simp
















end RenewableSelfRevision.HistoricalTransitionAudit
