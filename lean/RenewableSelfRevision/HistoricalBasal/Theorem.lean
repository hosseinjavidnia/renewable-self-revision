import RenewableSelfRevision.HistoricalBasal.Basal
import RenewableSelfRevision.HistoricalBasal.Canon
import RenewableSelfRevision.HistoricalBasal.Hereditary
import RenewableSelfRevision.HistoricalBasal.Machine
import RenewableSelfRevision.HistoricalBasal.Windows
import RenewableSelfRevision.HistoricalBasal.Quotient

namespace RenewableSelfRevision.HistoricalBasal
open Set Real

theorem finite_blind {e T : ℝ} (he : 0 < e) (hu : e < 1/2) (ht : 0 < T)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ Scale.pass e r 4 1 ∧ 1-exp (-(r*T)) < δ ∧
      ∀ z y,∃ v,Machine.Edge true (!z) (decide (0 < r)) (Machine.core z y) v ∧
        Relation.ReflTransGen (Machine.Edge true (!z) (decide (0 < r))) v
          (Machine.core (!z) y) := by
  let r := min (-log (1-e)) (δ/(2*T))
  have hr : 0 < r := lt_min (Scale.logBound he hu).1 (by positivity)
  have he' : r ≤ δ/(2*T) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at he'
  refine ⟨r,hr,Scale.blind he hu hr.le (min_le_left _ _),?_,?_⟩
  · linarith [add_one_le_exp (-(r*T))]
  intro z y
  rw [decide_eq_true hr]
  exact ⟨_,Machine.crossing true z y⟩

end RenewableSelfRevision.HistoricalBasal
