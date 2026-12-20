import RenewableSelfRevision.HistoricalSignalAudit.Anchors
import RenewableSelfRevision.HistoricalSignalAudit.Arithmetic
import RenewableSelfRevision.HistoricalSignalAudit.Compilation
import RenewableSelfRevision.HistoricalSignalAudit.Together

noncomputable section
namespace RenewableSelfRevision.HistoricalSignalAudit
open HistoricalInformation Finset

theorem onset {p d L : ℝ} (C : Starts p d) (hp : 0 < p) (hd : 0 ≤ d)
    (hl : 0 ≤ L) {z : ℕ → ℝ} (hz : ∀ n,0 ≤ z n ∧ z n ≤ L*C.start n) :
    let b := min d (1-p)
    (∀ n : ℕ, p/(p+b)*(1-(1-p-b)^n) ≤ ∑ i ∈ range n,C.win i) ∧
    Summable C.win ∧ p/(p+b) ≤ ∑' i,C.win i ∧
    Summable z ∧ ∑' i,z i ≤ L/p ∧
    (∑' i,z i)/(∑' i,C.win i) ≤ L*(p+b)/p^2 := by
  have hc := le_min hd (sub_nonneg.mpr C.budget)
  have he := (C.eventual hp hd).1
  have hu := eventual_onset hp hc
    (by linarith [min_le_right d (1-p)]) (by simp [Starts.total]) (C.steps hp hd)
    (fun n => he.sum_le_tsum (range n) (fun i _ =>
      (mul_nonneg hp.le (C.live i)).trans (C.lo i)))
  have ht := C.mean hp hl hz
  exact ⟨C.positive hp hd,he,hu,ht.1,ht.2,conditional_time hp hc hl hu ht.2⟩









end RenewableSelfRevision.HistoricalSignalAudit
