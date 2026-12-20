import RenewableSelfRevision.HistoricalSignalAudit.Activation

noncomputable section
namespace RenewableSelfRevision.HistoricalSignalAudit
open HistoricalInformation HistoricalDynamics Finset Filter Topology
open scoped Classical ENNReal

structure Starts (p d : ℝ) where
  start : ℕ → ℝ
  win : ℕ → ℝ
  die : ℕ → ℝ
  init : start 0=1
  live : ∀ i,0 ≤ start i
  failure : ∀ i,0 ≤ die i
  balance : ∀ i,start (i+1) + win i + die i = start i
  lo : ∀ i,p*start i ≤ win i
  hi : ∀ i,die i ≤ d*start i

namespace Starts
variable {p d : ℝ} (C : Starts p d)

def total (n : ℕ) := ∑ i ∈ range n,C.win i

theorem reached (n : ℕ) : C.start n + C.total n + (∑ i ∈ range n,C.die i) = 1 := by
  induction n with
  | zero => simp [total,C.init]
  | succ n ih =>
    unfold total at *
    rw [sum_range_succ,sum_range_succ]
    linarith [C.balance n]

theorem next_bound (i : ℕ) : C.start (i+1) ≤ C.start i * (1-p) := by
  linarith [C.lo i,C.failure i,C.balance i]

include C in
theorem budget : p ≤ 1 := by
  have hh := C.next_bound 0
  rw [C.init] at hh
  linarith [C.live 1]

theorem capped (i : ℕ) : C.die i ≤ min d (1-p)*C.start i := by
  rcases le_total d (1-p) with hu|hu
  · rw [min_eq_left hu];exact C.hi i
  rw [min_eq_right hu]
  linarith [C.lo i,C.live (i+1),C.balance i]

theorem steps (hp : 0 < p) (hd : 0 ≤ d) (n : ℕ) :
    p + (1-p-min d (1-p))*C.total n ≤ C.total (n+1) := by
  have hc : 0 ≤ min d (1-p) := le_min hd (sub_nonneg.mpr C.budget)
  have he : p * (∑ i ∈ range n,C.die i) ≤ min d (1-p) * C.total n := by
    unfold total
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro i _
    exact (mul_le_mul_of_nonneg_left (C.capped i) hp.le).trans (by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (C.lo i) hc)
  have hi : C.total (n+1) = C.total n+C.win n := sum_range_succ C.win n
  linarith [C.lo n,congrArg (p * ·) (C.reached n)]

theorem positive (hp : 0 < p) (hd : 0 ≤ d) (n : ℕ) :
    p/(p+min d (1-p)) * (1-(1-p-min d (1-p))^n) ≤ C.total n :=
  hybridBound hp (le_min hd (sub_nonneg.mpr C.budget))
    (by linarith [min_le_right d (1-p)]) (by simp [total]) (C.steps hp hd) n

theorem eventual (hp : 0 < p) (hd : 0 ≤ d) :
    Summable C.win ∧ p/(p+d) ≤ ∑' i,C.win i := by
  have hn (i) := (mul_nonneg hp.le (C.live i)).trans (C.lo i)
  have hs : Summable C.win := summable_of_sum_range_le hn (fun n => show C.total n ≤ 1 by
    have hu : 0 ≤ ∑ i ∈ range n,C.die i := sum_nonneg fun i _ => C.failure i
    linarith [C.live n,C.reached n])
  have hc := le_min hd (sub_nonneg.mpr C.budget)
  refine ⟨hs,le_trans ?_ (eventual_onset hp hc
    (by linarith [min_le_right d (1-p)]) (by simp [total]) (C.steps hp hd)
    (fun n => hs.sum_le_tsum (range n) (fun _ _ => hn _)))⟩
  exact div_le_div_of_nonneg_left hp.le (by positivity)
    (add_le_add_left (min_le_left _ _) _)

theorem mean {L : ℝ} (hp : 0 < p) (hl : 0 ≤ L)
    {z : ℕ → ℝ} (hz : ∀ n,0 ≤ z n ∧ z n ≤ L*C.start n) :
    Summable z ∧ ∑' n,z n ≤ L/p := expected hp C.budget C.init C.live C.next_bound hl hz

end Starts
end RenewableSelfRevision.HistoricalSignalAudit
