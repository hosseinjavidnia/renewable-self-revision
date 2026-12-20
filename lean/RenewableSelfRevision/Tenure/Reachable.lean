import RenewableSelfRevision.Tenure.Green
import RenewableSelfRevision.Sparse.Restriction

noncomputable section
namespace RenewableSelfRevision.Tenure
open Matrix Finset Formation Sparse Filter Topology
open scoped Classical
variable {S : Type*} [Fintype S] [DecidableEq S] {Q : Matrix S S ℝ} {ν τ : S → ℝ}

def live (Q : Matrix S S ℝ) (ν : S → ℝ) := mask {i | active Q ν i} Q

theorem live_power (hq : NN Q) (ν : S → ℝ) {i : S} (hi : active Q ν i) (j : S) (n : ℕ) :
    (live Q ν ^ n) i j = (Q^n) i j := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',Matrix.mul_apply,Matrix.mul_apply]
    apply sum_congr rfl
    intro k _
    rcases (hq i k).eq_or_lt with hz|hh
    · simp [live,mask,←hz]
    have hk := active_next hi (.single hh)
    rw [ih hk,show live Q ν i k = Q i k from if_pos ⟨hi,hk⟩]

theorem live_sum (hq : NN Q) (hn : 0 ≤ ν) (hp : ∀ i, 0 < τ i)
    (hs : Summable (fun n : ℕ => payoff ν (Q^n) τ)) :
    transient (live Q ν) := by
  intro i j
  by_cases hi : active Q ν i
  · simp_rw [live_power hq ν hi]
    exact access_row hq hn hp hi hs j
  rw [←summable_nat_add_iff 1]
  convert (summable_zero (α:=ℝ) (β:=ℕ)) using 1
  funext n
  rw [pow_succ',Matrix.mul_apply]
  simp [live,mask,hi]

theorem paid_visits (hq : NN Q) (hn : 0 ≤ ν) (hp : ∀ i, 0 < τ i)
    (hs : Summable (fun n : ℕ => payoff ν (Q^n) τ)) (c : S → ℝ) :
    HasSum (fun n : ℕ => payoff ν (Q^n) c) (payoff ν (visits (live Q ν)) c) := by
  convert (live_sum hq hn hp hs).total ν c using 1
  funext n
  unfold payoff mulVec dotProduct
  apply sum_congr rfl
  intro i _
  rcases (hn i).eq_or_lt with hz|hh
  · simp [←hz]
  simp_rw [live_power hq ν (i:=i) ⟨i,hh,.refl⟩]

end RenewableSelfRevision.Tenure
