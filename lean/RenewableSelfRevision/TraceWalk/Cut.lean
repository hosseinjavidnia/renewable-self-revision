import RenewableSelfRevision.TraceWalk.Observed

/-! Split a surviving finite path at the exact observation time. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open scoped Classical
variable {ι : Type*} [Fintype ι] (v m : ι → ℝ) (G : Set (ι → ℝ)) (B : ℝ)
open Markov Markov.Law
variable (hv : ∀ i, 0 < v i) (i : ι) (ε : ℝ) (n k : ℕ) (x : ι → ℝ)

def via := (chain v hv).probability (n+k) () (checked G x i ε B n)

theorem via_bounds : via v G B hv i ε n k x ∈ Set.Icc (0:ℝ) 1 :=
  probability_bounds .. 

theorem no_price : mass v 0 G B k x = (chain v hv).probability k () (accepted G B x) := by
  rw [expectation v _ G B x hv,probability]
  apply Law.expect_congr
  intro w _ _
  have hh : multiplier v 0 B w = 1 := by
    rw [multiplier_eq,rate_apply]
    simp
  simp [scored,hh]

theorem via_zero :
    via v G B hv i ε 0 k x = if x i < ε then mass v 0 G B k x else 0 := by
  rw [via,zero_add,probability,no_price v G B hv]
  by_cases h : x i < ε
  · simp [checked,state,h,probability]
  · simp [checked,state,h,Law.expect_const]

theorem via_step :
    via v G B hv i ε (n+1) k x = if x ∈ G then
      ∑ a, prob v a * via v G B hv i ε n k (advance B x a) else 0 := by
  rw [via,probability,show n+1+k=n+k+1 by omega,Law.expect_succ]
  by_cases h : x ∈ G
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [checked,accepted_cons,h,true_and,via,probability,
      List.take_succ_cons,state,List.foldl_cons,chain,smul_eq_mul]
    congr 1
    apply Law.expect_congr
    intro w _ _
    split_ifs <;> rfl
  · simp [checked,accepted_cons,h,Law.expect_const]

theorem via_out (hx : x ∉ G) : via v G B hv i ε n k x = 0 := by
  cases n
  · cases k <;> simp [via_zero,mass,hx]
  · simp [via_step,hx]

end RenewableSelfRevision.TraceWalk
