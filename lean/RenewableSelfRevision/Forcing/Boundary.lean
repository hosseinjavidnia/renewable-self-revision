import RenewableSelfRevision.Forcing.Single

noncomputable section
namespace RenewableSelfRevision.Forcing
open Real Finset Filter Topology Markov Markov.Law Perron Perron.Block Reversal Sensitivity Transport

variable {s r b : ℝ}

/-- Positive but arbitrarily small variance at the same positive mean
if the reciprocal experiment need not use the same physical protocol.
Work is expressed in thermal units. Both missing row masses are nonnegative. -/
theorem different (hr : r ∈ Set.Ioc (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) s) :
    ∃ (M N : Block Unit Bool) (W : Unit → Bool → ℝ),
      Nonempty (Calibrated M N 1 W) ∧ (∑ x, M.p () x) = r ∧
      (∑ x, N.p () x) < r ∧ M.localMean W () = s ∧
      covariance W W () M.eigen.law = b^2 ∧
      Tendsto (fun B => loss M (store M W s) () B / s) atTop (𝓝 (π^2*b^2/8/s)) := by
  let W : Unit → Bool → ℝ := fun _ x => if x then s+b else s-b
  let M := one (fun _ : Bool => r/2) (fun _ => half_pos hr.1)
  let N := one (fun x => r/2*exp (-W () x))
    (fun _ => mul_pos (half_pos hr.1) (exp_pos _))
  have hm : ∑ x, M.p () x = r := by simp [M,one];ring
  have hn : ∑ x, N.p () x < r := by
    have hh (x : Bool) : N.p () x < M.p () x := by
      have hp : 0 < W () x := by cases x <;> simp [W] <;> linarith [hb.1,hb.2]
      exact mul_lt_of_lt_one_right (half_pos hr.1) (exp_lt_one_iff.mpr (neg_lt_zero.mpr hp))
    rw [←hm,Fintype.sum_bool,Fintype.sum_bool]
    exact add_lt_add (hh _) (hh _)
  let C : Calibrated M N 1 W := {
    rev := Equiv.refl _
    support := fun _ _ => iff_of_true (half_pos hr.1)
      (mul_pos (half_pos hr.1) (exp_pos _))
    origin := fun _ _ _ => rfl
    target := fun _ _ _ => rfl
    positive := one_pos
    potential := fun _ => 0
    ratio := by
      intro i x _
      change log (r/2/(r/2*exp (-W () x))) = W () x/1 + 0 - 0
      rw [div_mul_eq_div_div,div_self (half_pos hr.1).ne',one_div,log_inv,log_exp]
      ring }
  obtain ⟨he,hv⟩ := moments hm W
  have hp := hr.1
  have hh : M.localMean W () = s := by
    rw [he,Fintype.sum_bool]
    simp only [M,one,W,if_true,Bool.false_eq_true,if_false]
    field_simp
    ring
  have hk : covariance W W () M.eigen.law = b^2 := by
    rw [hv,hh,Fintype.sum_bool]
    simp only [M,one,W,if_true,Bool.false_eq_true,if_false]
    field_simp
    ring
  refine ⟨M,N,W,⟨C⟩,hm,hn,hh,hk,?_⟩
  have ht := (port_limit M () W ((pow_pos hb.1 2).trans_eq hk.symm)).div_const s
  rw [hh,hk] at ht
  exact ht

end RenewableSelfRevision.Forcing
