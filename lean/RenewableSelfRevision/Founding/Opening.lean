import RenewableSelfRevision.Founding.FirstCharge
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation MeasureTheory
open scoped ENNReal Classical
variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ)

open RenewableSelfRevision.Ensemble RenewableSelfRevision.Sparse RenewableSelfRevision.Supply Matrix Finset

/-- All funded reversals with receipts are among the verified returns.
The proof carries the actual two-state packet register across the cut. -/
theorem reversed_subset {S : Type} [Fintype S] [DecidableEq S]
    {b u q L H : ℝ} (T : Machine S b u q L H) (m : ℕ) :
    T.repeated q m ≤ T.returns m := by
  let V := (u*q) • T.J
  let P := slots T.K b u q
  have hn := mul_pos T.hu.1 T.hq.1
  have hv : NN V := fun x y => mul_nonneg hn.le (T.marked x y)
  have he : NN P := slots_nn T.nn T.hb.le (Ioo_subset_Icc_self T.hu)
    (Ioo_subset_Icc_self T.hq)
  have hg (j : ℕ) (x : S) : (V^j *ᵥ 1) x ≤ (P^j *ᵥ 1) (true,x) := by
    induction j generalizing x with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',pow_succ' P,←mulVec_mulVec,←mulVec_mulVec]
      have hp := vec_nn (pow_nn he j) (show (0:Bool × S → ℝ) ≤ 1 from fun _ => zero_le_one)
      change (∑ y, V x y * (V^j *ᵥ 1) y) ≤ ∑ y, P (true,x) y * (P^j *ᵥ 1) y
      rw [Fintype.sum_prod_type,Fintype.sum_bool]
      apply le_add_of_le_of_nonneg
      · apply sum_le_sum
        intro y _
        refine mul_le_mul ?_ (ih y)
          (vec_nn (pow_nn hv j) (show (0:S → ℝ) ≤ 1 from fun _ => zero_le_one) y)
          (he _ _)
        change u*q*T.J x y ≤ _
        have hh := mul_le_mul_of_nonneg_left (sub_nonneg.mp
          (show 0 ≤ T.K x y - T.J x y from T.sub x y)) hn.le
        simp only [P,slots,of_apply,if_true]
        exact le_trans hh (le_add_of_nonneg_left (by
          split
          · exact mul_nonneg (sub_pos.mpr T.hu.2).le T.hb.le
          exact le_rfl))
      · exact sum_nonneg fun y _ => mul_nonneg (he _ _) (hp _)
  change T.ν ⬝ᵥ (V^m *ᵥ 1) ≤ atFull T.ν ⬝ᵥ (P^m *ᵥ 1)
  simp only [dotProduct,Fintype.sum_prod_type,Fintype.sum_bool,atFull,if_true,
    Bool.false_eq_true,if_false,zero_mul,sum_const_zero,add_zero]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hg _ _) (T.init _)

end RenewableSelfRevision.Recovery.Tape.Desk
