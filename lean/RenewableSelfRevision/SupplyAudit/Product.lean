import RenewableSelfRevision.Supply.Broken

/-! Exact joint kernel at all passive capacities. A failed trial
is never returned to the learning matrix. -/
noncomputable section
namespace RenewableSelfRevision.Supply.Inlet
open Matrix Sparse Finset Filter Topology
open scoped Classical
variable {S : Type} [Fintype S] [DecidableEq S] (K : Matrix S S ℝ) (b u q : ℝ) (M : ℕ)

def kernel : Matrix (Bin M × S) (Bin M × S) ℝ :=
  of fun x y => ∑ a : Flag, if deliver M x.1 a = y.1 then
    flag u q a * (b^(1-take x.1.val a) * (K^(take x.1.val a)) x.2 y.2)
    else 0

theorem apply (v : Bin M × S → ℝ) (h : Bin M) (i : S) :
    (kernel K b u q M *ᵥ v) (h,i) = ∑ a, flag u q a * (b^(1-take h.val a) *
      (K^(take h.val a) *ᵥ fun j => v (deliver M h a,j)) i) := by
  simp only [kernel,of_apply,mulVec,dotProduct,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type,sum_comm]
  simp [ite_mul,mul_sum,mul_assoc]

theorem avg_sum {T : Type} [Fintype T] (n : ℕ) (f : List Flag → T → ℝ) :
    avg u q n (fun w => ∑ i, f w i) = ∑ i, avg u q n (fun w => f w i) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [avg,ih,mul_sum]
    rw [sum_comm]

theorem average (n : ℕ) (h : Bin M) (i : S) :
    ((kernel K b u q M)^n *ᵥ 1) (h,i) =
      served b u q (fun k => ((K^k) *ᵥ 1) i) M h.val n := by
  induction n generalizing h i with
  | zero => simp [served,avg,uses]
  | succ n ih =>
    rw [pow_succ',←mulVec_mulVec,apply,served,avg]
    refine sum_congr rfl fun a _ => congrArg (flag u q a * ·) ?_
    simp only [ih,served]
    simp only [mulVec,dotProduct,←avg_mul,←avg_sum]
    apply avg_congr
    intro w hw
    have hu := (uses_le (M:=M) (after M h.val a) w).trans ((offers_le _).trans hw.le)
    have ht := take_le h.val a
    rw [uses,show n+1-(take h.val a + uses M (after M h.val a) w) =
      1-take h.val a + (n-uses M (after M h.val a) w) by omega,pow_add,pow_add]
    simp only [deliver,Matrix.mul_apply,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    ring

theorem row_initial (ν : S → ℝ) (n : ℕ) (h : Bin M) :
    (∑ i, ν i * ((kernel K b u q M)^n *ᵥ 1) (h,i)) =
      served b u q (survival K ν) M h.val n := by
  simp only [average,served,survival,dotProduct,←avg_mul,←avg_sum,mul_sum]
  exact avg_congr _ _ fun w _ => sum_congr rfl fun _ _ => mul_left_comm ..

end RenewableSelfRevision.Supply.Inlet
