import RenewableSelfRevision.Supply.Solve

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset PowerSeries Matrix Sparse
open scoped Classical
variable {S : Type*} [Fintype S] [DecidableEq S] (K : Matrix S S ℝ) (R : ℝ)
  (d t : ℕ) (o : S)

def row (K : Matrix S S ℝ) (R : ℝ) (n : ℕ) (i : S) :=
  ((unit K R ^ n) *ᵥ 1) i

def sample (i : S) := mk (fun n => row K R (d*n+t) i)

def hop (i j : S) :=
  if j ∈ component K o then (0 : ℝ⟦X⟧) else C (unit K R i j) * sample K R d t j

abbrev insideMatrix (K : Matrix S S ℝ) (R : ℝ) (o : S) := unit (block K (component K o)) R

def force : ℕ → component K o → ℝ⟦X⟧
  | 0, _ => 0
  | k+1, i => (∑ j, hop K R d (t+k) o i.val j) +
      ∑ a, C (insideMatrix K R o i a) * force k a

theorem row_succ (n : ℕ) (i : S) :
    row K R (n+1) i = ∑ j, unit K R i j * row K R n j := by
  rw [row,pow_succ',←mulVec_mulVec]
  rfl

theorem split_row (n k : ℕ) (i : component K o) :
    row K R (d*n+t+k) i.val =
      coeff n (force K R d t o k i) +
      ∑ j, (insideMatrix K R o ^ k) i j * row K R (d*n+t) j.val := by
  induction k generalizing i with
  | zero => simp [force,Matrix.one_apply]
  | succ k ih =>
    rw [←Nat.add_assoc,row_succ,force,map_add,map_sum,map_sum]
    simp only [coeff_C_mul,pow_succ',Matrix.mul_apply,sum_mul,mul_assoc]
    have he (j : S) : coeff n (hop K R d (t+k) o i.val j) =
        if j ∈ component K o then 0 else unit K R i.val j * row K R (d*n+t+k) j := by
      by_cases hj : j ∈ component K o <;>
        simp [hop,hj,sample,coeff_C_mul,Nat.add_assoc]
    simp_rw [he]
    conv_rhs => rw [add_assoc]
    conv_rhs => rhs; rhs; rw [sum_comm]
    simp_rw [←mul_sum]
    rw [←sum_add_distrib]
    simp_rw [←mul_add,←ih]
    simp_rw [show ∀ x, insideMatrix K R o i x = unit K R i.val x.val from fun _ => rfl]
    rw [←sum_over (component K o) (fun j => unit K R i.val j * row K R (d*n+t+k) j)]
    rw [←sum_add_distrib]
    exact sum_congr rfl fun j _ => by split <;> simp

def channel (i : component K o) : ℝ⟦X⟧ :=
  C (row K R t i.val) + X * force K R d t o d i

theorem decompose (i : component K o) :
    sample K R d t i.val =
      ∑ j, coefficients (insideMatrix K R o ^ d) i j * channel K R d t o j := by
  have he (a : component K o) (n : ℕ) :
      row K R (d*(n+1)+t) a.val =
        coeff n (force K R d t o d a) +
        ∑ j, (insideMatrix K R o ^ d) a j * row K R (d*n+t) j.val := by
    rw [Nat.mul_add,Nat.mul_one,Nat.add_right_comm]
    exact split_row K R d t o n d a
  simpa only [sample,channel,mul_zero,zero_add] using
    forced (insideMatrix K R o ^ d) (fun a n => row K R (d*n+t) a.val)
      (force K R d t o d) he i

end RenewableSelfRevision.Supply
