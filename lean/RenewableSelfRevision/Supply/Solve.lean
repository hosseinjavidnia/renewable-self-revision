import RenewableSelfRevision.Supply.Leading

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset PowerSeries Matrix
open scoped Classical
variable {S : Type*} [Fintype S] [DecidableEq S] (K : Matrix S S ℝ)

theorem propagate (i j : S) :
    coefficients K i j = (if i = j then 1 else 0) +
      X * ∑ a, coefficients K i a * C (K a j) := by
  ext n
  cases n with
  | zero =>
    simp [coefficients,Matrix.one_apply]
  | succ n =>
    rw [map_add,coeff_succ_X_mul,map_sum]
    simp only [coefficients,coeff_mk,coeff_mul_C,pow_succ,Matrix.mul_apply]
    split <;> simp

theorem solve (U W : S → ℝ⟦X⟧)
    (h : ∀ i, U i = W i + X * ∑ a, C (K i a) * U a) (i : S) :
    U i = ∑ j, coefficients K i j * W j := by
  have hw (j) : W j = U j - X * ∑ a, C (K j a) * U a := (eq_sub_iff_add_eq.mpr (h j).symm)
  simp_rw [hw,mul_sub,sum_sub_distrib]
  rw [eq_sub_iff_add_eq]
  have ht : ∑ j, coefficients K i j * (X * ∑ a, C (K j a) * U a) =
      ∑ a, (X * ∑ j, coefficients K i j * C (K j a)) * U a := by
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [ht,show U i = ∑ j, (if i = j then (1:ℝ⟦X⟧) else 0)*U j by simp,
    ←sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [←add_mul,←propagate]

theorem forced (U : S → ℕ → ℝ) (W : S → ℝ⟦X⟧)
    (h : ∀ i n, U i (n+1) = coeff n (W i) + ∑ j, K i j * U j n) (i : S) :
    PowerSeries.mk (U i) =
      ∑ j, coefficients K i j * (C (U j 0) + X * W j) := by
  apply solve K (fun j => mk (U j)) (fun j => C (U j 0)+X*W j)
  intro j
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [coeff_mk,map_add,coeff_succ_X_mul,map_sum,coeff_C_mul,h]
    simp

end RenewableSelfRevision.Supply
