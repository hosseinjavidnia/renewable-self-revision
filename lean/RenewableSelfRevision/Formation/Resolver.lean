import RenewableSelfRevision.Predictor.Poisson
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Finset Filter Real Topology Matrix RenewableSelfRevision.Predictor
open scoped Classical Matrix.Norms.Operator NNReal
noncomputable section
namespace RenewableSelfRevision.Formation

variable {S : Type*} [Fintype S] {Q : Matrix S S ℝ}

def visits [DecidableEq S] (Q : Matrix S S ℝ) := (1-Q)⁻¹
def payoff (α : S → ℝ) (Q : Matrix S S ℝ) (f : S → ℝ) := α ⬝ᵥ (Q *ᵥ f)

theorem contract {D : ℝ} (hd : 0 ≤ D) (hD : D < 1)
    (hn : ∀ i j, 0 ≤ Q i j) (hr : ∀ i, ∑ j, Q i j ≤ D) : ‖Q‖ < 1 := by
  apply lt_of_le_of_lt _ hD
  rw [Matrix.linfty_opNorm_def]
  change ((↑(_ : ℝ≥0)) : ℝ) ≤ ((↑(⟨D,hd⟩ : ℝ≥0)) : ℝ)
  change (univ.sup fun i => ∑ j, ‖Q i j‖₊) ≤ (⟨D,hd⟩ : ℝ≥0)
  refine Finset.sup_le ?_
  intro i _
  rw [← NNReal.coe_le_coe,NNReal.coe_sum]
  simpa only [coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg (hn _ _)] using hr i

theorem eroded {ξ : ℝ} (hξ : ξ ∈ Set.Ico (0:ℝ) 1) (hq : Subkernel Q) :
    ‖ξ • Q‖ < 1 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hξ.1]
  exact (mul_le_of_le_one_right hξ.1 hq.norm).trans_lt hξ.2

variable [DecidableEq S]

theorem inverse (h : ‖Q‖ < 1) : visits Q = ∑' n : ℕ, Q^n :=
  Matrix.inv_eq_left_inv (geom_series_mul_neg Q h)

theorem solve (h : ‖Q‖ < 1) : visits Q * (1-Q) = 1 ∧ (1-Q) * visits Q = 1 := by
  rw [inverse h]
  exact ⟨geom_series_mul_neg Q h,mul_neg_geom_series Q h⟩

theorem renewal (h : ‖Q‖ < 1) :
    visits Q = 1 + visits Q * Q ∧ visits Q = 1 + Q * visits Q := by
  obtain ⟨hl,hr⟩ := solve h
  rw [mul_sub,mul_one] at hl
  rw [sub_mul,one_mul] at hr
  exact ⟨sub_eq_iff_eq_add.mp hl,sub_eq_iff_eq_add.mp hr⟩

theorem visit_sum (h : ‖Q‖ < 1) (i j : S) :
    HasSum (fun n : ℕ => (Q^n) i j) (visits Q i j) := by
  rw [inverse h]
  have hi := (summable_geometric_of_norm_lt_one h).hasSum
  change Tendsto (fun s : Finset ℕ => ∑ n ∈ s, (Q^n) i j) atTop _
  simpa only [Function.comp_def,Matrix.sum_apply] using
    (continuous_apply_apply i j).continuousAt.tendsto.comp hi

theorem visit_nn (h : ‖Q‖ < 1) (hq : Subkernel Q) (i j : S) : 0 ≤ visits Q i j :=
  (visit_sum h i j).nonneg fun n => by
    induction n generalizing i j with
    | zero => rw [pow_zero,Matrix.one_apply]; split <;> norm_num
    | succ n ih =>
      rw [pow_succ,Matrix.mul_apply]
      exact sum_nonneg fun k _ => mul_nonneg (ih i k) (hq.nn k j)

theorem rewards (h : ‖Q‖ < 1) (α f : S → ℝ) :
    HasSum (fun n : ℕ => payoff α (Q^n) f) (payoff α (visits Q) f) := by
  unfold payoff mulVec dotProduct
  exact hasSum_sum fun i _ => HasSum.mul_left (α i)
    (hasSum_sum fun j _ => (visit_sum h i j).mul_right (f j))

theorem cohort {D : Type*} [Fintype D] (Q : D → Matrix S S ℝ) (h : ∀ i, ‖Q i‖ < 1)
    (α f : D → S → ℝ) :
    HasSum (fun n : ℕ => ∑ i, payoff (α i) ((Q i)^n) (f i))
      (∑ i, payoff (α i) (visits (Q i)) (f i)) :=
  hasSum_sum fun i _ => rewards (h i) _ _

end RenewableSelfRevision.Formation
