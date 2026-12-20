import RenewableSelfRevision.Boundary.Transport
import Mathlib.Tactic.Ring

noncomputable section
namespace RenewableSelfRevision.Boundary.Mass
open Finset
open scoped Classical

variable {X : Type*} [Fintype X] (P Q : Mass X)

def common (i : X) := min (P.p i) (Q.p i)
def residual (i : X) := P.p i - P.common Q i
def tv := ∑ i, P.residual Q i

theorem residual_nn (i : X) : 0 ≤ P.residual Q i := sub_nonneg.mpr (min_le_left _ _)
theorem tv_nn : 0 ≤ P.tv Q := sum_nonneg fun i _ => P.residual_nn Q i

theorem overlap : P.tv Q = 1 - ∑ i, P.common Q i := by
  simp only [tv,residual,sum_sub_distrib,P.total]

theorem symmetric : Q.tv P = P.tv Q := by
  have he (i : X) : Q.common P i = P.common Q i := min_comm _ _
  rw [overlap,overlap]
  simp only [he]

theorem half_distance : P.tv Q = (∑ i, |P.p i - Q.p i|)/2 := by
  have he (i : X) : |P.p i - Q.p i| = P.residual Q i + Q.residual P i := by
    unfold residual common
    rcases le_total (P.p i) (Q.p i) with h|h
    · rw [min_eq_left h,min_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    rw [min_eq_left h,min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  simp_rw [he,sum_add_distrib,show ∑ i, P.residual Q i = P.tv Q from rfl,show ∑ i, Q.residual P i = P.tv Q from symmetric P Q]
  ring

theorem residual_le (i : X) : P.residual Q i ≤ P.tv Q :=
  single_le_sum (f:=P.residual Q) (fun j _ => P.residual_nn Q j) (mem_univ i)

theorem disjoint (i : X) : P.residual Q i * Q.residual P i = 0 := by
  unfold residual common
  rcases le_total (P.p i) (Q.p i) with h|h
  · rw [min_eq_left h,sub_self,zero_mul]
  rw [min_eq_left h,sub_self,mul_zero]

def maximal (i j : X) :=
  (if i=j then P.common Q i else 0) + P.residual Q i * Q.residual P j / P.tv Q

theorem maximal_row (i : X) : ∑ j, P.maximal Q i j = P.p i := by
  simp only [maximal,sum_add_distrib,sum_ite_eq,mem_univ,if_true,
    ←sum_div,←mul_sum,show ∑ j, Q.residual P j = P.tv Q from symmetric P Q]
  by_cases he : P.tv Q = 0
  · have hh := (P.residual_le Q i).trans_eq he
    unfold residual at hh ⊢
    rw [he,mul_zero,zero_div,add_zero]
    exact le_antisymm (min_le_left _ _) (by linarith)
  rw [mul_div_cancel_right₀ _ he,residual]
  ring

theorem transpose (i j : X) : P.maximal Q i j = Q.maximal P j i := by
  rw [maximal,maximal,mul_comm (Q.residual P j),symmetric P Q]
  by_cases h : i=j
  · subst j
    simp [common,min_comm]
  simp [h,Ne.symm h]

theorem correct : P.maximal Q ∈ P.plans Q := by
  refine ⟨fun i j => add_nonneg ?_
    (div_nonneg (mul_nonneg (P.residual_nn Q i) (Q.residual_nn P j)) (P.tv_nn Q)),
    P.maximal_row Q,fun j => ?_⟩
  · split
    · exact le_min (P.nn i) (Q.nn i)
    exact le_rfl
  simp_rw [transpose P Q,Q.maximal_row P]

def mismatch (γ : X → X → ℝ) := cost γ (fun i j => if i=j then 0 else 1)

theorem diagonal {γ : X → X → ℝ} (h : γ ∈ P.plans Q) :
    mismatch γ = 1 - ∑ i, γ i i := by
  have he (i j : X) : γ i j * (if i=j then (0:ℝ) else 1) =
      γ i j - (if i=j then γ i j else 0) := by split <;> simp
  simp only [mismatch,cost,he,sum_sub_distrib,sum_ite_eq,mem_univ,if_true,h.2.1,P.total]

theorem sharp : mismatch (P.maximal Q) = P.tv Q := by
  rw [diagonal P Q (P.correct Q),overlap]
  simp [maximal,disjoint]

theorem disagreement {γ : X → X → ℝ} (h : γ ∈ P.plans Q) : P.tv Q ≤ mismatch γ := by
  rw [diagonal P Q h,overlap]
  exact sub_le_sub_left (sum_le_sum fun i _ => le_min (plan_bound h i i)
    ((single_le_sum (f:=fun k => γ k i) (fun j _ => h.1 j i) (mem_univ i)).trans_eq (h.2.2 i))) _

end RenewableSelfRevision.Boundary.Mass
