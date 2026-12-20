import RenewableSelfRevision.Predictor.Flow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Matrix.Block

/-! A paid launch enters A and may not immediately count as a return.
Only first completion in S is absorbing and counted. -/
noncomputable section
namespace RenewableSelfRevision.Counting
open Filter Topology Matrix Predictor
open scoped Matrix.Norms.Operator Classical
variable {S A : Type*} [Fintype S] [Fintype A]
  (Q : Matrix A A ℝ) (B : Matrix A S ℝ) {t : ℝ}

def generator : Matrix (A ⊕ S) (A ⊕ S) ℝ := fromBlocks Q B 0 0

def upperLeft : Matrix (A ⊕ S) (A ⊕ S) ℝ →L[ℝ] Matrix A A ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := toBlocks₁₁
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

def upperRight : Matrix (A ⊕ S) (A ⊕ S) ℝ →L[ℝ] Matrix A S ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := toBlocks₁₂
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

theorem left_step (X : Matrix (A ⊕ S) (A ⊕ S) ℝ) :
    upperLeft (X * generator Q B) = upperLeft X * Q := by
  change (X * fromBlocks Q B 0 0).toBlocks₁₁ = X.toBlocks₁₁ * Q
  nth_rw 1 [← fromBlocks_toBlocks X]
  rw [fromBlocks_multiply,toBlocks_fromBlocks₁₁,Matrix.mul_zero,add_zero]

theorem right_step (X : Matrix (A ⊕ S) (A ⊕ S) ℝ) :
    upperRight (X * generator Q B) = upperLeft X * B := by
  change (X * fromBlocks Q B 0 0).toBlocks₁₂ = X.toBlocks₁₁ * B
  nth_rw 1 [← fromBlocks_toBlocks X]
  rw [fromBlocks_multiply,toBlocks_fromBlocks₁₂,Matrix.mul_zero,add_zero]

theorem upperLeft_apply (X : Matrix (A ⊕ S) (A ⊕ S) ℝ) (i j : A) :
    upperLeft X i j = X (.inl i) (.inl j) := rfl
theorem upperRight_apply (X : Matrix (A ⊕ S) (A ⊕ S) ℝ) (i : A) (j : S) :
    upperRight X i j = X (.inl i) (.inr j) := rfl

theorem active (ht : 0 ≤ t) :
    upperLeft (flow (generator Q B) t) = flow Q t := by
  apply unique_flow ht (upperLeft ∘ flow (generator Q B))
  · rw [Function.comp_apply,flow_zero]
    ext i j
    simp [upperLeft_apply,Matrix.one_apply]
  · intro s _
    have h := (upperLeft (S:=S) (A:=A)).hasFDerivAt.comp_hasDerivAt s (forward (generator Q B) s)
    rw [left_step] at h
    exact h.hasDerivWithinAt

theorem density (ht : 0 ≤ t) :
    HasDerivAt (upperRight ∘ flow (generator Q B)) (flow Q t * B) t := by
  have h := (upperRight (S:=S) (A:=A)).hasFDerivAt.comp_hasDerivAt t (forward (generator Q B) t)
  rwa [right_step,active Q B ht] at h

theorem first_return (ht : 0 ≤ t) :
    upperRight (flow (generator Q B) t) = ∫ s in (0:ℝ)..t, flow Q s * B := by
  have hc : Continuous (flow Q) := continuous_iff_continuousAt.mpr fun r => (forward Q r).continuousAt
  have hi : IntervalIntegrable (fun s => flow Q s * B) MeasureTheory.volume 0 t :=
    (hc.matrix_mul continuous_const).intervalIntegrable _ _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=upperRight ∘ flow (generator Q B)) (fun s hs =>
      density Q B ((Set.uIcc_of_le ht ▸ hs : s ∈ Set.Icc (0:ℝ) t).1)) hi
  rw [Function.comp_apply,Function.comp_apply] at he
  have hz : upperRight (flow (generator Q B) 0) = 0 := by
    ext i j
    simp [upperRight_apply,flow_zero]
  rwa [hz,sub_zero,eq_comm] at he

end RenewableSelfRevision.Counting
