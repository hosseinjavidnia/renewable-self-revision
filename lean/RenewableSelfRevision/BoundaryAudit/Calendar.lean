import RenewableSelfRevision.Counting.Launch
import Mathlib.Data.Matrix.Bilinear

/-! A fixed calendar observation integrates over paid founding times.
The kernel after first founding includes all later losses and returns,
with the stage flag retained even if the body becomes inactive again. -/
noncomputable section
namespace RenewableSelfRevision.Counting.Calendar
open Filter Topology Matrix Predictor
open scoped Matrix.Norms.Operator Classical
variable {S A : Type*} [Fintype S] [Fintype A]
  (Q : Matrix A A ℝ) (B : Matrix A S ℝ) (R : Matrix S S ℝ) {t s : ℝ}

def full : Matrix (A ⊕ S) (A ⊕ S) ℝ := fromBlocks Q B 0 R

theorem physical (h : Arrival Q B) (k : Killed R) : Killed (full Q B R) := by
  constructor
  · intro i j
    cases i <;> cases j <;> simp [full,h.count]
    · exact h.leave _ _
    · exact k.off _ _
  intro i
  cases i with
  | inl i => simpa [full,Fintype.sum_sum_type] using h.loss i
  | inr i => simpa [full,Fintype.sum_sum_type] using k.rows i

theorem stage (X : Matrix (A ⊕ S) (A ⊕ S) ℝ) :
    upperLeft (X * full Q B R) = upperLeft X * Q ∧
    upperRight (X * full Q B R) = upperLeft X * B + upperRight X * R := by
  change (X * fromBlocks Q B 0 R).toBlocks₁₁ = X.toBlocks₁₁ * Q ∧
    (X * fromBlocks Q B 0 R).toBlocks₁₂ = X.toBlocks₁₁ * B + X.toBlocks₁₂ * R
  rw [← fromBlocks_toBlocks X,fromBlocks_multiply]
  simp

theorem before (ht : 0 ≤ t) :
    upperLeft (flow (full Q B R) t) = flow Q t := by
  apply unique_flow ht (upperLeft ∘ flow (full Q B R))
  · rw [Function.comp_apply,flow_zero]
    ext i j
    simp [upperLeft_apply,Matrix.one_apply]
  · intro u _
    have h := (upperLeft (S:=S) (A:=A)).hasFDerivAt.comp_hasDerivAt u (forward (full Q B R) u)
    rw [(stage Q B R _).1] at h
    exact h.hasDerivWithinAt

def prod : Matrix A S ℝ →L[ℝ] Matrix S S ℝ →L[ℝ] Matrix A S ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (mulLinearMap ℝ))

def prefixAt (t s : ℝ) := upperRight (flow (full Q B R) s) * flow R (t-s)

theorem rate (t : ℝ) (hs : 0 ≤ s) :
    HasDerivAt (prefixAt Q B R t) (flow Q s * B * flow R (t-s)) s := by
  have h := (upperRight (S:=S) (A:=A)).hasFDerivAt.comp_hasDerivAt s (forward (full Q B R) s)
  rw [(stage Q B R _).2,before Q B R hs] at h
  have hh := (backward R (t-s)).scomp (h:=fun x => t-x) s ((hasDerivAt_id' s).const_sub t)
  have he := ((prod (S:=S) (A:=A)).hasFDerivAt.comp_hasDerivAt s h).clm_apply hh
  change HasDerivAt (prefixAt Q B R t)
    ((flow Q s * B + upperRight (flow (full Q B R) s) * R) * flow R (t-s) +
      upperRight (flow (full Q B R) s) * ((-(1:ℝ)) • (R * flow R (t-s)))) s at he
  simpa [Matrix.add_mul,Matrix.mul_assoc] using he

theorem by_date (ht : 0 ≤ t) :
    upperRight (flow (full Q B R) t) = ∫ s in (0:ℝ)..t, flow Q s * B * flow R (t-s) := by
  have hc : Continuous (flow Q) := continuous_iff_continuousAt.mpr fun r => (forward Q r).continuousAt
  have hr : Continuous (flow R) := continuous_iff_continuousAt.mpr fun r => (forward R r).continuousAt
  have hi : IntervalIntegrable (fun s => flow Q s * B * flow R (t-s)) MeasureTheory.volume 0 t :=
    ((hc.matrix_mul continuous_const).matrix_mul
      (hr.comp (continuous_const.sub continuous_id'))).intervalIntegrable _ _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=prefixAt Q B R t)
    (fun s hs => rate Q B R t ((Set.uIcc_of_le ht ▸ hs : s ∈ Set.Icc (0:ℝ) t).1)) hi
  have hz : upperRight (flow (full Q B R) 0) = 0 := by
    ext i j
    simp [upperRight_apply,flow_zero]
  unfold prefixAt at he
  rw [hz,Matrix.zero_mul,sub_zero,sub_self,flow_zero,Matrix.mul_one] at he
  exact he.symm

end RenewableSelfRevision.Counting.Calendar
