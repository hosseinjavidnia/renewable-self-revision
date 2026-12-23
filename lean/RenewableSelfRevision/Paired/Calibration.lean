import RenewableSelfRevision.Paired.Moments
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
For A and B an affine identity holds for each offer. It survives empirical
centering even when the calibration frequencies are unequal. All operations
in this file are exact real arithmetic.
-/

noncomputable section
namespace RenewableSelfRevision.Paired
open Triangle

theorem four_affine (second : Bool) (a : Act) :
    fourRevision second a = 1/2 + project (fourWeights second) (fourDebit a) := by
  cases second <;> cases a <;> norm_num [fourRevision, mark, project, fourWeights, fourDebit]

variable {ι : Type} [Fintype ι] (q : ι → ℝ) (sample : ι → Act × Bool)

def weightedMean (x : ι → ℝ) : ℝ := ∑ i, q i * x i

/-- The same formula applies to frequencies on the eight outcomes and to
weights on individual draws. The flip coordinate is ignored by A and B. -/
def calibration (second : Bool) : Moments :=
  moments (weightedMean q) (fun i => markedDebit (sample i))
    (fun i => fourRevision second (sample i).1)

private theorem affine_covariance (hq : ∑ i, q i = 1) (v x y j : ι → ℝ) (w : ℝ × ℝ)
    (hj : ∀ i, j i = 1/2 + project w (x i, y i)) :
    covariance (weightedMean q) v j =
      covariance (weightedMean q) v x * w.1 + covariance (weightedMean q) v y * w.2 := by
  have prod (f : ι → ℝ) :
      weightedMean q (fun i => f i * j i) =
        weightedMean q f / 2 + weightedMean q (fun i => f i * x i) * w.1 +
          weightedMean q (fun i => f i * y i) * w.2 := by
    simp only [weightedMean, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hj i]
    simp only [project]
    ring
  have hmean : weightedMean q j =
      1/2 + weightedMean q x * w.1 + weightedMean q y * w.2 := by
    simpa [weightedMean, hq] using prod (fun _ => 1)
  unfold covariance
  rw [prod, hmean]
  ring

/-- The population weights satisfy the empirical normal equations S w = C.
Only unit total weight is needed, so this includes all probability weights. -/
theorem calibration_solve (hq : ∑ i, q i = 1) (second : Bool) :
    (calibration q sample second).mul (fourWeights second) =
      (calibration q sample second).cross := by
  let x := fun i => (markedDebit (sample i)).1
  let y := fun i => (markedDebit (sample i)).2
  let j := fun i => fourRevision second (sample i).1
  have row (v : ι → ℝ) := affine_covariance q hq v x y j (fourWeights second)
    (fun i => four_affine second (sample i).1)
  have hc : covariance (weightedMean q) y x = covariance (weightedMean q) x y := by
    simp only [covariance, mul_comm]
  apply Prod.ext
  · exact (row x).symm
  · have hy := row y
    rw [hc] at hy
    exact hy.symm

/-- With nonsingular empirical covariance, fitting recovers the population
weights exactly, regardless of the relative frequencies of the offers. -/
theorem calibration_unique (hq : ∑ i, q i = 1) (second : Bool)
    (hd : (calibration q sample second).det ≠ 0) (w : ℝ × ℝ) :
    (calibration q sample second).mul w = (calibration q sample second).cross ↔
      w = fourWeights second :=
  (calibration q sample second).unique hd (calibration_solve q sample hq second) w

end RenewableSelfRevision.Paired
