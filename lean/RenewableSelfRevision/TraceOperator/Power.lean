import RenewableSelfRevision.TraceOperator.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace RenewableSelfRevision.TraceOperator
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (A : H →L[ℝ] H) (hA : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫) (hp : ∀ x, 0 ≤ ⟪A x,x⟫)

include hA in
theorem symmetric_power (n : ℕ) (x y : H) :
    ⟪(A^n) x,y⟫ = ⟪x,(A^n) y⟫ := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,hA,ih,← ContinuousLinearMap.mul_apply,
      ← pow_succ,← pow_succ']

def quotient (x : H) := ⟪A x,x⟫ / ‖x‖^2

include hp in
theorem quotient_nn (x : H) : 0 ≤ quotient A x :=
  div_nonneg (hp x) (sq_nonneg _)

theorem quotient_below (x : H) : quotient A x * ‖x‖ ≤ ‖A x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' := norm_pos_iff.mpr hx
  rw [quotient,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  simpa only [sq,mul_assoc] using mul_le_mul_of_nonneg_right
    (real_inner_le_norm (A x) x) hx'.le

include hA hp

/-- Apply positivity to the difference of the two normalized consecutive
vectors after clearing denominators. -/
theorem quotient_above (x : H) : ‖A x‖ ≤ quotient A (A x) * ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : A x = 0
  · simp [hy,quotient]
  have hx' := norm_pos_iff.mpr hx
  have hy' := norm_pos_iff.mpr hy
  have h := hp (‖A x‖ • x - ‖x‖ • A x)
  rw [map_sub,map_smul,map_smul,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
    hA (A x) x,real_inner_self_eq_norm_sq] at h
  rw [quotient,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hx'
  linarith [mul_le_mul_of_nonneg_right (real_inner_le_norm (A x) x) (sq_nonneg ‖A x‖)]

theorem quotient_mono (x : H) : quotient A x ≤ quotient A (A x) := by
  by_cases hx : x = 0
  · simp [hx]
  exact le_of_mul_le_mul_right ((quotient_below A x).trans (quotient_above A hA hp x))
    (norm_pos_iff.mpr hx)

theorem orbit_sandwich (n : ℕ) (x : H) :
    quotient A x ^ n * ‖x‖ ≤ ‖(A^n) x‖ ∧
    ‖(A^n) x‖ ≤ quotient A ((A^n) x) ^ n * ‖x‖ := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    constructor
    · rw [pow_succ, mul_assoc,pow_succ,ContinuousLinearMap.mul_apply]
      have h := pow_le_pow_left₀ (quotient_nn A hp x) (quotient_mono A hA hp x) n
      exact le_trans (mul_le_mul h (quotient_below A x)
        (mul_nonneg (quotient_nn A hp x) (norm_nonneg _))
        (pow_nonneg (quotient_nn A hp _) _)) (ih (A x)).1
    rw [pow_succ',ContinuousLinearMap.mul_apply,pow_succ',mul_assoc]
    have h := pow_le_pow_left₀ (quotient_nn A hp _) (quotient_mono A hA hp ((A^n) x)) n
    exact (quotient_above A hA hp _).trans (mul_le_mul_of_nonneg_left
      ((ih x).2.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (quotient_nn A hp _))

theorem orbit_bound {n : ℕ} (hn : 0 < n) {x : H} (hx : 0 < ‖(A^n) x‖) :
    (‖(A^n) x‖/‖x‖)^(1/(n:ℝ)) ≤ ⟪A ((A^n) x),(A^n) x⟫ / ‖(A^n) x‖^2 := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr fun h => by simp [h] at hx
  have hu := (div_le_iff₀ hx').mpr (orbit_sandwich A hA hp n x).2
  rw [one_div]
  exact (Real.rpow_le_rpow (by positivity) hu (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans_eq
    (Real.pow_rpow_inv_natCast (quotient_nn A hp _) hn.ne')

end RenewableSelfRevision.TraceOperator
