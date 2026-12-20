import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-! Fundamental power series for y''=xy. Indices 0 and 1 designate
the two initial data at zero. -/
noncomputable section
namespace RenewableSelfRevision.Airy
open Filter Set Topology

def coef (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => coef k n / ((3*n+k+2)*(3*n+k+3))

def term (k : ℕ) (x : ℝ) (n : ℕ) := coef k n * x^(3*n+k)
def slope (k : ℕ) (x : ℝ) : ℕ → ℝ
  | 0 => k
  | n+1 => coef k n / (3*n+k+2) * x^(3*n+k+2)

def curve (k : ℕ) (x : ℝ) := ∑' n, term k x n
def tangent (k : ℕ) (x : ℝ) := ∑' n, slope k x n

variable {k n : ℕ} {x R : ℝ}

theorem coef_pos (k n : ℕ) : 0 < coef k n := by
  induction n with
  | zero => exact one_pos
  | succ n ih => rw [coef]; positivity

theorem term_nn (hx : 0 ≤ x) (k n : ℕ) : 0 ≤ term k x n :=
  mul_nonneg (coef_pos ..).le (by positivity)

theorem slope_nn (hx : 0 ≤ x) (k n : ℕ) : 0 ≤ slope k x n := by
  cases n with
  | zero => rw [slope]; positivity
  | succ n => rw [slope]; have := coef_pos k n; positivity

theorem term_bound (k n : ℕ) (hx : |x| ≤ R) : ‖term k x n‖ ≤ term k R n := by
  rw [term,term,norm_mul,norm_pow,Real.norm_of_nonneg (coef_pos ..).le,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx _) (coef_pos ..).le

theorem slope_bound (k n : ℕ) (hx : |x| ≤ R) : ‖slope k x n‖ ≤ slope k R n := by
  cases n with
  | zero => simp [slope]
  | succ n =>
    have hp := coef_pos k n
    rw [slope,slope,norm_mul,norm_pow,Real.norm_of_nonneg (by positivity),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx _) (by positivity)

theorem term_next (k n : ℕ) (x : ℝ) :
    term k x (n+1) = term k x n * (x^3/((3*n+k+2)*(3*n+k+3))) := by
  rw [term,term,coef,show 3*(n+1)+k = 3*n+k+3 by omega,pow_add]
  ring

theorem term_sum (k : ℕ) (x : ℝ) : Summable (term k x) := by
  refine summable_of_ratio_norm_eventually_le (show (1:ℝ)/2 < 1 by norm_num) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*|x|^3))] with n hn
  rw [term_next,norm_mul,mul_comm (1/2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [norm_div,norm_pow,Real.norm_eq_abs,Real.norm_of_nonneg (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have he : (0:ℝ) ≤ k := Nat.cast_nonneg _
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]

theorem slope_sum (k : ℕ) (x : ℝ) : Summable (slope k x) := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_norm_bounded ((term_sum k |x|).mul_right (|x|^2)) fun n => ?_
  refine (slope_bound k (n+1) le_rfl).trans ?_
  rw [slope,term,pow_add, mul_assoc]
  have hp := coef_pos k n
  exact mul_le_mul_of_nonneg_right
    (div_le_self hp.le (by linarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) k]))
      (by positivity)

theorem term_deriv (hk : k ≤ 1) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => term k t n) (slope k x n) x := by
  cases n with
  | zero =>
    rcases (show k=0 ∨ k=1 by omega) with rfl | rfl <;> simp [term,coef,slope]
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_id' _
  | succ n =>
    refine ((hasDerivAt_pow (3*(n+1)+k) x).const_mul (coef k (n+1))).congr_deriv ?_
    rw [slope,coef,show 3*(n+1)+k-1=3*n+k+2 by omega]
    push_cast
    field_simp
    ring

theorem slope_deriv (k n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => slope k t (n+1)) (x*term k x n) x := by
  refine ((hasDerivAt_pow (3*n+k+2) x).const_mul (coef k n/(3*n+k+2))).congr_deriv ?_
  rw [term,show 3*n+k+2-1=3*n+k+1 by omega,pow_succ]
  push_cast
  field_simp

end RenewableSelfRevision.Airy
