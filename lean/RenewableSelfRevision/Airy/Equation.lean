import RenewableSelfRevision.Airy.Series
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Termwise differentiation on compact intervals and the two
independent initial conditions. -/
noncomputable section
namespace RenewableSelfRevision.Airy
open Filter Set Topology

variable {k : ℕ} {x : ℝ}

theorem curve_deriv (hk : k ≤ 1) (x : ℝ) :
    HasDerivAt (curve k) (tangent k x) x := by
  let R := |x|+1
  have hm : x ∈ Ioo (-R) R := abs_lt.mp (lt_add_one _)
  exact hasDerivAt_tsum_of_isPreconnected
    (g:=fun n t => term k t n) (g':=fun n t => slope k t n)
    (slope_sum k R) isOpen_Ioo isPreconnected_Ioo
    (fun n t _ => term_deriv hk n t)
    (fun n _ h => slope_bound k n (abs_lt.mpr h).le) hm (term_sum k x) hm

theorem tangent_expansion (k : ℕ) (x : ℝ) :
    tangent k x = k + ∑' n, slope k x (n+1) := Summable.tsum_eq_zero_add (slope_sum k x)

theorem tangent_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (tangent k) (x*curve k x) x := by
  let R := |x|+1
  have hm : x ∈ Ioo (-R) R := abs_lt.mp (lt_add_one _)
  have he : tangent k = fun t => k + ∑' n, slope k t (n+1) := funext (tangent_expansion k)
  rw [he,curve,← tsum_mul_left]
  refine HasDerivAt.const_add _ (hasDerivAt_tsum_of_isPreconnected
    (g:=fun n t => slope k t (n+1)) (g':=fun n t => t*term k t n)
    ((term_sum k R).mul_left R) isOpen_Ioo isPreconnected_Ioo
    (fun n t _ => slope_deriv k n t) ?_ hm ((summable_nat_add_iff 1).mpr (slope_sum k x)) hm)
  intro n t ht
  have hh := (abs_lt.mpr ht).le
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul hh (term_bound k n hh) (norm_nonneg _) ((abs_nonneg _).trans hh)

theorem curve_zero (k : ℕ) : curve k 0 = (0:ℝ)^k := by
  rw [curve,Summable.tsum_eq_zero_add (term_sum k 0)]
  have he (n : ℕ) : term k 0 (n+1) = 0 := by
    rw [term,zero_pow (show 3*(n+1)+k ≠ 0 by omega),mul_zero]
  simp [he,show term k 0 0 = (0:ℝ)^k by simp [term,coef]]

theorem tangent_zero (k : ℕ) : tangent k 0 = k := by
  rw [tangent_expansion]
  have he (n : ℕ) : slope k 0 (n+1) = 0 := by simp [slope]
  simp [he]

theorem curve_lower (hx : 0 ≤ x) (k : ℕ) : x^k ≤ curve k x := by
  rw [curve,Summable.tsum_eq_zero_add (term_sum k x),show term k x 0 = x^k by simp [term,coef]]
  exact le_add_of_nonneg_right (tsum_nonneg fun _ => term_nn hx _ _)

theorem tangent_lower (hx : 0 ≤ x) (k : ℕ) : (k:ℝ) ≤ tangent k x := by
  rw [tangent_expansion]
  exact le_add_of_nonneg_right (tsum_nonneg fun _ => slope_nn hx _ _)

abbrev U := curve 0
abbrev V := curve 1
abbrev U' := tangent 0
abbrev V' := tangent 1

theorem dU (x : ℝ) : HasDerivAt U (U' x) x := curve_deriv zero_le_one _
theorem dV (x : ℝ) : HasDerivAt V (V' x) x := curve_deriv le_rfl _
theorem dU' (x : ℝ) : HasDerivAt U' (x*U x) x := tangent_deriv _ _
theorem dV' (x : ℝ) : HasDerivAt V' (x*V x) x := tangent_deriv _ _

theorem wronskian (x : ℝ) : U x*V' x-U' x*V x = 1 := by
  let f (t : ℝ) := U t*V' t-U' t*V t
  have hd (t : ℝ) : HasDerivAt f 0 t := by
    refine (((dU t).mul (dV' t)).sub ((dU' t).mul (dV t))).congr_deriv ?_
    ring
  have he : f x = f 0 := is_const_of_deriv_eq_zero
    (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) _ _
  exact he.trans (by simp [f,U,V,U',V',curve_zero,tangent_zero])

end RenewableSelfRevision.Airy
