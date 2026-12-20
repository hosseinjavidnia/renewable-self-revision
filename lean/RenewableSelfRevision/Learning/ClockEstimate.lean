import RenewableSelfRevision.Learning.Ville
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

open MeasureTheory Set Real Topology Filter
open scoped NNReal

noncomputable section

namespace RenewableSelfRevision.Learning

theorem exp_tangent (x y : ℝ) : exp x + (y - x) * exp x ≤ exp y := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (y - x)) (exp_pos x).le
  rw [← exp_add, sub_add_cancel] at h
  linarith

theorem exp_difference {x y B : ℝ} (hx : exp x ≤ B) (hy : exp y ≤ B) :
    |exp y - exp x| ≤ |y - x| * B := by
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self (y - x)) (exp_pos y).le
  have h2 := mul_le_mul_of_nonneg_right (neg_le_abs (y - x)) (exp_pos x).le
  rw [abs_le]
  constructor
  · linarith [exp_tangent x y, mul_le_mul_of_nonneg_left hx (abs_nonneg (y-x))]
  · linarith [exp_tangent y x, mul_le_mul_of_nonneg_left hy (abs_nonneg (y-x))]

/-- At most one jump. Even at negative tilt the error is bounded by the
compensator change times the total variation on the interval. -/
theorem single_jump_upper {z a x y m q B : ℝ} (ha : exp z - 1 = a)
    (hyx : y - x = z*m - a*q) (hm : m = 0 ∨ m = 1) (hq : 0 ≤ q)
    (hx : exp x ≤ B) (hy : exp y ≤ B) :
    exp y - exp x - a * exp x * (m-q) ≤
      |a| * q * (|z| * m + |a| * q) * B := by
  have hm' : 0 ≤ m := by rcases hm with rfl | rfl <;> norm_num
  have hb : 0 ≤ B := (exp_pos x).le.trans hx
  have hu := exp_tangent y (y + a*q)
  have he : exp (y + a*q) = exp x * (1 + a*m) := by
    rw [show y + a*q = x + z*m by linarith, exp_add]
    rcases hm with rfl | rfl
    · simp
    · rw [mul_one, mul_one]
      congr 1
      linarith
  rw [he] at hu
  have hdiff : |exp x - exp y| ≤ (|z| * m + |a| * q) * B := by
    rw [abs_sub_comm]
    apply (exp_difference hx hy).trans
    apply mul_le_mul_of_nonneg_right _ hb
    rw [hyx]
    simpa [abs_mul, abs_of_nonneg hq, abs_of_nonneg hm'] using abs_sub (z*m) (a*q)
  calc
    _ ≤ a*q * (exp x - exp y) := by linarith
    _ ≤ |a*q * (exp x - exp y)| := le_abs_self _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hq, mul_assoc (|a| * q)]
      exact mul_le_mul_of_nonneg_left hdiff (by positivity)

theorem single_jump_lower {z a x y m q B : ℝ} (ha : exp z - 1 = a)
    (hyx : y - x = z*m - a*q) (hm : m = 0 ∨ m = 1) (hq : 0 ≤ q)
    (hx : exp x ≤ B) :
    -(a^2 * q * m * B) ≤ exp y - exp x - a * exp x * (m-q) := by
  have hm' : 0 ≤ m := by rcases hm with rfl | rfl <;> norm_num
  have hu := exp_tangent (y+a*q) y
  have he : exp (y + a*q) = exp x * (1 + a*m) := by
    rw [show y + a*q = x + z*m by linarith, exp_add]
    rcases hm with rfl | rfl
    · simp
    · rw [mul_one, mul_one]
      congr 1
      linarith
  rw [he] at hu
  linarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ a^2*q*m by positivity)]



theorem single_jump_abs {z a x y m q B : ℝ} (ha : exp z - 1 = a)
    (hyx : y - x = z*m - a*q) (hm : m = 0 ∨ m = 1) (hq : 0 ≤ q)
    (hx : exp x ≤ B) (hy : exp y ≤ B) :
    |exp y - exp x - a * exp x * (m-q)| ≤
      |a| * (|z| + |a|) * B * q * (m+q) := by
  have hm' : 0 ≤ m := by rcases hm with rfl | rfl <;> norm_num
  have hb : 0 ≤ B := (exp_pos x).le.trans hx
  have he : |a| * |a| = a^2 := by rw [← sq, sq_abs]
  rw [abs_le]
  constructor
  · apply le_trans _ (single_jump_lower ha hyx hm hq hx)
    apply neg_le_neg
    rw [← he]
    calc
      _ = |a| * |a| * B * q * m := by ring
      _ ≤ _ := by gcongr <;> linarith [abs_nonneg z]
  · apply (single_jump_upper ha hyx hm hq hx hy).trans
    have hh : |z| * m + |a| * q ≤ (|z| + |a|) * (m+q) := by
      nlinarith [mul_nonneg (abs_nonneg a) hm', mul_nonneg (abs_nonneg z) hq]
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh (show 0 ≤ |a| *  q by positivity)) hb).trans
    exact le_of_eq (by ring)

theorem variation_bound {m q a x B : ℝ} (hm : 0 ≤ m) (hq : 0 ≤ q)
    (hx : exp x ≤ B) : |a * exp x * (m-q)| ≤ |a| * B * (m+q) := by
  have hh : |m-q| ≤ m+q := by rw [abs_le]; constructor <;> linarith
  have hb : 0 ≤ B := (exp_pos x).le.trans hx
  rw [abs_mul, abs_mul, abs_exp]
  gcongr

def mesh (s t : ℝ≥0) (n i : ℕ) := s + (i:ℝ≥0) * (t-s) / (n+1 : ℝ≥0)

theorem mesh_start (s t : ℝ≥0) (n : ℕ) : mesh s t n 0 = s := by simp [mesh]

theorem mesh_end {s t : ℝ≥0} (hst : s ≤ t) (n : ℕ) : mesh s t n (n+1) = t := by
  rw [mesh, Nat.cast_add, Nat.cast_one, mul_comm, mul_div_cancel_right₀ _ (by positivity)]
  exact add_tsub_cancel_of_le hst

theorem mesh_mono (s t : ℝ≥0) (n : ℕ) : Monotone (mesh s t n) := by
  intro i j hij
  unfold mesh
  gcongr

theorem mesh_diff {s t : ℝ≥0} (hst : s ≤ t) (n i : ℕ) :
    (mesh s t n (i+1) : ℝ) - (mesh s t n i : ℝ) = (t-s : ℝ) / (n+1 : ℝ) := by
  simp only [mesh, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_sub hst,
    NNReal.coe_natCast, NNReal.coe_one, Nat.cast_add, Nat.cast_one]
  ring

theorem mesh_tends (s t : ℝ≥0) :
    Tendsto (fun n : ℕ => (t-s : ℝ) / (n+1 : ℝ)) atTop (𝓝 0) := by
  simpa [mul_one_div] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (t-s : ℝ)

end RenewableSelfRevision.Learning

