import RenewableSelfRevision.Learning.Calibration
import Mathlib.Analysis.Complex.ExponentialBounds

open MeasureTheory Set Real Topology Filter

namespace RenewableSelfRevision.Learning

theorem exp_one_rough : 2.71828 < exp 1 ∧ exp 1 < 2.719 := by
  constructor <;> linarith [exp_one_gt_d9, exp_one_lt_d9]

theorem exp_critical (n : ℕ) {r : ℝ} (h : r = n) :
    2.71828 ^ n ≤ exp r := by
  rw [h, ← mul_one (n:ℝ), exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) exp_one_rough.1.le n

theorem exp_minus_one : exp (-1) < 0.36788 := by
  rw [exp_neg, inv_lt_iff_one_lt_mul₀ (exp_pos _)]
  linarith [exp_one_rough.1]

theorem exp_minus_five : exp (-5) < 0.007 := by
  rw [exp_neg, inv_lt_iff_one_lt_mul₀ (exp_pos _)]
  linarith [exp_critical 5 (r := 5) (by norm_num)]

theorem exp_minus_ten : exp (-10) < 0.00005 := by
  rw [exp_neg, inv_lt_iff_one_lt_mul₀ (exp_pos _)]
  linarith [exp_critical 10 (r := 10) (by norm_num)]

theorem log_forty : log 40 < 3.6892 := by
  have hh : 20 / exp 3 < 0.996 := by
    rw [div_lt_iff₀ (exp_pos _)]
    linarith [exp_critical 3 (r := 3) (by norm_num)]
  have he := log_le_sub_one_of_pos (show 0 < 20 / exp 3 by positivity)
  rw [log_div (by norm_num) (exp_pos _).ne', log_exp] at he
  rw [show (40:ℝ) = 2*20 by norm_num, log_mul (by norm_num) (by norm_num)]
  linarith [log_two_lt_d9]

theorem clock_only_loss :
    0.62 < 0.999 * (1-exp (-1)) * (1-exp (-10)) * exp (-0.01) := by
  have h1 : 0.63212 ≤ 1 - exp (-1) := by linarith [exp_minus_one]
  have h2 : 0.99995 ≤ 1 - exp (-10) := by linarith [exp_minus_ten]
  have h3 : 0.99 ≤ exp (-0.01) := by linarith [add_one_le_exp (-0.01)]
  exact lt_of_lt_of_le (b := 0.999 * 0.63212 * 0.99995 * 0.99) (by norm_num)
    (by gcongr)

theorem clock_only_upper {A : ℝ} (hA : 10 ≤ A) :
    (1+log 40) / ((1-exp (-1))*A) < 0.742 := by
  have he := exp_minus_one
  have hh : 0.63212 * 10 ≤ (1-exp (-1))*A := by gcongr <;> linarith
  rw [div_lt_iff₀ (by linarith : 0 < (1-exp (-1))*A)]
  linarith [log_forty]

theorem clock_only_failure {A : ℝ} (hA : 10 ≤ A) :
    1 * A ∉ interval 1 (log 40) 1 := by
  intro h
  have hh := h.2
  rw [one_mul, one_mul, le_div_iff₀] at hh
  · nlinarith [exp_minus_one, log_forty]
  · linarith [exp_minus_one]

theorem count_only_loss :
    0.30 < (1-exp (-1)) / 2 * ((1-exp (-10))*(1-exp (-5))) ^ 6 := by
  have h1 : 0.63212 ≤ 1 - exp (-1) := by linarith [exp_minus_one]
  have h2 : 0.99995 ≤ 1 - exp (-10) := by linarith [exp_minus_ten]
  have h3 : 0.993 ≤ 1 - exp (-5) := by linarith [exp_minus_five]
  exact lt_of_lt_of_le (b := 0.63212 / 2 * (0.99995*0.993)^6) (by norm_num)
    (by gcongr)

theorem count_only_failure {A : ℝ} (hA : A ≤ 1) :
    1 * A ∉ interval 1 (log 40) 7 := by
  intro h
  have hh := (max_le_iff.mp h.1).2
  rw [one_mul, one_mul, div_le_iff₀ (by linarith [exp_one_rough.1] : 0 < exp 1-1)] at hh
  nlinarith [exp_one_rough.1, exp_one_rough.2, log_forty]

end RenewableSelfRevision.Learning

