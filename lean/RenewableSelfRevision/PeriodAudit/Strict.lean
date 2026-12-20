import RenewableSelfRevision.PeriodAudit.Symmetry
noncomputable section
namespace RenewableSelfRevision.PeriodAudit
open HistoricalFormation.Floquet Real Filter Topology Matrix Set
open scoped Matrix.Norms.Operator

theorem radius_box : R 2.4 0.25 ∈ Ioo (2.412:ℝ) 2.414 := by
  unfold R
  rw [mem_Ioo,lt_sqrt (by norm_num),sqrt_lt (by norm_num) (by norm_num)]
  norm_num

theorem upper_short : exp 2.414 < 11.2 := by
  have he := (abs_le.mp (exp_bound (x:=0.6035) (by norm_num) (n:=8) (by norm_num))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have h : exp 0.6035 ≤ 1.829 := by linarith
  rw [show (2.414:ℝ) = (4:ℕ)*0.6035 by norm_num,exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le h _).trans_lt (by norm_num)
theorem lower_short : 1.733 < exp 0.55 := by
  have he := (abs_le.mp (exp_bound (x:=0.55) (by norm_num) (n:=8) (by norm_num))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  linarith
theorem lower_long : 9.8 < exp 2.288 := by
  have he := (abs_le.mp (exp_bound (x:=0.572) (by norm_num) (n:=8) (by norm_num))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have h : 1.77 ≤ exp 0.572 := by linarith
  rw [show (2.288:ℝ) = (4:ℕ)*0.572 by norm_num,exp_nat_mul]
  exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) h _)

theorem unfavorable : growth (-0.4) 2.4 0.25 1 < -0.10 := by
  let r := R 2.4 0.25
  have hl : 2.412 < r := radius_box.1
  have hu : r < 2.414 := radius_box.2
  have hr : 0 < r := by linarith
  have ha := (exp_lt_exp.mpr hu).trans upper_short
  have h1 := inv_anti₀ (exp_pos _) ha.le
  have h2 := inv_anti₀ (by norm_num) lower_short.le
  have hh : 0.25/r*sinh r < sinh 0.55 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hr]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hl.le (sinh_nonneg_iff.mpr (by norm_num)))
    rw [sinh_eq,sinh_eq,exp_neg,exp_neg]
    linarith [lower_short]
  rw [growth,f,mul_one,div_one]
  have hx := arsinh_lt_arsinh.mpr hh
  rw [arsinh_sinh] at hx
  unfold r at hx
  linarith

theorem favorable : 1.19 < growth (-0.4) 2.4 0.25 4 := by
  let r := R 2.4 0.25
  have hl : 2.412 < r := radius_box.1
  have hu : r < 2.414 := radius_box.2
  have hr : 0 < r := by linarith
  have he : 9.8 * sinh 7.36 < sinh (r*4) := by
    have hh := mul_lt_mul_of_pos_right lower_long (sinh_pos_iff.mpr (by norm_num : (0:ℝ)<7.36))
    refine hh.trans (lt_of_le_of_lt ?_ (sinh_lt_sinh.mpr
      (show 2.288+7.36 < r*4 by linarith)))
    rw [sinh_eq,sinh_eq,exp_add,neg_add,exp_add]
    linarith [mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (by norm_num : -(2.288:ℝ) ≤ 2.288)) (exp_pos (-7.36)).le]
  have hh : sinh 7.36 < 0.25/r*sinh (r*4) := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ hr]
    linarith [sinh_nonneg_iff.mpr (by norm_num : (0:ℝ) ≤ 7.36),mul_le_mul_of_nonneg_left hu.le
      (sinh_nonneg_iff.mpr (by norm_num : (0:ℝ) ≤ 7.36))]
  have hx := arsinh_lt_arsinh.mpr hh
  rw [arsinh_sinh] at hx
  unfold r at hx
  rw [growth,f]
  linarith

end RenewableSelfRevision.PeriodAudit
