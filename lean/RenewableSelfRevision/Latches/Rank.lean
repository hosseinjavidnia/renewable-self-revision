import RenewableSelfRevision.Latches.Rows
noncomputable section
namespace RenewableSelfRevision.Latches
open Filter Set Topology RenewableSelfRevision.Learning
variable {S : Type*} [Fintype S] {p : Rates} {α β C t M : ℝ}

theorem determinant {J K : Fin 4 → ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (hc : 0 ≤ C)
    (hb : |β| ≤ 1) (hj : ∀ i, |J i - t*sensitivity p 1 0 i| ≤ C*t^2)
    (hk : ∀ i, |K i - t*sensitivity p 0 β i| ≤ C*t^2) :
    |(J 2*K 3 - J 3*K 2) - β*t^2/4| ≤ (C+2*C^2)*t^3 := by
  have ht' := ht.1
  have hj₂ : |J 2 - t/2| ≤ C*t^2 := by simpa [sensitivity] using hj 2
  have hj₃ : |J 3| ≤ C*t^2 := by simpa [sensitivity] using hj 3
  have hk₂ : |K 2| ≤ C*t^2 := by simpa [sensitivity] using hk 2
  have hk₃ : |K 3 - t*β/2| ≤ C*t^2 := by simpa [sensitivity,←mul_div_assoc] using hk 3
  have hK : |K 3| ≤ C*t^2 + t/2 := by
    have hy := (abs_le.mp (abs_abs_sub_abs_le_abs_sub (K 3) (t*β/2) |>.trans hk₃)).2
    rw [abs_div,abs_mul,abs_of_pos ht',abs_of_pos (by norm_num : (0:ℝ) < 2)] at hy
    linarith [mul_le_of_le_one_right ht'.le hb]
  have he : J 2*K 3 - J 3*K 2 - β*t^2/4 =
      (J 2-t/2)*K 3 + t/2*(K 3-t*β/2) - J 3*K 2 := by ring
  rw [he]
  refine (abs_sub ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (show 0 < t/2 by positivity)]
  have he' := mul_le_mul hj₂ hK (abs_nonneg _) (by positivity)
  have he'' := mul_le_mul_of_nonneg_left hk₃ (show 0 ≤ t/2 by positivity)
  have he''' := mul_le_mul hj₃ hk₂ (abs_nonneg _) (by positivity)
  linarith [mul_le_of_le_one_right (show 0 ≤ C^2*t^3 by positivity) ht.2]

theorem determinant_sign {z : ℝ} (ht : 0 < t) (h : |z-β*t^2/4| ≤ (C+2*C^2)*t^3)
    (hw : 4*(C+2*C^2)*t < |β|) : 0 < β*z := by
  have hg := mul_lt_mul_of_pos_right hw (show 0 < t^2 by positivity)
  rw [abs_le] at h
  rcases le_total 0 β with hb|hb
  · rw [abs_of_nonneg hb] at hg
    have hh : 0 ≤ (C+2*C^2)*t^3 := (abs_nonneg _).trans (abs_le.mpr h)
    apply mul_pos
    · exact pos_of_mul_pos_left (show 0 < β*t^2 by linarith) (sq_nonneg _)
    linarith
  rw [abs_of_nonpos hb] at hg
  have hh : 0 ≤ (C+2*C^2)*t^3 := (abs_nonneg _).trans (abs_le.mpr h)
  apply mul_pos_of_neg_of_neg
  · exact neg_of_mul_neg_left (show β*t^2 < 0 by linarith) (sq_nonneg _)
  linarith

theorem independent {J K : Fin 4 → ℝ} (h : J 2*K 3 - J 3*K 2 ≠ 0)
    {a b : ℝ} (he : ∀ i, a*J i+b*K i = 0) : a = 0 ∧ b = 0 := by
  constructor
  · apply (mul_eq_zero.mp (show a*(J 2*K 3 - J 3*K 2) = 0 by
      linear_combination K 3 * he 2 - K 2 * he 3)).resolve_right h
  apply (mul_eq_zero.mp (show b*(J 2*K 3 - J 3*K 2) = 0 by
    linear_combination J 2 * he 3 - J 3 * he 2)).resolve_right h

end RenewableSelfRevision.Latches
