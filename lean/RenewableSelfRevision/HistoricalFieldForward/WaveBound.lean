import RenewableSelfRevision.HistoricalFieldForward.Wave

/-! A linear-growth dominating function for the frozen Fourier slopes. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace Wave
open HistoricalFieldAudit (Mode Path)
open scoped NNReal
variable (m : Mode) (c y ξ : ℝ)

def coeff := |ξ| * m.a * |y+c/m.a| + m.σ^2*ξ^2/2

theorem scalar_bound {t : ℝ} (ht : 0 ≤ t) :
    ‖symbol m c y ξ t‖ ≤ coeff m c y ξ * t ∧ (symbol m c y ξ t).re ≤ 0 := by
  have ha := m.ha
  have he : |exp (-m.a*t)-1| ≤ m.a*t := by
    rw [abs_of_nonpos (sub_nonpos.mpr (exp_le_one_iff.mpr (by nlinarith)))]
    linarith [Real.add_one_le_exp (-m.a*t)]
  have h : variance m t = m.var ⟨t,ht⟩ := by rw [m.var_eq,variance,neg_mul];rfl
  have hv : variance m t ≤ m.σ^2*t := h.trans_le (m.var_upper _)
  have hp : 0 ≤ variance m t := h.symm ▸ NNReal.coe_nonneg _
  unfold symbol
  refine ⟨(norm_sub_le _ _).trans ?_,?_⟩
  · simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,norm_div,
      norm_pow,Complex.norm_ofNat,abs_of_nonneg hp,sq_abs,offset]
    unfold coeff
    rw [add_mul]
    refine add_le_add ?_ ?_
    · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (abs_nonneg _))
        (abs_nonneg ξ)).trans_eq (by ring)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv (sq_nonneg _))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  · rw [← Complex.ofReal_pow,← Complex.ofReal_mul (variance m t),← Complex.ofReal_mul ξ]
    simp
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
    positivity

theorem exp_bound (z : ℂ) (h : z.re ≤ 0) : ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := by
  rcases le_total ‖z‖ 1 with hz|hz
  · exact Complex.norm_exp_sub_one_le hz
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp,norm_one]
  linarith [Real.exp_le_one_iff.mpr h]

variable {ι : Type*} [Fintype ι]
theorem many (a : ι → Mode) (b v p : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (∑ j, symbol (a j) (b j) (v j) (p j) t) - 1‖ ≤
      (2*∑ j, coeff (a j) (b j) (v j) (p j))*t := by
  rw [mul_assoc,Finset.sum_mul]
  refine (exp_bound _ ?_).trans (mul_le_mul_of_nonneg_left
    ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => (scalar_bound _ _ _ _ ht).1)))
    (by norm_num))
  rw [Complex.re_sum]
  exact Finset.sum_nonpos (fun j _ => (scalar_bound _ _ _ _ ht).2)

end Wave

end RenewableSelfRevision.HistoricalFieldForward
