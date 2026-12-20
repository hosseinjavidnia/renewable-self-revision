import RenewableSelfRevision.Stroke.Device

/-! Symmetric edge weight and the end correction. -/
noncomputable section
namespace RenewableSelfRevision.Stroke
open Filter Finset Topology Markov Markov.Law Real Perron Perron.Block
open scoped Classical
variable {B : ℕ} (ρ : Coupling) (s : ℝ) (i : Fin (B+1)) (a : Bool × Bool)

def scale := √(left ρ s * right ρ s)
def ratio := √(left ρ s / right ρ s)

theorem lpos : 0 < left ρ s := by
  unfold left
  have h := mul_le_mul_of_nonneg_right ρ.property.2 (abs_nonneg (sinh s))
  have hl := sinh_lt_cosh s
  have hr := sinh_lt_cosh (-s)
  rw [sinh_neg,cosh_neg] at hr
  have h' := (abs_lt.mpr ⟨neg_lt.mp hr,hl⟩ : |sinh s| < cosh s)
  linarith [mul_le_mul_of_nonneg_left (le_abs_self (sinh s)) ρ.property.1]

theorem lneg : left ρ (-s) = right ρ s := by simp [left,right]
theorem rneg : right ρ (-s) = left ρ s := by simp [left,right,sub_eq_add_neg]
theorem rpos : 0 < right ρ s := lneg ρ s ▸ lpos ρ (-s)
theorem scale_pos : 0 < scale ρ s := sqrt_pos.2 (mul_pos (lpos ρ s) (rpos ρ s))
theorem ratio_pos : 0 < ratio ρ s := sqrt_pos.2 (div_pos (lpos ρ s) (rpos ρ s))

theorem symmetry : scale ρ (-s) = scale ρ s := by simp [scale,lneg,rneg,mul_comm]

theorem left_small (hs : 0 ≤ s) : left ρ s ≤ right ρ s := by
  unfold left right
  linarith [mul_nonneg ρ.property.1 (sinh_nonneg_iff.mpr hs)]

theorem ident1 : right ρ s * ratio ρ s = scale ρ s := by
  have hl := lpos ρ s
  have hr := rpos ρ s
  unfold ratio scale
  rw [sqrt_div hl.le,sqrt_mul hl.le,← mul_div_assoc,div_eq_iff (by positivity),mul_assoc,
    ← sq,sq_sqrt hr.le,mul_comm]

theorem ident2 : scale ρ s * ratio ρ s = left ρ s := by
  have hl := lpos ρ s
  have hr := rpos ρ s
  rw [← ident1,mul_assoc,← sq,ratio,sq_sqrt (div_pos hl hr).le,mul_div_cancel₀ _ hr.ne']

theorem ratio_le (hs : 0 ≤ s) : ratio ρ s ≤ 1 :=
  (mul_le_mul_iff_right₀ (rpos ρ s)).mp (by
    rw [ident1,mul_one]
    exact sqrt_le_iff.mpr ⟨(rpos ρ s).le,by rw [sq]; exact mul_le_mul_of_nonneg_right (left_small ρ s hs) (rpos ρ s).le⟩)

theorem product : (2 * scale ρ s)^2 = 1 + (1-ρ.val^2)*sinh s^2 := by
  rw [mul_pow,scale,sq_sqrt (mul_pos (lpos ρ s) (rpos ρ s)).le,left,right]
  nlinarith only [cosh_sq s]

theorem parity : 0 ≤ 1-ρ.val^2 := by nlinarith [ρ.property.1,ρ.property.2]

theorem scale_ge : 1 ≤ 2*scale ρ s := by
  nlinarith [product ρ s, scale_pos ρ s, mul_nonneg (parity ρ) (sq_nonneg (sinh s))]

end RenewableSelfRevision.Stroke
