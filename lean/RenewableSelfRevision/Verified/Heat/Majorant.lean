import RenewableSelfRevision.Verified.Heat.GaussianJet
noncomputable section
namespace RenewableSelfRevision.Neumann
open HistoricalFieldClosure MeasureTheory ProbabilityTheory Filter Set Topology Real

variable {v M w x : ℝ}

theorem dominate {y a : ℝ} (hv : 0 < v) (hw : v/2 ≤ w) (hu : w ≤ 2*v)
    (hx : |x| ≤ M)
    (ha : |a| ≤ (8*v+5)*exp ((y-x)^2/(4*w))) :
    ‖a/w*kernel w x y‖ ≤ majorant v M y := by
  have hp : 0 < w := by linarith
  let z := (y-x)^2/(4*w)
  have he : -z ≤ M^2/(8*v) + -(1/(16*v))*y^2 := by
    have e : x^2 ≤ M^2 := sq_le_sq.mpr (hx.trans (le_abs_self M))
    have hi : (y-x)^2/(8*v) ≤ z :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    refine (neg_le_neg hi).trans ?_
    field_simp
    nlinarith [sq_nonneg (y-2*x)]
  have he' : exp (-z) ≤ exp (M^2/(8*v)) * exp (-(1/(16*v))*y^2) := by
    rw [← exp_add]
    exact exp_le_exp.mpr he
  have hh : (√(2*π*w))⁻¹ ≤ (√(2*π*(v/2)))⁻¹ :=
    inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hw (by positivity)))
  have heq : -(y-x)^2/(2*w) = -z + -z := by unfold z; ring
  rw [Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos hp,abs_of_nonneg
    (by unfold kernel; positivity : 0 ≤ kernel w x y),kernel,heq,exp_add]
  calc
    _ ≤ (8*v+5)*exp z/(v/2) * ((√(2*π*(v/2)))⁻¹ * (exp (-z) * exp (-z))) :=
      mul_le_mul ((div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hw).trans
        (div_le_div_of_nonneg_right ha (by positivity)))
        (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity) (by positivity)
    _ = (8*v+5)/(v/2)*(√(2*π*(v/2)))⁻¹ * exp (-z) := by
      rw [exp_neg]
      field_simp
    _ ≤ majorant v M y := by
      unfold majorant
      rw [mul_assoc _ (exp (M^2/(8*v)))]
      exact mul_le_mul_of_nonneg_left he' (by positivity)

theorem major_slope (y : ℝ) (hv : 0 < v) (hw : v/2 ≤ w) (hu : w ≤ 2*v)
    (hx : |x| ≤ M) : ‖slope w x y‖ ≤ majorant v M y := by
  have hp : 0 < w := by linarith
  apply dominate hv hw hu hx
  let z := (y-x)^2/(4*w)
  have hz : 0 ≤ z := by unfold z; positivity
  have h1 : (y-x)^2 = 4*w*z := by unfold z; field_simp
  have ha : |y-x| ≤ (y-x)^2+1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ((y-x)+1), sq_nonneg ((y-x)-1)]
  refine ha.trans ?_
  conv_lhs => rw [h1]
  change _ ≤ (8*v+5)*exp z
  refine le_trans ?_
    (mul_le_mul_of_nonneg_left (add_one_le_exp z) (by positivity : 0 ≤ 8*v+5))
  nlinarith [mul_le_mul_of_nonneg_right hu hz]

theorem major_curve (y : ℝ) (hv : 0 < v) (hw : v/2 ≤ w) (hu : w ≤ 2*v)
    (hx : |x| ≤ M) : ‖curve w x y‖ ≤ majorant v M y := by
  have hp : 0 < w := by linarith
  apply dominate hv hw hu hx
  let z := (y-x)^2/(4*w)
  have hz : 0 ≤ z := by unfold z; positivity
  have h1 : (y-x)^2/w = 4*z := by unfold z; ring
  change _ ≤ (8*v+5)*exp z
  rw [h1]
  refine le_trans ?_
    (mul_le_mul_of_nonneg_left (add_one_le_exp z) (by positivity : 0 ≤ 8*v+5))
  rw [abs_le]
  constructor <;> nlinarith

end RenewableSelfRevision.Neumann

