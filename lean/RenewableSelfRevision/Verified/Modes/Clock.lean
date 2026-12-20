import RenewableSelfRevision.Verified.Modes.Law
/-! Inversion of the exact clock used by HistoricalFieldAudit.Mode. -/
noncomputable section
namespace RenewableSelfRevision.Modes
open HistoricalFieldClosure HistoricalFieldAudit MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal NNReal
set_option maxHeartbeats 600000

variable (m : Mode)

def weight (x : ℝ) := m.σ * exp (m.a * x)
def slope (x : ℝ) := m.a * weight m x

@[fun_prop] theorem continuous_weight : Continuous (weight m) := by unfold weight; fun_prop
@[fun_prop] theorem continuous_slope : Continuous (slope m) := by unfold slope; fun_prop
theorem derivative (x : ℝ) : HasDerivAt (weight m) (slope m x) x := by
  convert (((hasDerivAt_id' x).const_mul m.a).exp.const_mul m.σ) using 1
  unfold slope weight
  ring

def clock (x : ℝ) := m.σ^2 * (exp (2*m.a*x) - 1) / (2*m.a)
theorem speed (x : ℝ) : HasDerivAt (clock m) (weight m x ^ 2) x := by
  convert (((((hasDerivAt_id' x).const_mul (2*m.a)).exp.sub_const 1).const_mul
    (m.σ^2)).div_const (2*m.a)) using 1
  have ha := m.ha
  unfold weight
  rw [mul_pow,← exp_nat_mul]
  push_cast
  rw [← mul_assoc]
  field_simp

theorem duration {s t : ℝ≥0} (h : s ≤ t) :
    (∫ x in (s:ℝ)..(t:ℝ), weight m x ^ 2) = ((m.U t - m.U s : ℝ≥0) : ℝ) := by
  rw [NNReal.coe_sub (m.Umono h)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => speed m x)
    (((continuous_weight m).pow 2).intervalIntegrable _ _)

def scale (u : ℝ≥0) := 1 + 2*m.a*(u:ℝ) / m.σ^2
def inv (u : ℝ≥0) : ℝ≥0 := (log (scale m u) / (2*m.a)).toNNReal

theorem scale_one (u : ℝ≥0) : 1 ≤ scale m u := by
  unfold scale
  have := m.ha
  exact le_add_of_nonneg_right (by positivity)
theorem scale_pos (u : ℝ≥0) : 0 < scale m u := zero_lt_one.trans_le (scale_one m u)
theorem inv_real (u : ℝ≥0) : (inv m u : ℝ) = log (scale m u)/(2*m.a) := by
  have ha := m.ha
  exact Real.coe_toNNReal _ (div_nonneg (Real.log_nonneg (scale_one m u)) (by positivity))
@[fun_prop] theorem inv_cont : Continuous (inv m) := by
  have hc : Continuous (scale m) := by unfold scale; fun_prop
  unfold inv
  exact (show Continuous Real.toNNReal by fun_prop).comp ((hc.log (fun u => (scale_pos m u).ne')).div_const (2*m.a))

theorem inv_mono : Monotone (inv m) := by
  intro s t h
  rw [← NNReal.coe_le_coe,inv_real,inv_real]
  have ha := m.ha
  refine div_le_div_of_nonneg_right (Real.log_le_log (scale_pos m s) ?_) (by positivity)
  unfold scale
  gcongr

@[simp] theorem clock_inv (u : ℝ≥0) : m.U (inv m u) = u := by
  apply NNReal.eq
  change clock m ↑(inv m u) = _
  unfold clock
  rw [inv_real,mul_div_cancel₀ _ (show (2:ℝ)*m.a ≠ 0 from
    mul_ne_zero (by norm_num) m.ha.ne'),exp_log (scale_pos m u)]
  unfold scale
  have ha := m.ha
  have hs := m.hs
  field_simp
  ring

@[simp] theorem inv_clock (s : ℝ≥0) : inv m (m.U s) = s := by
  have ha := m.ha
  have hs := m.hs
  have e : scale m (m.U s) = exp (2*m.a*s) := by
    change 1 + 2*m.a*clock m s / m.σ^2 = _
    unfold clock
    field_simp
    ring
  apply NNReal.eq
  rw [inv_real,e,log_exp]
  field_simp

@[simp] theorem clock_zero : m.U 0 = 0 := by ext; simp [Mode.U]
@[simp] theorem inv_zero : inv m 0 = 0 := by simp [inv,scale]

end RenewableSelfRevision.Modes

