import RenewableSelfRevision.Verified.Modes.L2
/-! The continuous convolution solves the additive-noise integral equation.
The argument uses the fundamental theorem of calculus only on ordinary
time integrals of continuous functions. -/
noncomputable section
namespace RenewableSelfRevision.Modes
open HistoricalFieldClosure HistoricalFieldAudit MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal NNReal
set_option maxHeartbeats 600000

variable (m : Mode) (w : Path)

def memory (t : ℝ) :=
  exp (-m.a*t) * ∫ u in (0:ℝ)..t, weight m u * w u.toNNReal
def response (t : ℝ) :=
  m.σ * w t.toNNReal - m.a * memory m w t

theorem response_eq (t : ℝ≥0) : response m w t = convolution m w t := by
  have e : memory m w t = m.σ * (∫ u in (0:ℝ)..(t:ℝ), kernel m t u * w u.toNNReal) := by
    rw [memory,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    exact (mul_assoc _ _ _).symm.trans ((congrArg (· * w x.toNNReal)
      (weight_kernel m t x)).trans (mul_assoc _ _ _))
  rw [response,Real.toNNReal_coe,e,convolution]
  ring

theorem memory_diff (t : ℝ) : HasDerivAt (memory m w) (response m w t) t := by
  have hc : Continuous (fun x : ℝ => weight m x * w x.toNNReal) := by fun_prop
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable (μ:=volume) 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : exp (-m.a*t) * weight m t = m.σ := by
    rw [weight,mul_left_comm,← exp_add,neg_mul,neg_add_cancel,exp_zero,mul_one]
  convert (((hasDerivAt_id' t).const_mul (-m.a)).exp.mul hd) using 1
  unfold response memory
  linear_combination -(w t.toNNReal) * he

theorem equation (t : ℝ≥0) :
    convolution m w t = m.σ * w t -
      m.a * ∫ u in (0:ℝ)..(t:ℝ), convolution m w u.toNNReal := by
  have hc : Continuous (response m w) := by
    have hm : Continuous (memory m w) :=
      continuous_iff_continuousAt.mpr fun x => (memory_diff m w x).continuousAt
    unfold response
    fun_prop
  have e : (∫ u in (0:ℝ)..(t:ℝ), convolution m w u.toNNReal) = memory m w t := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => memory_diff m w x) (hc.intervalIntegrable 0 t)
    have hz : memory m w 0 = 0 := by simp [memory]
    rw [hz,sub_zero] at h
    refine Eq.trans ?_ h
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le t.coe_nonneg] at hx
    exact (response_eq m w x.toNNReal).symm.trans (congrArg _ (Real.coe_toNNReal _ hx.1))
  rw [e,← response_eq,response,Real.toNNReal_coe]

theorem unique (z : ℝ≥0 → ℝ) (hz : Continuous z)
    (he : ∀ t : ℝ≥0, z t = m.σ * w t - m.a * ∫ u in (0:ℝ)..(t:ℝ), z u.toNNReal) :
    z = convolution m w := by
  let d (u : ℝ) := z u.toNNReal - convolution m w u.toNNReal
  let F (t : ℝ) := ∫ u in (0:ℝ)..t, d u
  have hc : Continuous d := by
    have := conv_cont m w
    unfold d
    fun_prop
  have hd (t) : HasDerivAt F (d t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have h (t : ℝ≥0) : z t - convolution m w t = -m.a * F t := by
    have hc1 : Continuous (fun u : ℝ => z u.toNNReal) := by fun_prop
    have hc2 : Continuous (fun u : ℝ => convolution m w u.toNNReal) :=
      (conv_cont m w).comp (by fun_prop)
    dsimp only [F,d]
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      he t,equation m w t]
    ring
  have h0 (u : ℝ) (hu : 0 ≤ u) : d u = -m.a * F u := by
    simpa only [Real.coe_toNNReal _ hu] using h u.toNNReal
  funext t
  have hg (u : ℝ) (hu : u ∈ Set.uIcc (0:ℝ) t) :
      HasDerivAt (fun r => exp (m.a*r) * F r) 0 u := by
    rw [uIcc_of_le t.coe_nonneg] at hu
    convert (((hasDerivAt_id' u).const_mul m.a).exp.mul (hd u)) using 1
    rw [h0 u hu.1]
    ring
  have hx := intervalIntegral.integral_eq_sub_of_hasDerivAt (f':=fun _ => 0)
    hg (continuous_const.intervalIntegrable _ _)
  have f0 : F 0 = 0 := by simp [F]
  simp only [intervalIntegral.integral_zero,f0,mul_zero,sub_zero] at hx
  have ht := (mul_eq_zero.mp hx.symm).resolve_left (exp_pos _).ne'
  exact sub_eq_zero.mp (by rw [h,ht,mul_zero])

end RenewableSelfRevision.Modes

