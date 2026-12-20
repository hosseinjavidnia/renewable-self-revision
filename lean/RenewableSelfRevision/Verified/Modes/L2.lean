import RenewableSelfRevision.Verified.Modes.General

/-! Identification in mean square on all vanishing deterministic meshes. -/
noncomputable section
namespace RenewableSelfRevision.Modes
open HistoricalFieldClosure HistoricalFieldAudit MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal NNReal
set_option maxHeartbeats 600000

open Finset
variable {O : Type*} [MeasurableSpace O] {P : Measure O} [IsProbabilityMeasure P]
    {B : O → Path} (m : Mode) {s t : ℝ≥0} (R : Mesh s t)

def leftSums (n : ℕ) (w : Path) :=
  ∑ k ∈ range (R.N n), m.σ * kernel m t (R.p n k) * (w (R.p n (k+1)) - w (R.p n k))

theorem leftSums_eq (n : ℕ) (w : Path) :
    leftSums m R n w = m.c t * R.sum (weight m) n w := by
  rw [leftSums,Mesh.sum,Wiener.testSum,mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [Mesh.weights,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,
    smul_eq_mul,← mul_assoc,weight_kernel,Mesh.real]

theorem path_limit (w : Path) :
    Tendsto (fun n => leftSums m R n w) atTop (𝓝 (integral m s t w)) := by
  simp_rw [leftSums_eq]
  exact tendsto_const_nhds.mul (R.sum_limit (derivative m) (continuous_slope m) w)

theorem mean_square (h : Standard P B) (hst : s ≤ t) :
    Tendsto (fun n => ∫ o, (leftSums m R n (B o)-integral m s t (B o))^2 ∂P)
      atTop (𝓝 0) := by
  let Y (n : ℕ) (o : O) := R.sum (weight m) n (B o)
  let Z (o : O) := delta m s t (B o)
  have hb := (standard_iff _).mp h
  have hn (n) : HasLaw (Y n) (gaussianReal 0 (R.v (weight m) n)) P :=
    (R.law _ n).comp hb.hasLaw
  have hz : HasLaw Z (gaussianReal 0 (m.U t-m.U s)) P := by
    rw [← scalar_step]
    exact ((X_law (derivative m) (continuous_slope m) hst _ (duration m hst)).comp hb).hasLaw
  have hl : Tendsto (fun n => ∫ o, (Y n o-Z o)^2 ∂P) atTop (𝓝 0) := by
    apply square_limit (fun n => (square (hn n)).1) (square hz).1
      (Eventually.of_forall fun o => R.sum_limit (derivative m) (continuous_slope m) (B o))
    simp_rw [fun n => (square (hn n)).2,(square hz).2,← duration m hst]
    exact R.var_limit (derivative m) (continuous_slope m)
  have e (n : ℕ) (o : O) :
      (leftSums m R n (B o)-integral m s t (B o))^2 = (m.c t)^2 * (Y n o-Z o)^2 := by
    rw [leftSums_eq,integral,← mul_sub,mul_pow]
  simp_rw [e,integral_const_mul]
  simpa only [mul_zero] using hl.const_mul (m.c t ^ 2)

theorem mean_square_formula (h : Standard P B) (T : ℝ≥0) (p : Mesh 0 T) :
    Tendsto (fun n => ∫ o, (leftSums m p n (B o)-convolution m (B o) T)^2 ∂P)
      atTop (𝓝 0) := by
  apply (mean_square m p h (zero_le T)).congr'
  refine Eventually.of_forall fun n => integral_congr_ae ?_
  filter_upwards [h.start] with o ho
  rw [identity,ho,mul_zero,mul_zero,sub_zero]

end RenewableSelfRevision.Modes

