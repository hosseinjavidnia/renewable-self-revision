import RenewableSelfRevision.Kinetic.Markov
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section
namespace RenewableSelfRevision.HistoricalDynamics
open Predictor Filter Topology MeasureTheory
open scoped Classical Matrix Matrix.Norms.Operator

variable {S : Type*} [Fintype S] (G : Matrix S S ℝ)

def dwell (T : ℝ) := ∫ t in (0:ℝ)..T, flow G t
def moment (T : ℝ) := ∫ t in (0:ℝ)..T, t • flow G t

theorem dwellId (T : ℝ) : -G * dwell G T = 1 - flow G T := by
  have hc : Continuous (flow G) := continuous_iff_continuousAt.mpr
    (fun t => (backward G t).continuousAt)
  have he := ((ContinuousLinearMap.mul ℝ _ G).intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ := volume) 0 T))
  simp only [ContinuousLinearMap.mul_apply'] at he
  rw [dwell,neg_mul,← he,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => backward G t) ((continuous_const.mul hc).intervalIntegrable 0 T),flow_zero]
  abel

theorem momentId (T : ℝ) : -G * moment G T = dwell G T - T • flow G T := by
  have hc : Continuous (flow G) := continuous_iff_continuousAt.mpr
    (fun t => (backward G t).continuousAt)
  have hd : Continuous (fun t => t • flow G t) := continuous_id.smul hc
  have he := ((ContinuousLinearMap.mul ℝ _ G).intervalIntegral_comp_comm
    (hd.intervalIntegrable (μ := volume) 0 T))
  simp only [ContinuousLinearMap.mul_apply'] at he
  have hf (t : ℝ) : HasDerivAt (fun x => x • flow G x)
      (G * (t • flow G t) + flow G t) t := by
    simpa [mul_smul_comm] using ((hasDerivAt_id' t).smul (backward G t))
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T) (fun t _ => hf t)
    (((continuous_const.mul hd).add hc).intervalIntegrable 0 T)
  rw [intervalIntegral.integral_add ((continuous_const.mul hd).intervalIntegrable 0 T)
    (hc.intervalIntegrable 0 T),zero_smul,sub_zero] at hh
  rw [moment,neg_mul,← he, dwell,← hh]
  abel

theorem regular {T : ℝ} (h : ‖flow G T‖ < 1) : IsUnit (-G).det := by
  have hh := isUnit_one_sub_of_norm_lt_one h
  rw [← dwellId,Matrix.isUnit_iff_isUnit_det,Matrix.det_mul] at hh
  exact isUnit_of_mul_isUnit_left hh

theorem multiples (T : ℝ) (n : ℕ) : flow G (n*T) = flow G T ^ n := by
  induction n with
  | zero => simp [flow_zero]
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,flow_add,ih,pow_succ]

variable [Nonempty S]

theorem phaseLimits {T : ℝ} (hT : 0 < T) (h : ‖flow G T‖ < 1) :
    Tendsto (fun n : ℕ => dwell G (n*T)) atTop (𝓝 (-G)⁻¹) ∧
    Tendsto (fun n : ℕ => moment G (n*T)) atTop (𝓝 ((-G)⁻¹ ^ 2)) := by
  have hz : Tendsto (fun n : ℕ => flow G (n*T)) atTop (𝓝 0) := by
    simp_rw [multiples]
    exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one h
  have hw : Tendsto (fun n : ℕ => (n*T) • flow G (n*T)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n : ℕ => (n * ‖flow G T‖ ^ n) * T)
    · intro n
      rw [norm_smul, Real.norm_eq_abs,abs_of_nonneg (by positivity),multiples,mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_pow_le (flow G T) n) (by positivity)) hT.le
    · simpa using (tendsto_self_mul_const_pow_of_lt_one (norm_nonneg _) h).mul_const T
  have hi := Matrix.nonsing_inv_mul (-G) (regular G h)
  have hd : Tendsto (fun n : ℕ => dwell G (n*T)) atTop (𝓝 (-G)⁻¹) := by
    have hh := (tendsto_const_nhds (x := (-G)⁻¹)).mul
      ((tendsto_const_nhds (x := (1:Matrix S S ℝ))).sub hz)
    simpa only [← dwellId, ← mul_assoc,hi,one_mul,sub_zero,mul_one] using hh
  refine ⟨hd,?_⟩
  have hh := (tendsto_const_nhds (x := (-G)⁻¹)).mul (hd.sub hw)
  simpa only [← momentId,← mul_assoc,hi,one_mul,sub_zero,pow_two] using hh

end RenewableSelfRevision.HistoricalDynamics
