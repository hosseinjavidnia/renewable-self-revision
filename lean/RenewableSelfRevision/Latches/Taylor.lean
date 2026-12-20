import RenewableSelfRevision.Learning.Combined
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace RenewableSelfRevision.Latches
open Filter Set Topology RenewableSelfRevision.Learning

open NormedSpace
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem quadratic (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] :
    ∃ C > (0:ℝ), ∃ r > (0:ℝ), ∀ z : A, ‖z‖ < r →
      ‖exp ℝ z - 1 - z‖ ≤ C * ‖z‖^2 ∧
        ‖fderiv ℝ (exp ℝ) z - 1‖ ≤ C * ‖z‖ := by
  have he : ContDiff ℝ (1+1) (exp ℝ : A → A) :=
    contDiff_iff_contDiffAt.mpr fun x => (exp_analytic x).contDiffAt
  have hd := ((he.fderiv_right (m:=1) le_rfl).differentiable le_rfl) (0:A)
  obtain ⟨C,hC,h⟩ := hd.isBigO_sub.exists_pos
  obtain ⟨r, hr, hw⟩ := Metric.eventually_nhds_iff.mp h.bound
  simp only [dist_zero_right,sub_zero,(hasFDerivAt_exp_zero (𝕂:=ℝ) (𝔸:=A)).fderiv] at hw
  refine ⟨C,hC,r,hr,fun z hz => ⟨?_,hw hz⟩⟩
  let f := fun y : A => exp ℝ y - y
  let g := fun y : A => fderiv ℝ (exp ℝ) y - 1
  have hg (x : A) (_ : x ∈ Metric.closedBall 0 ‖z‖) :
      HasFDerivWithinAt f (g x) (Metric.closedBall 0 ‖z‖) x :=
    (((exp_analytic (𝕂:=ℝ) x).differentiableAt.hasFDerivAt).sub
      (hasFDerivAt_id x)).hasFDerivWithinAt
  have hb (x : A) (hx : x ∈ Metric.closedBall 0 ‖z‖) : ‖g x‖ ≤ C*‖z‖ := by
    rw [Metric.mem_closedBall,dist_zero_right] at hx
    exact (hw (hx.trans_lt hz)).trans (mul_le_mul_of_nonneg_left hx hC.le)
  have h0 := (convex_closedBall (0:A) ‖z‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hg hb (Metric.mem_closedBall_self (norm_nonneg _)) (by simp : z ∈ Metric.closedBall 0 ‖z‖)
  simpa only [f,exp_zero,sub_zero,sq,mul_assoc,sub_right_comm (exp ℝ z) z (1:A)] using h0

theorem uniform (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {M : ℝ} (hM : 0 < M) :
    ∃ C > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (L : A →L[ℝ] ℝ) (Q R : A),
      ‖L‖ ≤ M → ‖Q‖ ≤ M → ‖R‖ ≤ M →
        |response L Q t - L 1 - t*L Q| ≤ C*t^2 ∧
        |responseSlope L Q R t - t*L R| ≤ C*t^2 := by
  obtain ⟨C,hC,r,hr,h⟩ := quadratic A
  refine ⟨C*M^3,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos hr hM))] with t ht ht'
  change 0 < t at ht
  change t < r/M at ht'
  intro L Q R hL hQ hR
  have hz : ‖t • Q‖ ≤ t*M := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left hQ ht.le
  obtain ⟨hu,hv⟩ := h (t • Q) (hz.trans_lt ((lt_div_iff₀ hM).mp ht'))
  constructor
  · have hl := L.le_of_opNorm_le hL (exp ℝ (t • Q)-1-t • Q)
    rw [map_sub,map_sub,map_smul,Real.norm_eq_abs,smul_eq_mul] at hl
    exact hl.trans ((mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hz 2) hC.le)) hM.le).trans_eq (by ring))
  let D := fderiv ℝ (exp ℝ) (t • Q) - 1
  have H := D.le_of_opNorm_le (hv.trans (mul_le_mul_of_nonneg_left hz hC.le)) R
  have hb := L.le_of_opNorm_le hL (D R)
  rw [Real.norm_eq_abs] at hb
  rw [responseSlope,(response_slope ..).deriv,← mul_sub,←map_sub,
    abs_mul,abs_of_pos ht]
  apply le_trans (mul_le_mul_of_nonneg_left hb ht.le)
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (H.trans (mul_le_mul_of_nonneg_left hR (by positivity))) hM.le) ht.le)
  exact le_of_eq (by ring)

end RenewableSelfRevision.Latches
