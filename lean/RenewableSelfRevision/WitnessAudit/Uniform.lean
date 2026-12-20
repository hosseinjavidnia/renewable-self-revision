import RenewableSelfRevision.WitnessAudit.Fold
import RenewableSelfRevision.WitnessAudit.Clocks
noncomputable section
namespace RenewableSelfRevision.WitnessAudit.Reflection
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal
variable {L ε : ℝ} {v : ℝ≥0}

theorem mass (hL : 0 < L) (hv : 0 < v) (x : ℝ) :
    (∫⁻ y in Icc 0 L, kernel L v x y) = 1 := by
  simpa only [lintegral_const,measure_univ,mul_one] using
    (folded hL hv x (f:=fun _ => 1) measurable_const).symm

theorem uniform (hL : 0 < L) (hv : 0 < v) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in Icc 0 L, ∫⁻ y, f (face hL y) ∂gaussianReal x v) =
      ∫⁻ y in Icc 0 L, f y := by
  simp_rw [fun x => folded hL hv x hf]
  have hh := (measurable hL hv).mul (hf.comp (measurable_snd (α:=ℝ)))
  rw [lintegral_lintegral_swap (f:=fun x y => kernel L v x y * f y) hh.aemeasurable]
  refine lintegral_congr fun y => ?_
  have hp : Measurable (fun x : ℝ => (x,y)) := measurable_id.prodMk measurable_const
  have hd := (measurable hL hv).comp hp
  change Measurable (fun x => kernel L v x y) at hd
  rw [lintegral_mul_const _ hd]
  simpa only [one_mul] using congrArg (fun z => z * f y) (show (∫⁻ x in Icc 0 L, kernel L v x y) = 1 by
    simp_rw [fun x => symmetry L v x y]
    exact mass hL hv y)

theorem conditional_zero (hL : 0 < L) (hv : 0 < v) {f : ℝ → ℝ≥0∞} (hf : Measurable f) (x : ℝ) :
    (∫⁻ y, f (face hL y) ∂gaussianReal x v) = 0 ↔
      (∫⁻ y in Icc 0 L, f y) = 0 := by
  have hp : Measurable (fun y : ℝ => (x,y)) := measurable_const.prodMk measurable_id
  have hd := (measurable hL hv).comp hp
  change Measurable (fun y => kernel L v x y) at hd
  rw [folded hL hv x hf,lintegral_eq_zero_iff (hd.mul hf),lintegral_eq_zero_iff hf]
  constructor
  · intro h
    filter_upwards [h] with y hy
    exact (mul_eq_zero.mp hy).resolve_left (positive hL hv x y).ne'
  intro h
  filter_upwards [h] with y hy
  exact mul_eq_zero_of_right _ hy

theorem mean (he : ε < 1) :
    (∫ y in Icc (0:ℝ) (1-ε), ε+y) / (1-ε) = (1+ε)/2 := by
  have hp := sub_pos.mpr he
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hp.le,
    intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul,integral_id]
  field_simp
  ring

theorem rates (r : ℝ) (he : ε < 1) :
    (∫ y in Icc (0:ℝ) (1-ε), ∑ i : Phase, (change i:ℝ) * (r*(ε+y)) / 6) / (1-ε) =
      r*(1+ε)/6 ∧
    (∫ y in Icc (0:ℝ) (1-ε), ∑ i : Phase, (refill i:ℝ) * (r*(ε+y)) / 6) / (1-ε) =
      r*(1+ε)/6 := by
  simp_rw [fun y => (average (r*(ε+y))).1,fun y => (average (r*(ε+y))).2]
  rw [and_self,integral_div,integral_const_mul,div_right_comm,mul_div_assoc,mean he]
  ring

end RenewableSelfRevision.WitnessAudit.Reflection
