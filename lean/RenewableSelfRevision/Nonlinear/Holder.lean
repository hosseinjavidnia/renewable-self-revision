import RenewableSelfRevision.Nonlinear.Covariance

/-! Exact one-increment comparison by Gaussian translation and Hölder.
All exponential moments are computed before discretization limits. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Set Real MeasureTheory Filter
open scoped NNReal Classical
variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
  (D : (ι → ℝ) →L[ℝ] (κ → ℝ)) (h : ℝ≥0)
  (g : (κ → ℝ) →L[ℝ] ℝ) {p q : ℝ} {f : (κ → ℝ) → ℝ}

theorem tilt_eval :
    (tilt D g h).map (fun w => w h) =
      (law D).map (fun w => w h + (h:ℝ) • drift D g) := by
  have he := congrArg (Measure.map (fun w : C(ℝ≥0,κ → ℝ) => w h)) (tilt_stopped D g h)
  rw [Measure.map_map (eval_measurable _) (stopped_measurable _),
    Measure.map_map (eval_measurable _) ((stopped_measurable _).comp (shift_measurable _))] at he
  simpa only [Function.comp_def,stopped,ContinuousMap.coe_mk,min_self,shift,
    ContinuousMap.add_apply,line] using he

theorem shift_eval (hf : Measurable f) :
    (∫ w, f (w h + (h:ℝ) • drift D g) ∂law D) =
    (∫ w, exp (g (w h)) * f (w h) ∂law D) / exp ((h:ℝ)*(energy D g:ℝ)/2) := by
  rw [← integral_map ((eval_measurable h).add measurable_const).aemeasurable hf.aestronglyMeasurable,
    ← tilt_eval,integral_map (eval_measurable h).aemeasurable hf.aestronglyMeasurable,
    tilt,integral_tilted,weight_moment,← integral_div]
  simp only [smul_eq_mul,div_mul_eq_mul_div]

omit [DecidableEq ι] in
theorem exp_mem (hp : 0 < p) :
    MemLp (fun w => exp (g (w h))) (ENNReal.ofReal p) (law D) := by
  rw [← integrable_norm_rpow_iff (weight_integrable D g h).aestronglyMeasurable
    (by positivity) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hp.le]
  have he (w : C(ℝ≥0,κ → ℝ)) :
      ‖exp (g (w h))‖^p = exp ((p • g) (w h)) := by
    rw [Real.norm_of_nonneg (exp_pos _).le,← Real.exp_mul,ContinuousLinearMap.smul_apply,
      smul_eq_mul,mul_comm]
  simp_rw [he]
  exact weight_integrable D _ _

theorem exp_moment (p : ℝ) :
    (∫ w, exp (g (w h))^p ∂law D) = exp ((h:ℝ)*(energy D g:ℝ)*p^2/2) := by
  have he (w : C(ℝ≥0,κ → ℝ)) : exp (g (w h))^p = exp ((p • g) (w h)) := by
    rw [← Real.exp_mul,ContinuousLinearMap.smul_apply,smul_eq_mul,mul_comm]
  simp_rw [he]
  rw [weight_moment,energy_drift,energy_drift,drift_eval,drift_eval]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
  congr 1
  simp_rw [show ∀ x : ℝ, p*x*(p*x) = x*x*p^2 from fun x => by ring]
  rw [← Finset.sum_mul]
  ring

theorem holder_eval (hpq : p.HolderConjugate q) (hf : Measurable f)
    (hu : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    (∫ w, f (w h + (h:ℝ) • drift D g) ∂law D) ≤
      exp ((p-1)*(h:ℝ)*(energy D g:ℝ)/2) * (∫ w, (f (w h))^q ∂law D)^(1/q) := by
  have hp := one_pos.trans (Real.holderConjugate_iff.mp hpq).1
  have hm : MemLp (fun w => f (w h)) (ENNReal.ofReal q) (law D) :=
    MemLp.of_bound (hf.comp (eval_measurable h)).aestronglyMeasurable 1
      (Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (hu _).1]; exact (hu _).2)
  have he := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun w => (exp_pos _).le) (Eventually.of_forall fun w => (hu _).1)
    (exp_mem D h g hp) hm
  rw [shift_eval D h g hf]
  refine (div_le_div_of_nonneg_right he (exp_pos _).le).trans_eq ?_
  rw [exp_moment,← Real.exp_mul,mul_div_right_comm,← Real.exp_sub]
  congr 2
  field_simp

end RenewableSelfRevision.Nonlinear
