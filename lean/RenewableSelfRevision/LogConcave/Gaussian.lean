import RenewableSelfRevision.LogConcave.Transport
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Gaussian marginalization in arbitrary directions

Integrating one scalar Gaussian along each prescribed direction allows arbitrary
rank deficiency. No density is required on the joint resource and mark space.
-/

namespace RenewableSelfRevision.LogConcave
open Set Filter Topology MeasureTheory ProbabilityTheory

theorem normal_continuous (m : ℝ) : Continuous (gaussianPDFReal m 1) := by
  unfold gaussianPDFReal
  fun_prop

theorem normal_log (m t : ℝ) :
    Real.log (gaussianPDFReal m 1 t) =
      Real.log (Real.sqrt (2 * Real.pi))⁻¹ - (t - m) ^ 2 / 2 := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, mul_one]
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem normal_log_concave (m u v α β : ℝ) (ha : 0 ≤ α) (hb : 0 ≤ β) (hab : α + β = 1) :
    α * Real.log (gaussianPDFReal m 1 u) + β * Real.log (gaussianPDFReal m 1 v) ≤
      Real.log (gaussianPDFReal m 1 (α * u + β * v)) := by
  rw [normal_log, normal_log, normal_log]
  have hsq : 0 ≤ α * β * (u - v) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  rw [show β = 1 - α by linarith] at hsq ⊢
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive bounded continuous functions suited to iterated marginalization. -/
structure Regular (f : E → ℝ) : Prop where
  cont : Continuous f
  pos : ∀ x, 0 < f x
  bound : ∀ x, f x ≤ 1
  concave : ConcaveOn ℝ univ fun x => Real.log (f x)

noncomputable def gaussStep (m : ℝ) (v : E) (f : E → ℝ) (x : E) : ℝ :=
  ∫ t : ℝ, f (x + t • v) ∂gaussianReal m 1

noncomputable def gaussList : List (ℝ × E) → (E → ℝ) → E → ℝ
  | [], f => f
  | (m, v) :: vs, f => gaussStep m v (gaussList vs f)

/-- Scalar integration in the current direction, as an ordinary Lebesgue integral. -/
noncomputable def slice (m : ℝ) (v : E) (f : E → ℝ) (x : E) (t : ℝ) : ℝ :=
  gaussianPDFReal m 1 t * f (x + t • v)

theorem step_integral (m : ℝ) (v : E) (f : E → ℝ) (x : E) :
    gaussStep m v f x = ∫ t, slice m v f x t := by
  exact integral_gaussianReal_eq_integral_smul (v := 1) (f := fun t => f (x + t • v))
    one_ne_zero

namespace Regular

variable {f : E → ℝ}

theorem slice_cont (hf : Regular f) (m : ℝ) (v x : E) :
    Continuous (slice m v f x) :=
  (normal_continuous m).mul (hf.cont.comp (continuous_const.add
    (continuous_id.smul continuous_const)))

theorem slice_pos (hf : Regular f) (m : ℝ) (v x : E) (t : ℝ) :
    0 < slice m v f x t := mul_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) (hf.pos _)

theorem slice_le (hf : Regular f) (m : ℝ) (v x : E) (t : ℝ) :
    slice m v f x t ≤ gaussianPDFReal m 1 t :=
  mul_le_of_le_one_right (gaussianPDFReal_nonneg _ _ _) (hf.bound _)

theorem slice_integrable (hf : Regular f) (m : ℝ) (v x : E) :
    Integrable (slice m v f x) := by
  refine (integrable_gaussianPDFReal m 1).mono' (hf.slice_cont m v x).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (hf.slice_pos _ _ _ _).le]
  exact hf.slice_le m v x t

theorem slice_mix (hf : Regular f) (m : ℝ) (v x y : E) {α β : ℝ}
    (ha : 0 ≤ α) (hb : 0 ≤ β) (hab : α + β = 1) (u w : ℝ) :
    α * Real.log (slice m v f x u) + β * Real.log (slice m v f y w) ≤
      Real.log (slice m v f (α • x + β • y) (α * u + β * w)) := by
  have he : α • x + β • y + (α * u + β * w) • v =
      α • (x + u • v) + β • (y + w • v) := by
    rw [add_smul, smul_add, smul_add, mul_smul, mul_smul, add_add_add_comm]
  have hmix : α * Real.log (f (x + u • v)) + β * Real.log (f (y + w • v)) ≤
      Real.log (f (α • (x + u • v) + β • (y + w • v))) :=
    hf.concave.2 (mem_univ _) (mem_univ _) ha hb hab
  unfold slice
  rw [he, Real.log_mul (gaussianPDFReal_pos _ _ _ one_ne_zero).ne' (hf.pos _).ne',
    Real.log_mul (gaussianPDFReal_pos _ _ _ one_ne_zero).ne' (hf.pos _).ne',
    Real.log_mul (gaussianPDFReal_pos _ _ _ one_ne_zero).ne' (hf.pos _).ne']
  linarith [normal_log_concave m u w α β ha hb hab]


/-- Integrating one independent Gaussian direction preserves positivity, the uniform
bound, continuity and log concavity. The first three properties close the induction. -/
theorem step (hf : Regular f) (m : ℝ) (v : E) : Regular (gaussStep m v f) := by
  constructor
  · rw [continuous_iff_continuousAt]
    intro x
    unfold ContinuousAt gaussStep
    refine tendsto_integral_filter_of_norm_le_const
      (Eventually.of_forall fun y => ?_) ⟨1, Eventually.of_forall fun y => ?_⟩ ?_
    · exact (hf.cont.comp (continuous_const.add
        (continuous_id.smul continuous_const))).aestronglyMeasurable
    · refine ae_of_all _ fun t => ?_
      rw [Real.norm_of_nonneg (hf.pos _).le]
      exact hf.bound _
    · exact ae_of_all _ fun t =>
        (hf.cont.comp (continuous_id.add continuous_const)).tendsto x
  · intro x
    rw [step_integral]
    exact integral_pos (hf.slice_cont m v x) (hf.slice_integrable m v x) (hf.slice_pos m v x)
  · intro x
    rw [step_integral]
    exact (integral_mono (hf.slice_integrable m v x) (integrable_gaussianPDFReal _ _)
      (hf.slice_le m v x)).trans_eq (integral_gaussianPDFReal_eq_one _ one_ne_zero)
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ α β ha hb hab
    simp only [step_integral, smul_eq_mul]
    exact continuous_prekopa ha hb hab (hf.slice_cont _ _ _) (hf.slice_cont _ _ _)
      (hf.slice_cont _ _ _) (hf.slice_integrable _ _ _) (hf.slice_integrable _ _ _)
      (hf.slice_integrable _ _ _) (hf.slice_pos _ _ _) (hf.slice_pos _ _ _)
      (hf.slice_pos _ _ _) (hf.slice_mix m v x y ha hb hab)

theorem list (hf : Regular f) (vs : List (ℝ × E)) : Regular (gaussList vs f) := by
  induction vs with
  | nil => exact hf
  | cons p vs ih => exact ih.step p.1 p.2

end Regular

end RenewableSelfRevision.LogConcave
