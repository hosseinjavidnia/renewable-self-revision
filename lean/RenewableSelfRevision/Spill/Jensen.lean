import RenewableSelfRevision.Spill.Shift
noncomputable section
namespace RenewableSelfRevision.Spill
open Set MeasureTheory Filter Topology Real

theorem tangent {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → ℝ) (hf : Integrable f μ) (he : Integrable (fun x => exp (f x)) μ)
    (h₀ : 0 < μ.real univ) (h₁ : 0 < ∫ x, exp (f x) ∂μ) :
    (∫ x, f x ∂μ)/μ.real univ ≤ log (∫ x, exp (f x) ∂μ) - log (μ.real univ) := by
  let c := log (∫ x, exp (f x) ∂μ) - log (μ.real univ)
  have hc : exp c = (∫ x, exp (f x) ∂μ)/μ.real univ := by rw [exp_sub,exp_log h₁,exp_log h₀]
  have hi := integral_mono ((hf.sub (integrable_const c)).add (integrable_const (1:ℝ)))
    (he.div_const (exp c)) (fun x => show f x - c + 1 ≤ exp (f x)/exp c by
      rw [←exp_sub];exact add_one_le_exp _)
  simp only [Pi.add_apply,Pi.sub_apply] at hi
  rw [integral_add (show Integrable (fun x => f x-c) μ from hf.sub (integrable_const c)) (integrable_const (1:ℝ)),
    integral_sub hf (integrable_const c),integral_const,integral_const,
    integral_div,hc,div_div_eq_mul_div,mul_div_cancel_left₀ _ h₁.ne'] at hi
  change _ ≤ c
  rw [div_le_iff₀ h₀]
  simp only [smul_eq_mul] at hi
  linarith

theorem two_sided {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ)
    (hf : Measurable f) (hp : Integrable (fun x => exp (f x)) μ)
    (hn : Integrable (fun x => exp (-f x)) μ) : Integrable f μ := by
  refine (hp.add hn).mono' hf.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  exact abs_le.mpr ⟨by linarith [add_one_le_exp (-f x),exp_pos (f x)],
    by linarith [add_one_le_exp (f x),exp_pos (-f x)]⟩

end RenewableSelfRevision.Spill
