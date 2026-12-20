import RenewableSelfRevision.Verified.Modes.Integral
/-! Passage to the Gaussian law, with the energy computed before taking limits. -/
noncomputable section
namespace RenewableSelfRevision.Modes
open HistoricalFieldClosure HistoricalFieldAudit MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal NNReal
set_option maxHeartbeats 600000

open Noise

theorem scalar_step (v : ℝ≥0) : Wiener.stepLaw scalar v = gaussianReal 0 v :=
  (measurePreserving_eval (fun _ : Unit => gaussianReal 0 v) ()).map_eq

theorem X_law {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) {s t : ℝ≥0} (h : s ≤ t) (v : ℝ≥0)
    (hv : (∫ x in (s:ℝ)..(t:ℝ), f x ^ 2) = v) :
    MeasurePreserving (X f g s t) BM (Wiener.stepLaw scalar v) := by
  have hm := X_meas hd hg h
  refine ⟨hm,Measure.ext_of_charFun ?_⟩
  funext u
  let ψ := fun x : ℝ => Complex.exp (u * (x:ℂ) * Complex.I)
  let χ := fun a : ℝ => Complex.exp (-(a:ℂ) * (u:ℂ)^2 / 2)
  have hc : Continuous ψ := by unfold ψ; fun_prop
  have ha : Continuous χ := by unfold χ; fun_prop
  have hl : Tendsto (fun n => ∫ w, ψ (approx f s t n w) ∂BM) atTop
      (𝓝 (∫ w, ψ (X f g s t w) ∂BM)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hc.measurable.comp (approx_meas f s t n)).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun w => ?_)
      (Eventually.of_forall fun w => (hc.tendsto _).comp (approx_limit hd hg h w))
    unfold ψ
    rw [← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]
  have hv' := testVar_limit hd hg h
  rw [hv] at hv'
  have hu : (∫ w, ψ (X f g s t w) ∂BM) = χ v := by
    refine tendsto_nhds_unique hl (((ha.tendsto _).comp hv').congr'
      (Eventually.of_forall fun n => ?_))
    exact (Wiener.partition_char scalar (grid_mono s t n) n (test f s t n) u).symm
  rw [charFun_apply_real,integral_map hm.aemeasurable hc.measurable.aestronglyMeasurable,
    scalar_step,charFun_gaussianReal]
  change (∫ w, ψ (X f g s t w) ∂BM) = _
  rw [hu]
  unfold χ
  push_cast
  congr 1
  ring

end RenewableSelfRevision.Modes

