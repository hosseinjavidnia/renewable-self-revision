import RenewableSelfRevision.HistoricalFieldPaths.Physical

/-! Sufficient conditions for the transition law to depend only on an
observed state p. No injectivity of the modal basis is required. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldPaths
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace Fibers
variable {D E V : Type*} [MeasurableSpace D] [MeasurableSpace E]
    (S : Switch D E) (p : E → V)

structure Respects : Prop where
  rate : ∀ x y, p x = p y → S.rate x = S.rate y
  move : ∀ x y, p x = p y → ∀ w s t, s ≤ t → p (S.move w s t x) = p (S.move w s t y)
  jump : ∀ x y, p x = p y → ∀ f : E → ℝ≥0∞, Measurable f →
    (∀ a b, p a = p b → f a = f b) →
      (∫⁻ v, f v ∂S.jump x) = ∫⁻ v, f v ∂S.jump y

variable (h : Respects S p)
include h

theorem residual (x y : E) (he : p x = p y) (w : D) (s t : ℝ) :
    S.run.R ((s,w),x) t = S.run.R ((s,w),y) t := by
  unfold Interlace.R
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact h.rate _ _ (h.move x y he w s u hu.1.le)

theorem first (x y : E) (he : p x = p y) (w : D) (s t : ℝ)
    {f : Lift D E → ℝ≥0∞} (hf : Measurable f)
    (hi : ∀ u, s < u → u ≤ t → ∀ a b, p a = p b → f ((u,w),a) = f ((u,w),b)) :
    (∫⁻ z, f z ∂S.run.first t ((s,w),x)) = ∫⁻ z, f z ∂S.run.first t ((s,w),y) := by
  rw [Interlace.first_test _ _ _ hf,Interlace.first_test _ _ _ hf]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hm := h.move x y he w s u hu.1.le
  have hr : S.run.intensity ((s,w),x) u = S.run.intensity ((s,w),y) u := h.rate _ _ hm
  rw [Interlace.p,Interlace.p,residual S p h x y he,hr]
  refine congrArg (_ * ·) ?_
  refine Eq.trans (S.mark_test w u (S.move w s u x) hf) ?_
  refine Eq.trans ?_ (S.mark_test w u (S.move w s u y) hf).symm
  exact h.jump _ _ hm _ (hf.comp (measurable_const.prodMk measurable_id)) (hi u hu.1 hu.2)

variable [MeasurableSpace V]

theorem sector (hp : Measurable p) (x y : E) (he : p x = p y) (w : D)
    {s t : ℝ} (ht : s ≤ t) {f : V → ℝ≥0∞} (hf : Measurable f) (n : ℕ) :
    (∫⁻ z, f (p z.2) ∂S.run.sector t n ((s,w),x)) =
      ∫⁻ z, f (p z.2) ∂S.run.sector t n ((s,w),y) := by
  have hm : Measurable (fun z : Lift D E => f (p z.2)) := (hf.comp hp).comp measurable_snd
  induction n generalizing s x y with
  | zero =>
    simp only [Interlace.sector,Interlace.iter,Kernel.comp_id]
    rw [Interlace.silent_test _ _ _ hm,Interlace.silent_test _ _ _ hm,
      Interlace.W,Interlace.W,residual S p h x y he]
    exact congrArg (_ * ·) (congrArg f (h.move _ _ he w s t ht))
  | succ n ih =>
    rw [Interlace.sector_succ,Kernel.lintegral_comp _ _ _ hm,Kernel.lintegral_comp _ _ _ hm]
    exact first S p h x y he w s t hm.lintegral_kernel fun _ _ hu a b e => ih a b e hu

theorem test (hp : Measurable p) (x y : E) (he : p x = p y) (μ : Measure D)
    [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 ≤ t) {f : V → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f (p z) ∂S.P μ t x) = ∫⁻ z, f (p z) ∂S.P μ t y := by
  have hm : Measurable (fun z => f (p z)) := hf.comp hp
  rw [Switch.P_test _ _ _ _ hm,Switch.P_test _ _ _ _ hm]
  refine lintegral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only
  rw [Switch.conditional_test _ _ _ _ hm,Switch.conditional_test _ _ _ _ hm,
    Interlace.total,Kernel.sum_apply,Kernel.sum_apply,lintegral_sum_measure,lintegral_sum_measure]
  exact tsum_congr fun n => sector S p h hp x y he w ht hf n

theorem project (hp : Measurable p) (x y : E) (he : p x = p y)
    (μ : Measure D) [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 ≤ t) :
    (S.P μ t x).map p = (S.P μ t y).map p := by
  ext A hA
  have hf : Measurable (A.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator hA
  have e := test S p h hp x y he μ ht hf
  rw [← lintegral_map hf hp,← lintegral_map hf hp] at e
  simpa only [lintegral_indicator hA,lintegral_const,one_mul,Measure.restrict_apply_univ] using e

end Fibers

end RenewableSelfRevision.HistoricalFieldPaths
