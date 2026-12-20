import RenewableSelfRevision.HistoricalFieldForward.Later
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

namespace Identify
variable {D E F : Type*} [MeasurableSpace D] [MeasurableSpace E] [MeasurableSpace F]
    (S : Switch D E) (V : Switch D F) (e : E → F)

structure Shares : Prop where
  meas : Measurable e
  motion : ∀ w s t x, V.move w s t (e x) = e (S.move w s t x)
  rate : ∀ x, V.rate (e x) = S.rate x
  mark : ∀ x {f : F → ℝ≥0∞}, Measurable f →
    (∫⁻ y, f y ∂V.jump (e x)) = ∫⁻ y, f (e y) ∂S.jump x

variable (h : Shares S V e)
include h

theorem sector {f : Lift D F → ℝ≥0∞} (hf : Measurable f) (t : ℝ)
    (w : D) (n : ℕ) (s : ℝ) (x : E) :
    (∫⁻ y, f y ∂V.run.sector t n ((s,w),e x)) =
    ∫⁻ y, f (y.1,e y.2) ∂S.run.sector t n ((s,w),x) := by
  let g (y : Lift D E) := f (y.1,e y.2)
  have hg : Measurable g := hf.comp (measurable_fst.prodMk (h.meas.comp measurable_snd))
  have hr (x : E) (s u) : V.run.intensity ((s,w),e x) u = S.run.intensity ((s,w),x) u := by
    change V.rate (V.move w s u (e x)) = _
    rw [h.motion,h.rate];rfl
  have hw (x : E) (s u) : V.run.R ((s,w),e x) u = S.run.R ((s,w),x) u := by
    simp_rw [Interlace.R,hr];rfl
  induction n generalizing s x with
  | zero =>
    simp only [Interlace.sector,Interlace.iter,Kernel.comp_id]
    rw [V.run.silent_test _ _ hf,S.run.silent_test _ _ hg,Interlace.W,Interlace.W,hw]
    change _ * f ((t,w),V.move w s t (e x)) = _
    rw [h.motion];rfl
  | succ n ih =>
    rw [V.run.sector_succ,S.run.sector_succ,Kernel.lintegral_comp _ _ _ hf,
      Kernel.lintegral_comp _ _ _ hg,V.run.first_test _ _ hf.lintegral_kernel,
      S.run.first_test _ _ hg.lintegral_kernel]
    refine lintegral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [Interlace.p,Interlace.p,hw,hr]
    congr 1
    let a (z : Lift D F) := ∫⁻ y, f y ∂V.run.sector t n z
    let b (z : Lift D E) := ∫⁻ y, g y ∂S.run.sector t n z
    have ha : Measurable a := hf.lintegral_kernel
    have hb : Measurable b := hg.lintegral_kernel
    change (∫⁻ z, a z ∂V.run.mark ((u,w),V.move w s u (e x))) =
      ∫⁻ z, b z ∂S.run.mark ((u,w),S.move w s u x)
    rw [h.motion,V.mark_test _ _ _ ha,S.mark_test _ _ _ hb,
      h.mark _ (f:=fun y => a ((u,w),y)) (ha.comp (measurable_const.prodMk measurable_id))]
    exact lintegral_congr_ae (Eventually.of_forall fun y => ih u y)

theorem physical (μ : Measure D) [IsProbabilityMeasure μ] {f : F → ℝ≥0∞}
    (hf : Measurable f) (t : ℝ) (x : E) :
    (∫⁻ y, f y ∂V.P μ t (e x)) = ∫⁻ y, f (e y) ∂S.P μ t x := by
  have hg : Measurable (fun y => f (e y)) := hf.comp h.meas
  rw [V.P_test _ _ _ hf,S.P_test _ _ _ hg]
  refine lintegral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only
  rw [V.conditional_test _ _ _ hf,S.conditional_test _ _ _ hg,
    Interlace.total,Interlace.total,Kernel.sum_apply,Kernel.sum_apply,
    lintegral_sum_measure,lintegral_sum_measure]
  exact tsum_congr fun n => sector S V e h (hf.comp measurable_snd) t w n 0 x

end Identify

end RenewableSelfRevision.HistoricalFieldForward
