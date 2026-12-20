import RenewableSelfRevision.HistoricalFieldClosure.Average

/-! The projected physical kernels have the semigroup law under a measure-preserving
splice of independent driver samples. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
namespace Switch
variable {D E : Type*} [MeasurableSpace D] [MeasurableSpace E] (S : Switch D E)

variable (μ : Measure D) [IsProbabilityMeasure μ]

structure Splice (s : ℝ) where
  combine : D × D → D
  law : MeasurePreserving combine (μ.prod μ) μ
  past : ∀ w v, S.Coincide (combine (w,v)) w 0 0 s
  future : ∀ w v t, S.Coincide (combine (w,v)) v s 0 t

theorem physical_test {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (splice : S.Splice μ s)
    (x : E) {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂S.P μ (t+s) x) = ∫⁻ y, ∫⁻ z, f z ∂S.P μ t y ∂S.P μ s x := by
  let F (u : D) := ∫⁻ y, f y ∂S.conditional (t+s) (u,x)
  have hF : Measurable F := hf.lintegral_kernel.comp (measurable_id.prodMk measurable_const)
  let G (p : D × E) := ∫⁻ z, f z ∂S.conditional t p
  have hG : Measurable G := hf.lintegral_kernel
  have hg : Measurable (fun y => ∫⁻ z, f z ∂S.P μ t y) := hf.lintegral_kernel
  rw [S.P_test μ _ _ hf,S.P_test μ _ _ hg]
  refine Eq.trans (splice.law.lintegral_comp hF).symm ?_
  rw [lintegral_prod (fun p => F (splice.combine p)) (hF.comp splice.law.measurable).aemeasurable]
  refine lintegral_congr_ae (Eventually.of_forall fun w => ?_)
  have he (v : D) : F (splice.combine (w,v)) =
      ∫⁻ y, G (v,y) ∂S.conditional s (w,x) :=
    S.conditional_splice hs ht _ w v x (splice.past w v) (splice.future w v t) hf
  simp_rw [he,S.P_test μ _ _ hf]
  exact lintegral_lintegral_swap hG.aemeasurable

theorem physical {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (splice : S.Splice μ s) :
    S.P μ (t+s) = S.P μ t ∘ₖ S.P μ s := by
  ext x A hA
  have hf : Measurable (A.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator hA
  have e := (S.physical_test μ hs ht splice x hf).trans
    (Kernel.lintegral_comp (S.P μ t) (S.P μ s) x hf).symm
  simpa only [lintegral_indicator hA,lintegral_const,one_mul,
    Measure.restrict_apply_univ] using e

end Switch
end RenewableSelfRevision.HistoricalFieldClosure
