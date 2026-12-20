import RenewableSelfRevision.HistoricalFieldClosure.Translate

/-! Average over the exogenous continuous driver only, with the jump weights retained. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
namespace Switch
variable {D E : Type*} [MeasurableSpace D] [MeasurableSpace E] (S : Switch D E)

def conditional (t : ℝ) : Kernel (D × E) E :=
  ((S.run.total t).map Prod.snd).comap (fun z => ((0,z.1),z.2))
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

def P (μ : Measure D) (t : ℝ) : Kernel E E :=
  S.conditional t ∘ₖ (Kernel.const E μ ×ₖ Kernel.id)

theorem conditional_test (t : ℝ) (w : D) (x : E) {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂S.conditional t (w,x)) = ∫⁻ z, f z.2 ∂S.run.total t ((0,w),x) := by
  rw [conditional,Kernel.lintegral_comap,Kernel.lintegral_map _ measurable_snd _ hf]

theorem P_test (μ : Measure D) [IsProbabilityMeasure μ] (t : ℝ) (x : E)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂S.P μ t x) = ∫⁻ w, ∫⁻ y, f y ∂S.conditional t (w,x) ∂μ := by
  have hm : Measurable (fun z => ∫⁻ y, f y ∂S.conditional t z) := hf.lintegral_kernel
  rw [P,Kernel.lintegral_comp _ _ _ hf,Kernel.lintegral_prod _ _ _ hm,
    Kernel.id_apply,Kernel.const_apply]
  exact lintegral_congr_ae (Eventually.of_forall fun w =>
    lintegral_dirac' x (hm.comp (measurable_const.prodMk measurable_id)))

instance prob_P (μ : Measure D) [IsProbabilityMeasure μ] (t : ℝ) :
    IsMarkovKernel (S.P μ t) := by
  constructor
  intro x
  constructor
  have h := S.P_test μ t x (measurable_const (a:=(1:ℝ≥0∞)))
  simp_rw [S.conditional_test _ _ _ measurable_const] at h
  simpa using h

theorem conditional_splice {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (u w v : D) (x : E)
    (past : S.Coincide u w 0 0 s) (future : S.Coincide u v s 0 t)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂S.conditional (t+s) (u,x)) =
      ∫⁻ y, ∫⁻ z, f z ∂S.conditional t (v,y) ∂S.conditional s (w,x) := by
  have hg : Measurable (fun y => ∫⁻ z, f z ∂S.conditional t (v,y)) :=
    hf.lintegral_kernel.comp (measurable_const.prodMk measurable_id)
  have he (y : E) : (∫⁻ z, f z.2 ∂S.run.total (t+s) ((s,u),y)) =
      ∫⁻ z, f z ∂S.conditional t (v,y) := by
    rw [S.conditional_test _ _ _ hf]
    simpa only [zero_add] using S.translate future le_rfl ht y (hf.comp measurable_snd)
      (hf.comp measurable_snd) (fun _ => rfl)
  rw [S.conditional_test _ _ _ hf,S.conditional_test _ _ _ hg,
    S.run.cut (x:=((0,u),x)) hs (show s ≤ t+s by linarith),
    Kernel.lintegral_comp _ _ _ (show Measurable (fun z : Lift D E => f z.2)
      from hf.comp measurable_snd)]
  have he' := S.translate past le_rfl hs x
    ((hf.comp measurable_snd).lintegral_kernel (κ:=S.run.total (t+s)))
    (hg.comp measurable_snd) (fun y => by simpa only [add_zero] using he y)
  simpa only [add_zero] using he'

theorem P_zero_test (μ : Measure D) [IsProbabilityMeasure μ] (x : E)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂S.P μ 0 x) = f x := by
  rw [S.P_test _ _ _ hf]
  have h (w : D) : (∫⁻ y, f y ∂S.conditional 0 (w,x)) = f x := by
    have e₀ : S.run.total 0 ((0,w),x) = Measure.dirac ((0,w),x) := S.run.total_start ((0,w),x)
    rw [S.conditional_test _ _ _ hf,e₀]
    exact lintegral_dirac' _ (show Measurable (fun z : Lift D E => f z.2)
      from hf.comp measurable_snd)
  simp_rw [h]
  simp

theorem averaged_zero (μ : Measure D) [IsProbabilityMeasure μ] (x : E) :
    S.P μ 0 x = Measure.dirac x := by
  ext A hA
  have hf : Measurable (A.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator hA
  have e := (S.P_zero_test μ x hf).trans (lintegral_dirac' x hf).symm
  simpa only [lintegral_indicator hA,lintegral_const,one_mul,
    Measure.restrict_apply_univ] using e

instance prob_conditional (t : ℝ) : IsMarkovKernel (S.conditional t) := by
  constructor
  rintro ⟨w,x⟩
  constructor
  simpa using S.conditional_test t w x (measurable_const (a:=(1:ℝ≥0∞)))

end Switch
end RenewableSelfRevision.HistoricalFieldClosure
