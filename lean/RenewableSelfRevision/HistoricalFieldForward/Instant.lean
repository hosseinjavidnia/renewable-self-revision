import RenewableSelfRevision.HistoricalFieldForward.Renew

/-! Disintegration of the first jump at its time and mark on Bochner tests. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace Hold
variable {H : Type*} [MeasurableSpace H] (L : Interlace H)

def times (x : H) (t : ℝ) :=
  (volume.restrict (Ioc (L.now x) t)).withDensity (L.p x)

def given (x : H) := L.mark.comap (L.advance x)
  (L.ha.comp (measurable_const.prodMk measurable_id))

theorem factor (x : H) (t : ℝ) :
    L.first t x = (given L x ∘ₖ Kernel.const Unit (times L x t)) () := by
  ext A hA
  have hf : Measurable (A.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator hA
  have he := L.first_test t x hf
  simp only [lintegral_indicator hA,lintegral_const,one_mul,Measure.restrict_apply_univ] at he
  have hm : Measurable (L.p x) := L.p_meas.comp (f:=fun s : ℝ => (x,s)) (measurable_const.prodMk measurable_id)
  rw [Kernel.comp_apply' _ _ _ hA,Kernel.const_apply,times,
    lintegral_withDensity_eq_lintegral_mul _ hm ((given L x).measurable_coe hA)]
  refine he.trans ?_
  exact lintegral_congr_ae (Eventually.of_forall fun s => by
    simp only [given,Kernel.comap_apply,Pi.mul_apply])

theorem first_integral (x : H) (t : ℝ) {f : H → ℂ} (hf : Integrable f (L.first t x)) :
    (∫ y, f y ∂L.first t x) = ∫ s in Ioc (L.now x) t, (L.R x s * L.intensity x s) •
      ∫ y, f y ∂L.mark (L.advance x s) := by
  have hm : Measurable (L.p x) := L.p_meas.comp (f:=fun s : ℝ => (x,s)) (measurable_const.prodMk measurable_id)
  rw [factor L x t] at hf ⊢
  have hp : ∀ᵐ s ∂volume.restrict (Ioc (L.now x) t), L.p x s < ⊤ :=
    Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  rw [Kernel.integral_comp hf,Kernel.const_apply,times,
    integral_withDensity_eq_integral_toReal_smul hm hp]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only [Interlace.p,given]
  have hp' : 0 ≤ L.R x s * L.intensity x s := mul_nonneg (exp_pos _).le (L.bound _).1
  rw [ENNReal.toReal_ofReal hp',
    Kernel.comap_apply]

end Hold

end RenewableSelfRevision.HistoricalFieldForward
