import RenewableSelfRevision.HistoricalFieldForward.Instant

/-! Lifting the two material marks to a complex-valued test. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

namespace Jump
variable {E D : Type*} [MeasurableSpace E] [MeasurableSpace D]
    (M : Marks E)

theorem split (x : E) : M.mark x =
    ENNReal.ofReal (M.ratio x) • Measure.dirac (M.progress x) +
    ENNReal.ofReal (1-M.ratio x) • Measure.dirac (M.death x) := by
  ext A hA
  have hf : Measurable (A.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator hA
  have he := M.mark_test x hf
  simpa only [lintegral_indicator hA,lintegral_const,one_mul,Measure.restrict_apply_univ,
    Measure.add_apply,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ hA] using he

theorem mark (x : E) {f : E → ℂ} (hf : Measurable f) :
    M.rate x • (∫ y, f y ∂M.mark x) =
      M.h x • f (M.progress x) + M.d x • f (M.death x) := by
  have he : M.rate x * (1-M.ratio x) = M.d x := by
    rw [mul_sub,mul_one,M.rate_ratio,Marks.rate,add_sub_cancel_left]
  have hi (y : E) (c : ℝ) : Integrable f (ENNReal.ofReal c • Measure.dirac y) :=
    (integrable_dirac' hf.stronglyMeasurable enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [split,integral_add_measure (hi _ _) (hi _ _),integral_smul_measure,integral_smul_measure,
    integral_dirac' _ _ hf.stronglyMeasurable,integral_dirac' _ _ hf.stronglyMeasurable,
    ENNReal.toReal_ofReal (M.ratio_bounds x).1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (M.ratio_bounds x).2),
    smul_add,smul_smul,smul_smul,M.rate_ratio,he]

theorem lift (S : Switch D E) (x : Lift D E) {f : Lift D E → ℂ} (hf : Measurable f) :
    (∫ y, f y ∂S.run.mark x) = ∫ y, f (x.1,y) ∂S.jump x.2 := by
  change (∫ y, f y ∂(Kernel.id ∥ₖ S.jump) x) = _
  rw [Kernel.parallelComp_apply,Kernel.id_apply,Measure.dirac_prod]
  exact integral_map (show Measurable (Prod.mk x.1 : E → Lift D E)
    from measurable_const.prodMk measurable_id).aemeasurable hf.aestronglyMeasurable

end Jump

end RenewableSelfRevision.HistoricalFieldForward
