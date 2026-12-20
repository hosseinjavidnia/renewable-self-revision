import RenewableSelfRevision.HistoricalFieldPaths.All

/-! Silent and first-event integrals on bounded signed and complex tests. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

def Test {H : Type*} [MeasurableSpace H] (f : H → ℂ) :=
  Measurable f ∧ ∀ x, ‖f x‖ ≤ 1

namespace Test
variable {H : Type*} [MeasurableSpace H] {f : H → ℂ}

theorem int (hf : Test f) (μ : Measure H) [IsFiniteMeasure μ] : Integrable f μ :=
  (integrable_const 1).mono' hf.1.aestronglyMeasurable (Eventually.of_forall hf.2)

theorem norm (hf : Test f) (μ : Measure H) [IsProbabilityMeasure μ] :
    ‖∫ x, f x ∂μ‖ ≤ 1 := by
  simpa using norm_integral_le_of_norm_le_const (μ:=μ) (Eventually.of_forall hf.2)

theorem apply {D : Type*} [MeasurableSpace D] (hf : Test f) (K : Kernel D H)
    [IsMarkovKernel K] : Test (fun x => ∫ y, f y ∂K x) :=
  ⟨hf.1.stronglyMeasurable.integral_kernel.measurable,fun _ => hf.norm _⟩

end Test

namespace Hold
variable {H : Type*} [MeasurableSpace H] (L : Interlace H)

theorem silent (T : ℝ) (x : H) :
    L.silent T x = L.W x T • Measure.dirac (L.advance x T) := by
  ext A hA
  have hf : Measurable (A.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator hA
  have he := L.silent_test T x hf
  simpa only [lintegral_indicator hA,lintegral_const,one_mul,Measure.restrict_apply_univ,
    Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ hA] using he

theorem finite_first (T : ℝ) (x : H) : IsFiniteMeasure (L.first T x) :=
  ⟨((le_add_self).trans_eq (L.normalized T x)).trans_lt ENNReal.one_lt_top⟩

theorem silent_test (T : ℝ) (x : H) {f : H → ℂ} (hf : Test f) :
    (∫ y, f y ∂L.silent T x) = L.R x T • f (L.advance x T) := by
  rw [silent,integral_smul_measure,integral_dirac' _ _ hf.1.stronglyMeasurable,
    Interlace.W,ENNReal.toReal_ofReal (show 0 ≤ L.R x T from (exp_pos _).le)]

theorem first_size (x : H) {t : ℝ} (ht : L.now x ≤ t) :
    (L.first t x).real univ ≤ L.B*(t-L.now x) := by
  have hb : 0 ≤ L.B := (L.bound x).1.trans (L.bound x).2
  rw [Measure.real_def]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (L.first_bound le_rfl ht)).trans ?_
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hb (sub_nonneg.mpr ht)))))]
  linarith [Real.add_one_le_exp (-(L.B*(t-L.now x)))]

end Hold

end RenewableSelfRevision.HistoricalFieldForward
