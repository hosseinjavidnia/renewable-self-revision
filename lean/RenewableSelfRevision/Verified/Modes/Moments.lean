import RenewableSelfRevision.Verified.Modes.Equation

/-! Marginal, covariance and innovation statements for the original Wiener input. -/
noncomputable section
namespace RenewableSelfRevision.Modes
open HistoricalFieldClosure HistoricalFieldAudit MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal NNReal
set_option maxHeartbeats 600000

variable {O : Type*} [MeasurableSpace O] {P : Measure O} [IsProbabilityMeasure P]
    {B : O → Path} (m : Mode)

def values (w : Path) : Path := ⟨convolution m w,conv_cont m w⟩
def changed (w : Path) : Path :=
  ⟨fun t => m.c t * w (m.U t),by fun_prop⟩

@[fun_prop] theorem values_meas : Measurable (values m) :=
  (ContinuousMap.measurable_iff_eval _).mpr (conv_meas m)
@[fun_prop] theorem changed_meas : Measurable (changed m) :=
  (ContinuousMap.measurable_iff_eval _).mpr fun _ =>
    measurable_const.mul (Wiener.eval_measurable _)

theorem one_path (h : Standard P B) :
    P.map (values m ∘ B) = gaussianLimit.map (changed m ∘ raw) := by
  have hb := (driver_law m).comp ((standard_iff _).mp h)
  calc
    _ = P.map (changed m ∘ (driver m ∘ B)) := by
      apply Measure.map_congr
      filter_upwards [h.start] with o ho
      ext t
      have hu := physical m (B o) ho t
      rw [Noise.term,Real.toNNReal_coe] at hu
      exact hu.symm
    _ = _ := by
      rw [← Measure.map_map (changed_meas m) hb.measurable,
        ← Measure.map_map (changed_meas m) raw_measurable,hb.map_eq,raw_law.map_eq]
      rfl

theorem scalar_test (h : Standard P B) (f : Path → ℝ) (hf : Measurable f) :
    P.map (f ∘ (values m ∘ B)) = gaussianLimit.map (f ∘ (changed m ∘ raw)) := by
  rw [← Measure.map_map hf ((values_meas m).comp ((standard_iff _).mp h).measurable),
    ← Measure.map_map hf ((changed_meas m).comp raw_measurable),one_path m h]

theorem marginal (h : Standard P B) (t : ℝ≥0) :
    HasLaw (fun o => convolution m (B o) t) (gaussianReal 0 (m.var t)) P :=
  ⟨((conv_meas m t).comp ((standard_iff _).mp h).measurable).aemeasurable,
    (scalar_test m h _ (Wiener.eval_measurable t)).trans (m.Zlaw t).map_eq⟩

theorem variance_formula (h : Standard P B) (t : ℝ≥0) :
    (∫ o, convolution m (B o) t ∂P) = 0 ∧
    (∫ o, convolution m (B o) t ^ 2 ∂P) =
       m.σ^2 * (1-exp (-(2*m.a*t))) / (2*m.a) := by
  have e := marginal m h t
  exact ⟨e.integral_eq.trans integral_id_gaussianReal,(square e).2.trans (m.var_eq t)⟩

theorem covariance_formula (h : Standard P B) {s t : ℝ≥0} (hst : s ≤ t) :
    cov[fun o => convolution m (B o) s,fun o => convolution m (B o) t;P] =
      m.c (t-s) * (m.var s : ℝ) := by
  let f (u : ℝ≥0) (w : Path) := w u
  have hf (u) : Measurable (f u) := Wiener.eval_measurable _
  have hb : AEMeasurable (values m ∘ B) P := ((values_meas m).comp ((standard_iff _).mp h).measurable).aemeasurable
  have hm : AEMeasurable (changed m ∘ raw) gaussianLimit := ((changed_meas m).comp raw_measurable).aemeasurable
  change cov[f s ∘ (values m ∘ B),f t ∘ (values m ∘ B);P] = _
  rw [← covariance_map (hf s).aestronglyMeasurable (hf t).aestronglyMeasurable hb,
    one_path m h,covariance_map (hf s).aestronglyMeasurable (hf t).aestronglyMeasurable hm]
  change cov[m.c s • brownian (m.U s),m.c t • brownian (m.U t);gaussianLimit] = _
  have e : m.c t = m.c s * m.c (t-s) := by rw [← m.cmul,add_tsub_cancel_of_le hst]
  rw [covariance_smul_left,covariance_smul_right,covariance_brownian,min_eq_left (m.Umono hst),e]
  simp only [Mode.var,Mode.c2,NNReal.coe_mul,NNReal.coe_mk]
  ring

theorem innovation_law (h : Standard P B) (s u : ℝ≥0) :
    HasLaw (fun o => convolution m (B o) (s+u) - m.c u * convolution m (B o) s)
      (gaussianReal 0 (m.var u)) P := by
  let f (w : Path) := w (s+u) - m.c u * w s
  have hf : Measurable f := (Wiener.eval_measurable _).sub
    (measurable_const.mul (Wiener.eval_measurable _))
  exact ⟨(hf.comp ((values_meas m).comp ((standard_iff _).mp h).measurable)).aemeasurable,
    (scalar_test m h f hf).trans (m.innovation s u).map_eq⟩

theorem shift_formula (w : Path) (hw : w 0 = 0) (s u : ℝ≥0) :
    convolution m w (s+u) - m.c u * convolution m w s =
      m.c u * driver m (Wiener.after s w) (m.U u) := by
  have e : m.c s * exp (m.a*s) = 1 := by rw [Mode.c,neg_mul,exp_neg,inv_mul_cancel₀ (exp_pos _).ne']
  have hu := driver_shift m w s u
  rw [← physical m w hw,← physical m w hw,Noise.term,Noise.term,
    Real.toNNReal_coe,Real.toNNReal_coe]
  change m.c (s+u) * _ - m.c u * (m.c s * _) = _
  rw [m.cmul]
  linear_combination m.c s * m.c u * hu +
    m.c u * driver m (Wiener.after s w) (m.U u) * e

variable {ι : Type*} [Fintype ι] (M : ι → Mode)
theorem innovation_independent {W : O → ι → Path} (h : Inputs P W)
    {D : Type*} [MeasurableSpace D] {A : O → D} (hA : Measurable A) (hi : IndepFun W A P)
    (s u : ℝ≥0) :
    IndepFun (fun o => (A o,stop s (W o)))
      (fun o i => convolution (M i) (W o i) (s+u) -
        (M i).c u * convolution (M i) (W o i) s) P := by
  let f (v : ι → Path) (i : ι) := (M i).c u * v i ((M i).U u)
  have hf : Measurable f := measurable_pi_iff.mpr fun i => measurable_const.mul
    ((Wiener.eval_measurable _).comp (measurable_pi_apply i))
  refine ((marked_independence M h hA hi s).comp measurable_id hf).congr
    (Eventually.of_forall fun _ => rfl) ?_
  filter_upwards [(input_law h).quasiMeasurePreserving.ae starts] with o ho
  exact funext fun i => (shift_formula (M i) (W o i) (ho i) s u).symm

end RenewableSelfRevision.Modes

