import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import BrownianMotion.Gaussian.BrownianMotion

/-!
Independent continuous scalar drivers, followed by any real continuous
linear map. Subtraction of the time-zero value ensures a zero start for
every sample, without modifying a single increment.
-/
noncomputable section
namespace RenewableSelfRevision.Wiener
open ProbabilityTheory MeasureTheory
open scoped NNReal

abbrev Sample (ι : Type*) := ι → ℝ≥0 → ℝ
def base (ι : Type*) [Fintype ι] : Measure (Sample ι) :=
  Measure.pi (fun _ => gaussianLimit)

instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (base ι) := by
  unfold base
  infer_instance

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (L : (ι → ℝ) →L[ℝ] E)

def driver (s t : ℝ≥0) (ω : Sample ι) (i : ι) := brownian t (ω i) - brownian s (ω i)

def process (t : ℝ≥0) (ω : Sample ι) := L (driver 0 t ω)

omit [Fintype ι] in
@[simp] theorem process_zero (ω : Sample ι) : process L 0 ω = 0 := by
  have e : driver 0 0 ω = 0 := funext fun i => sub_self _
  rw [process,e,map_zero]

omit [Fintype ι] in
theorem process_increment (s t : ℝ≥0) (ω : Sample ι) :
    process L t ω - process L s ω = L (driver s t ω) := by
  rw [process,process,← map_sub]
  congr 1
  ext i
  simp [driver]

omit [Fintype ι] in
theorem continuous_process (ω : Sample ι) : Continuous (fun t => process L t ω) :=
  L.continuous.comp (continuous_pi fun i => (continuous_brownian (ω i)).sub continuous_const)

def path (ω : Sample ι) : C(ℝ≥0,E) := ⟨_,continuous_process L ω⟩

omit [Fintype ι] in
@[simp] theorem path_apply (ω : Sample ι) (t : ℝ≥0) : path L ω t = process L t ω := rfl

omit [Fintype ι] in
@[fun_prop] theorem driver_measurable (s t : ℝ≥0) : Measurable (driver (ι:=ι) s t) :=
  measurable_pi_iff.mpr fun i => ((measurable_brownian t).comp (measurable_pi_apply i)).sub
    ((measurable_brownian s).comp (measurable_pi_apply i))

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [SecondCountableTopology E] in
@[fun_prop] theorem process_measurable (t : ℝ≥0) : Measurable (process L t) :=
  L.continuous.measurable.comp (driver_measurable 0 t)

@[fun_prop] theorem path_measurable : Measurable (path L) :=
  (ContinuousMap.measurable_iff_eval _).mpr (process_measurable L)

def law : Measure C(ℝ≥0,E) := (base ι).map (path L)

theorem path_law : HasLaw (path L) (law L) (base ι) :=
  ⟨(path_measurable L).aemeasurable,rfl⟩

instance : IsProbabilityMeasure (law L) where
  measure_univ := by rw [law,Measure.map_apply (path_measurable L) .univ]; simp

def probability : ProbabilityMeasure C(ℝ≥0,E) := ⟨law L,inferInstance⟩

omit [NormedSpace ℝ E] in
@[fun_prop] theorem eval_measurable (t : ℝ≥0) : Measurable (fun x : C(ℝ≥0,E) => x t) :=
  (ContinuousMap.measurable_iff_eval (id : C(ℝ≥0,E) → _)).mp measurable_id t

theorem starts_zero : ∀ᵐ w ∂law L, w 0 = 0 := by
  rw [law]
  apply (ae_map_iff (path_measurable L).aemeasurable
    (measurableSet_eq_fun (eval_measurable _) measurable_const)).mpr
  exact Filter.Eventually.of_forall fun ω => process_zero L ω

def stepLaw (δ : ℝ≥0) : Measure E :=
  (Measure.pi (fun _ : ι => gaussianReal 0 δ)).map L

instance (δ : ℝ≥0) : IsProbabilityMeasure (stepLaw L δ) where
  measure_univ := by rw [stepLaw,Measure.map_apply L.continuous.measurable .univ]; simp

theorem scalar_law {s t : ℝ≥0} (h : s ≤ t) :
    HasLaw (brownian t - brownian s) (gaussianReal 0 (t-s)) gaussianLimit := by
  simpa only [tsub_eq_zero_of_le h, max_eq_left (zero_le (t-s))]
    using (hasLaw_brownian_sub (s:=t) (t:=s))

theorem driver_law {s t : ℝ≥0} (h : s ≤ t) :
    HasLaw (driver (ι:=ι) s t) (Measure.pi (fun _ : ι => gaussianReal 0 (t-s))) (base ι) := by
  apply MeasurePreserving.hasLaw
  exact measurePreserving_pi (fun _ : ι => gaussianLimit) (fun _ => gaussianReal 0 (t-s))
    (f:=fun _ => brownian t - brownian s)
    (fun _ => ⟨(measurable_brownian t).sub (measurable_brownian s), (scalar_law h).map_eq⟩)

omit [SecondCountableTopology E] in
theorem increment_law {s t : ℝ≥0} (h : s ≤ t) :
    HasLaw (process L t - process L s) (stepLaw L (t-s)) (base ι) := by
  have e : process L t - process L s = L ∘ driver s t := funext (process_increment L s t)
  rw [e]
  exact HasLaw.comp ⟨L.continuous.measurable.aemeasurable,rfl⟩ (driver_law h)

theorem eval_law {s t : ℝ≥0} (h : s ≤ t) :
    HasLaw (fun w : C(ℝ≥0,E) => w t - w s) (stepLaw L (t-s)) (law L) := by
  refine ⟨((eval_measurable t).sub (eval_measurable s)).aemeasurable,?_⟩
  rw [law,Measure.map_map ((eval_measurable t).sub (eval_measurable s)) (path_measurable L)]
  exact (increment_law L h).map_eq

theorem endpoint_law (t : ℝ≥0) :
    HasLaw (fun w : C(ℝ≥0,E) => w t) (stepLaw L t) (law L) := by
  have h := eval_law L (zero_le t)
  rw [tsub_zero] at h
  exact h.congr (by filter_upwards [starts_zero L] with w hw; simp [hw])

end RenewableSelfRevision.Wiener
