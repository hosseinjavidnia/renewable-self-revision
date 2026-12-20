import RenewableSelfRevision.Wiener.Translation
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Probability.Moments.ComplexMGF

/-! Tilting by a terminal observable translates the entire increment vector.
The argument uses uniqueness of scalar transforms on the whole real axis. -/
noncomputable section
namespace RenewableSelfRevision.Wiener
open ProbabilityTheory MeasureTheory
open scoped NNReal
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (L : (ι → ℝ) →L[ℝ] E)

theorem weight_moment (g : E →L[ℝ] ℝ) (T : ℝ≥0) :
    (∫ w, Real.exp (g (w T)) ∂law L) = Real.exp ((T:ℝ) * (energy L g:ℝ) / 2) := by
  simpa [mgf] using endpoint_mgf L g T 1

omit [DecidableEq ι] in
theorem weight_integrable (g : E →L[ℝ] ℝ) (T : ℝ≥0) :
    Integrable (fun w => Real.exp (g (w T))) (law L) := by
  classical
  have h : 0 < mgf (fun w : C(ℝ≥0,E) => g (w T)) (law L) 1 :=
    (endpoint_mgf L g T 1).symm ▸ Real.exp_pos _
  simpa using mgf_pos_iff.mp h

def tilt (g : E →L[ℝ] ℝ) (T : ℝ≥0) := (law L).tilted (fun w => g (w T))

instance (g : E →L[ℝ] ℝ) (T : ℝ≥0) : IsProbabilityMeasure (tilt L g T) :=
  isProbabilityMeasure_tilted (weight_integrable L g T)

omit [DecidableEq ι] in
theorem tilt_zero (g : E →L[ℝ] ℝ) (T : ℝ≥0) : ∀ᵐ w ∂tilt L g T, w 0 = 0 :=
  (tilted_absolutelyContinuous _ _).ae_le (starts_zero L)

theorem tilt_partition {t : ℕ → ℝ≥0} (ht : Monotone t) (h0 : t 0 = 0) (n : ℕ)
    (g : E →L[ℝ] ℝ) (a : ℕ → E →L[ℝ] ℝ) (u : ℝ) :
    mgf (testSum t n a) (tilt L g (t n)) u =
      Real.exp (u * testDrift t n a (drift L g) + (testVar L t n a:ℝ)*u^2/2) := by
  let b (k : ℕ) := g + u • a k
  let z := Real.exp ((t n:ℝ)*(energy L g:ℝ)/2)
  calc
    _ = mgf (testSum t n b) (law L) 1 / z := by
      rw [mgf,tilt,integral_tilted,weight_moment,mgf,← integral_div]
      refine integral_congr_ae ?_
      filter_upwards [starts_zero L] with w hw
      simp only [b,smul_eq_mul,one_mul,testSum_add h0 n g a u w hw,Real.exp_add,z,div_mul_eq_mul_div]
    _ = _ := by
      rw [partition_mgf L ht]
      unfold b z
      rw [testVar_add L ht h0, ← Real.exp_sub]
      congr 1
      ring

theorem shift_partition {t : ℕ → ℝ≥0} (ht : Monotone t) (n : ℕ)
    (m : E) (a : ℕ → E →L[ℝ] ℝ) (u : ℝ) :
    mgf (testSum t n a ∘ shift m) (law L) u =
      Real.exp (u * testDrift t n a m + (testVar L t n a:ℝ)*u^2/2) := by
  rw [Real.exp_add,← partition_mgf L ht,mgf,mgf,← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [Function.comp_apply,testSum_shift ht,← Real.exp_add]
  ring_nf

theorem tilt_test {t : ℕ → ℝ≥0} (ht : Monotone t) (h0 : t 0 = 0) (n : ℕ)
    (g : E →L[ℝ] ℝ) (a : ℕ → E →L[ℝ] ℝ) :
    (tilt L g (t n)).map (testSum t n a) =
      (law L).map (testSum t n a ∘ shift (drift L g)) := by
  have eq : mgf (testSum t n a) (tilt L g (t n)) =
      mgf (testSum t n a ∘ shift (drift L g)) (law L) := by
    funext u
    rw [tilt_partition L ht h0,shift_partition L ht]
  apply Measure.ext_of_complexMGF_eq (testSum_measurable ..).aemeasurable
    ((testSum_measurable ..).comp (shift_measurable _)).aemeasurable
  have all : integrableExpSet (testSum t n a) (tilt L g (t n)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro u
    apply mgf_pos_iff.mp
    rw [tilt_partition L ht h0]
    exact Real.exp_pos _
  funext z
  exact eqOn_complexMGF_of_mgf eq (show z.re ∈ interior _ by rw [all,interior_univ]; trivial)

variable [CompleteSpace E]

theorem tilt_deltas {t : ℕ → ℝ≥0} (ht : Monotone t) (h0 : t 0 = 0) (n : ℕ)
    (g : E →L[ℝ] ℝ) :
    (tilt L g (t n)).map (deltas t n) =
      (law L).map (deltas t n ∘ shift (drift L g)) := by
  apply Measure.ext_of_charFunDual
  funext f
  obtain ⟨a,ha⟩ := testSum_dual t f
  have eq := tilt_test L ht h0 n g a
  rw [ha] at eq
  have h (μ : Measure (Fin n → E)) :
      charFunDual μ f = charFun (μ.map f) 1 := by
    rw [charFun_map_eq_charFunDual_smul,one_smul]
  rw [h,h,Measure.map_map f.continuous.measurable (deltas_measurable ..),
    Measure.map_map f.continuous.measurable
      ((deltas_measurable ..).comp (shift_measurable _)),eq]
  rfl

end RenewableSelfRevision.Wiener
