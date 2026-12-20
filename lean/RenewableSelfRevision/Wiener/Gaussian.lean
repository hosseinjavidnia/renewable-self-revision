import RenewableSelfRevision.Wiener.Basic
import Mathlib.Algebra.BigOperators.Field

noncomputable section
namespace RenewableSelfRevision.Wiener
open ProbabilityTheory MeasureTheory Finset
open scoped NNReal

theorem scalar_char (δ : ℝ≥0) (g : ℝ →L[ℝ] ℝ) :
    charFunDual (gaussianReal 0 δ) g =
      Complex.exp (-((δ:ℝ):ℂ) * (g 1:ℂ)^2/2) := by
  have e := charFun_map_eq_charFunDual_smul (μ:=gaussianReal 0 δ) g 1
  rw [one_smul, gaussianReal_map_continuousLinearMap, charFun_gaussianReal,
      map_zero, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _)] at e
  rw [← e]
  push_cast
  congr 1
  ring

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : (ι → ℝ) →L[ℝ] E)

/-- Scalar projection variance per unit time. Zero is allowed. -/
def energy (g : E →L[ℝ] ℝ) : ℝ≥0 :=
  ∑ i : ι, ((g (L (Pi.single i 1)))^2).toNNReal

theorem energy_real (g : E →L[ℝ] ℝ) :
    (energy L g:ℝ) = ∑ i : ι, (g (L (Pi.single i 1)))^2 := by
  unfold energy
  rw [NNReal.coe_sum]
  exact sum_congr rfl fun _ _ => Real.coe_toNNReal _ (sq_nonneg _)

variable [MeasurableSpace E] [BorelSpace E]

theorem step_char (δ : ℝ≥0) (g : E →L[ℝ] ℝ) :
    charFunDual (stepLaw L δ) g = Complex.exp (-((δ:ℝ):ℂ) * (energy L g:ℝ)/2) := by
  rw [stepLaw,charFunDual_map,charFunDual_pi]
  simp only [scalar_char,← Complex.exp_sum,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.single_apply,energy_real,Complex.ofReal_sum,mul_sum,sum_div]
  congr 1
  exact sum_congr rfl fun _ _ => by push_cast; rfl

theorem projected_law (δ : ℝ≥0) (g : E →L[ℝ] ℝ) :
    HasLaw g (gaussianReal 0 (δ*energy L g)) (stepLaw L δ) := by
  refine ⟨g.continuous.measurable.aemeasurable,Measure.ext_of_charFun ?_⟩
  funext u
  rw [charFun_map_eq_charFunDual_smul,step_char,charFun_gaussianReal,NNReal.coe_mul,
      energy_real,energy_real]
  have e : (∑ i : ι, ((u • g) (L (Pi.single i 1)))^2) =
      u^2 * ∑ i : ι, g (L (Pi.single i 1))^2 := by
    simp [mul_sum,mul_pow]
  rw [e]
  push_cast
  congr 1
  ring

omit [DecidableEq ι] in
instance step_gaussian (δ : ℝ≥0) : IsGaussian (stepLaw L δ) where
  map_eq_gaussianReal g := by
    classical
    have h := projected_law L δ g
    rw [h.map_eq,h.integral_eq,h.variance_eq,integral_id_gaussianReal,variance_id_gaussianReal]
    rw [Real.toNNReal_coe]

variable [SecondCountableTopology E]

omit [DecidableEq ι] in
theorem gaussian_increment {s t : ℝ≥0} (h : s ≤ t) :
    HasGaussianLaw (fun w : C(ℝ≥0,E) => w t - w s) (law L) := by
  constructor
  rw [(eval_law L h).map_eq]
  classical
  exact step_gaussian L _

theorem increment_projection (g : E →L[ℝ] ℝ) {s t : ℝ≥0} (h : s ≤ t) :
    HasLaw (fun w : C(ℝ≥0,E) => g (w t - w s))
      (gaussianReal 0 ((t-s) * energy L g)) (law L) :=
  (projected_law L (t-s) g).comp (eval_law L h)

theorem endpoint_projection (g : E →L[ℝ] ℝ) (t : ℝ≥0) :
    HasLaw (fun w : C(ℝ≥0,E) => g (w t)) (gaussianReal 0 (t * energy L g)) (law L) :=
  (projected_law L t g).comp (endpoint_law L t)

theorem endpoint_mgf (g : E →L[ℝ] ℝ) (t : ℝ≥0) (u : ℝ) :
    mgf (fun w : C(ℝ≥0,E) => g (w t)) (law L) u =
      Real.exp ((t:ℝ) * (energy L g:ℝ) * u^2 / 2) := by
  rw [mgf_gaussianReal (endpoint_projection L g t).map_eq]
  simp

end RenewableSelfRevision.Wiener
