import Mathlib.Probability.Moments.SubGaussian
import RenewableSelfRevision.Learning.Ville

open MeasureTheory ProbabilityTheory Set Real Topology Filter
open scoped ENNReal NNReal

noncomputable section

namespace RenewableSelfRevision.Learning

def endpointLaw (u : ℝ) : Measure Bool :=
  ENNReal.ofReal ((1+u)/2) • Measure.dirac true + ENNReal.ofReal ((1-u)/2) • Measure.dirac false

theorem endpoint_probability {u : ℝ} (hu : |u| ≤ 1) : IsProbabilityMeasure (endpointLaw u) := by
  rw [abs_le] at hu
  rw [isProbabilityMeasure_iff]
  simp only [endpointLaw, Measure.add_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
  norm_num [show (1+u)/2+(1-u)/2 = (1:ℝ) by ring]

theorem endpoint_integral {u : ℝ} (hu : |u| ≤ 1) (f : Bool → ℝ) :
    ∫ b, f b ∂endpointLaw u = ((1+u)/2)*f true + ((1-u)/2)*f false := by
  rw [abs_le] at hu
  rw [endpointLaw, integral_add_measure
      ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith)]

theorem endpoint_hoeffding {u : ℝ} (hu : |u| ≤ 1) (z : ℝ) :
    ((1+u)/2) * exp (z*(1-u)) + ((1-u)/2) * exp (z*(-1-u)) ≤ exp (z^2/2) := by
  haveI := endpoint_probability hu
  let X := fun b : Bool => if b then (1:ℝ) else -1
  have hs := hasSubgaussianMGF_of_mem_Icc (μ := endpointLaw u)
    (X := X) (a := -1) (b := 1) (measurable_of_countable X).aemeasurable
    (Eventually.of_forall fun b => by cases b <;> norm_num [X])
  have he : ∫ b, X b ∂endpointLaw u = u := by
    rw [endpoint_integral hu]
    simp [X]
    ring
  have hi := hs.mgf_le z
  rw [mgf, endpoint_integral hu, he] at hi
  norm_num [X, Real.norm_eq_abs] at hi
  exact hi

def chordSlope (z u : ℝ) :=
  (exp (z*(1-u)-z^2/2) - exp (z*(-1-u)-z^2/2)) / 2

theorem hoeffding_chord {u x : ℝ} (hu : |u| ≤ 1) (hx : |x| ≤ 1) (z : ℝ) :
    exp (z*(x-u)-z^2/2) ≤ 1 + chordSlope z u * (x-u) := by
  rw [abs_le] at hx
  have hi := convexOn_exp.2 (mem_univ (z*(1-u))) (mem_univ (z*(-1-u)))
    (show 0 ≤ (1+x)/2 by linarith) (show 0 ≤ (1-x)/2 by linarith) (by ring)
  simp only [smul_eq_mul, show (1+x)/2*(z*(1-u)) + (1-x)/2*(z*(-1-u)) = z*(x-u)
    by ring] at hi
  unfold chordSlope
  rw [exp_sub, exp_sub, exp_sub]
  field_simp
  linarith [endpoint_hoeffding hu z]

theorem exponent_bound {u x : ℝ} (hu : |u| ≤ 1) (hx : |x| ≤ 1) (z : ℝ) :
    z*(x-u) - z^2/2 ≤ |z| * 2 := by
  calc
    _ ≤ z*(x-u) := by nlinarith [sq_nonneg z]
    _ ≤ |z*(x-u)| := le_abs_self _
    _ ≤ _ := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) (abs_nonneg _)

theorem slope_bound {u : ℝ} (hu : |u| ≤ 1) (z : ℝ) :
    |chordSlope z u| ≤ exp (|z| * 2) := by
  have ha := exp_le_exp.mpr (exponent_bound (x := 1) hu (by norm_num) z)
  have hb := exp_le_exp.mpr (exponent_bound (x := -1) hu (by norm_num) z)
  rw [chordSlope, abs_le]
  constructor <;> linarith [exp_pos (z*(1-u)-z^2/2), exp_pos (z*(-1-u)-z^2/2)]

end RenewableSelfRevision.Learning

