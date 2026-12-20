import RenewableSelfRevision.Ensemble.Information
import Mathlib.Probability.Kernel.MeasurableIntegral

open Real Set MeasureTheory ProbabilityTheory
noncomputable section
namespace RenewableSelfRevision.Ensemble.Information

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} {a b : Ω → ℝ} {c d : Ξ → ℝ}

def maps (μ : Measure Ω) (ν : Measure Ξ) (K : Kernel Ω Ξ) (a : Ω → ℝ) (b : Ξ → ℝ) :=
  ∀ f : Ξ → ℝ, Measurable f → (∀ y, |f y| ≤ 1) →
    (∫ y, b y*f y ∂ν) = ∫ x, a x*(∫ y, f y ∂K x) ∂μ

theorem channel (K : Kernel Ω Ξ) [IsMarkovKernel K]
    (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : Integrable c ν) (hd : Integrable d ν)
    (hc' : Measurable c) (hd' : Measurable d)
    (he : maps μ ν K a c) (hf : maps μ ν K b d) :
    tv ν c d ≤ tv μ a b := by
  let f := fun y => sign (c y-d y)
  have hp : Measurable f := Measurable.ite
    (measurableSet_le measurable_const (hc'.sub hd')) measurable_const measurable_const
  have hh (y) : |f y| ≤ 1 := (sign_test _).1
  let g := fun x => ∫ y, f y ∂K x
  have hg (x) : |g x| ≤ 1 := by
    refine le_trans (abs_integral_le_integral_abs) ?_
    have hi : Integrable (fun y => |f y|) (K x) :=
      (integrable_const (1:ℝ)).mono' (continuous_abs.measurable.comp hp).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun y => by simpa using hh y))
    simpa [measureReal_univ_eq_one] using integral_mono hi
      (integrable_const (1:ℝ)) hh
  have hgm : Measurable g := hp.stronglyMeasurable.integral_kernel.measurable
  have hx := ha.bdd_mul (show AEStronglyMeasurable g μ from hgm.aestronglyMeasurable)
    ⟨1,fun x => by simpa using hg x⟩
  have hy := hb.bdd_mul (show AEStronglyMeasurable g μ from hgm.aestronglyMeasurable)
    ⟨1,fun x => by simpa using hg x⟩
  have hz := hc.bdd_mul hp.aestronglyMeasurable
    ⟨1,fun y => by simpa using hh y⟩
  have ht := hd.bdd_mul hp.aestronglyMeasurable
    ⟨1,fun y => by simpa using hh y⟩
  simp only [mul_comm (g _)] at hx hy
  simp only [mul_comm (f _)] at hz ht
  refine contraction ha hb ⟨g,hg,?_,?_⟩
  · simp_rw [sub_mul];exact hx.sub hy
  change (∫ y, (c y-d y)*f y ∂ν) = _
  simp_rw [sub_mul]
  rw [integral_sub hz ht,integral_sub hx hy,he f hp hh,hf f hp hh]

end RenewableSelfRevision.Ensemble.Information
