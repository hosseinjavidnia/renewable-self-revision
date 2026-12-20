import RenewableSelfRevision.ReturnTime.Generator
noncomputable section
namespace RenewableSelfRevision.ReturnTime
open MeasureTheory Set Real Filter
open scoped ENNReal NNReal Classical

theorem races {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi (0:ℝ), exp (-t) * exp (-(a*t))) = (1/a)/(1+1/a) ∧
    (∫ t in Ioi (0:ℝ), a*exp (-(a*t)) * exp (-t)) = 1/(1+1/a) := by
  have he (t : ℝ) : exp (-t) * exp (-(a*t)) = exp (-((1+a)*t)) := by
    rw [←exp_add];congr 1;ring
  have hh (t : ℝ) : a*exp (-(a*t)) * exp (-t) = a*exp (-((1+a)*t)) := by
    rw [mul_assoc,mul_comm (exp (-(a*t))),he]
  simp_rw [hh,he]
  have hu := discounted (show 0 < 1+a by positivity) 1
  simp only [one_mul] at hu
  rw [hu,discounted (by positivity)]
  have hp : 0 < 1+1/a := by positivity
  constructor <;>field_simp <;>ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {S : Type*} {C : Calendar S} {X : ℝ≥0 → Ω → S}

theorem marginal (i j : S) (hx : ∀ t, μ {w | X t w=j} = C.X t i j)
    (hm : MeasurableSet {z : ℝ≥0 × Ω | X z.1 z.2=j})
    [IsProbabilityMeasure μ] :
    C.ν.prod μ {z : ℝ≥0 × Ω | X z.1 z.2=j} = C.observed i j := by
  rw [Measure.prod_apply hm,Calendar.observed]
  exact lintegral_congr fun t => hx t

theorem continue_after {τ : Set Ω} {J : Type*} [MeasurableSpace J]
    {start : Measure J} {p : J → ℝ≥0∞}
    (h : ∀ᵐ i ∂start, p i = 1)
    (enter : start univ = μ τ)
    {A : Set Ω} (hs : μ (τ ∩ A) = ∫⁻ i, p i ∂start) :
    μ (τ ∩ A) = μ τ := by
  rw [hs,lintegral_congr_ae (show p =ᵐ[start] fun _ => 1 from h),lintegral_const,one_mul,enter]
end RenewableSelfRevision.ReturnTime
