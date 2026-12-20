import RenewableSelfRevision.Tenure.Histories
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
namespace RenewableSelfRevision.Tenure.Case
open Formation MeasureTheory
open scoped Classical
variable (C : Case)

/-- The finite measure at age n is the unnormalized distribution of
active histories, before erosion. b already includes the whole remaining
passive tenure after first exit. This also applies to continuous records. -/
theorem conditioned {Ω : Type*} [MeasurableSpace Ω] (P : Cohort C.ξ)
    (μ : ℕ → Measure Ω) [∀ n, IsFiniteMeasure (μ n)] (a b : ℕ → Ω → ℝ)
    (ha : ∀ n, Integrable (a n) (μ n)) (hb : ∀ n, Integrable (b n) (μ n))
    (hμ : ∀ n, (μ n).real Set.univ = P.p n)
    (hp : ∀ n, ∫ ω, a n ω ∂μ n = P.p (n+1))
    (hw : ∀ n, ∫ ω, b n ω ∂μ n = P.w n)
    (h : ∀ n, ∀ᵐ ω ∂μ n, a n ω*C.bound + b n ω ≤ C.rival C.bound) :
    P.T ≤ C.bound := by
  apply C.upper
  intro n
  have hh := integral_mono_ae (((ha n).mul_const C.bound).add (hb n))
    (integrable_const (C.rival C.bound)) (h n)
  simpa only [Pi.add_apply,integral_add ((ha n).mul_const C.bound) (hb n),
    integral_mul_const,hp n,hw n,integral_const,smul_eq_mul,hμ n] using hh

end RenewableSelfRevision.Tenure.Case
