import RenewableSelfRevision.RobinPass.Scalar

/-! The finite-time response uses variance per unit time v, horizon τ and
deficit x. The upper ceiling is normalized to one. -/
noncomputable section
namespace RenewableSelfRevision.Heat
open Wiener Service MeasureTheory

def k (j : ℕ) := ((j:ℝ)+1/2)*Real.pi

def term (v τ x : ℝ) (j : ℕ) :=
  2*(-1:ℝ)^j/k j * Real.exp (-(v*(k j)^2*τ)/2) * Real.cos (k j*x)

def u (v τ x : ℝ) := ∑' j, term v τ x j

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (R : E →L[ℝ] (Unit → ℝ)) (D : (ι → ℝ) →L[ℝ] E)

def survival (τ x : ℝ) :=
  (window D τ).real (project R τ ⁻¹' reflectedEvent τ (box Unit) (fun _ => x))

def strictEvent (τ x : ℝ) :=
  {z : C(Time τ,E) | ∃ b : ℝ, b < 1 ∧ ∀ t,
    reflectionAt (fun _ => x) (project R τ z) t () ≤ b}

def strictSurvival (τ x : ℝ) :=
  (window D τ).real (strictEvent R τ x)

end RenewableSelfRevision.Heat
