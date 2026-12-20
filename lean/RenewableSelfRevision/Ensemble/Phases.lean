import RenewableSelfRevision.Ensemble.Grip

open Real Finset
noncomputable section
namespace RenewableSelfRevision.Ensemble.Grip

/-- Finite pieces suffice for all force schedules with constant or
piecewise continuous pulses. Z and D are segment integrals. -/
theorem pulses {I : Type*} [Fintype I] (κ τ : ℝ) (Z D : I → ℝ)
    (U V : I → ℝ) (hU : ∀ i, U i = exp (-(κ*Z i)))
    (hV : ∀ i, V i = exp (-(τ*D i))) :
    (1-∏ i, U i)*(∏ i, V i) = hold κ (∑ i, Z i) τ (∑ i, D i) := by
  simp_rw [hU,hV,←exp_sum,sum_neg_distrib,←mul_sum,hold]

theorem fixed {p p₀ d t : ℝ} (hd : d=2) (ht : 0 ≤ t) :
    (∫ _ in (0:ℝ)..t, max (p-p₀) 0) = t * max (p-p₀) 0 ∧
    (∫ _ in (0:ℝ)..t, |d|) = 2*t ∧
    (∫ _ in (0:ℝ)..t, |(0:ℝ)|) = 0 ∧
    0 ≤ t*max (p-p₀) 0 := by
  simp [intervalIntegral.integral_const,hd,mul_comm]
  exact mul_nonneg ht (le_max_right _ _)
end RenewableSelfRevision.Ensemble.Grip
