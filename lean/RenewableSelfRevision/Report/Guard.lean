import RenewableSelfRevision.Learning.Trials

noncomputable section
namespace RenewableSelfRevision.Report
open Filter Topology Set Real Finset
open scoped Classical
open Learning MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m} [IsProbabilityMeasure μ]

theorem fixed_capital (T : Trials μ F) (z : ℝ) (k : ℕ) :
    ∫ ω, capital T z k ω ∂μ ≤ 1 := by
  induction k with
  | zero => simp [capital, centeredScore, retained, integral_const, measureReal_univ_eq_one]
  | succ k ih =>
    refine (integral_mono (capital_integrable T z (k+1))
      ((capital_integrable T z k).add (weighted_integrable T z k)) (attempt_update T z k)).trans ?_
    have he := T.centered k Set.univ MeasurableSet.univ _ (stake_measurable T z k)
      ⟨_,stake_bound T z k⟩
    rw [setIntegral_univ] at he
    rw [integral_add' (capital_integrable T z k) (weighted_integrable T z k)]
    unfold increment
    rw [he,add_zero]
    exact ih

theorem pooled_point {n b r a S g : ℝ} (hn : 0 < n) (hb : 0 < b)
    (hr : 0 < r) (ha : 0 ≤ a) (hg : S ≤ r*n*b*(g-a)) :
    let z := -0.999*r*a/(b+1)
    (-(0.999*r^2*n/2))*g^2 ≤ -(0.999*r^2*n/2)*a^2*b/(b+1) + (z*S-n*b*z^2/2) := by
  intro z
  have hz : z ≤ 0 := by unfold z; rw [neg_mul, neg_mul, neg_div];exact neg_nonpos.mpr (by positivity)
  have h := mul_le_mul_of_nonpos_left hg hz
  refine le_trans ?_ (add_le_add (le_refl _) (sub_le_sub h (le_refl _)))
  unfold z
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ r^2*n by positivity) (sq_nonneg ((b+1)*g-b*a)),
    show 0 ≤ r^2*n*b*a^2 by positivity]



/-- Integrate a conditional comparison or incident bound over the random pooled score.
The response scale is one for signed pairs, two for Bernoulli validation marks.
The true signed gap has already been reduced by rounding and transfer allowances. -/
theorem pooled_guard (T : Trials μ F) (k : ℕ) {n b r a : ℝ} (hn : 0 < n) (hb : 0 < b)
    (hr : 0 < r) (ha : 0 ≤ a) (hc : ∀ ω, retained T k ω = n*b)
    {g u : Ω → ℝ} (hu : Integrable u μ)
    (hg : ∀ ω, centeredScore T k ω ≤ r*n*b*(g ω-a))
    (h : ∀ ω, u ω ≤ 8*b*exp (-(0.999*r^2*n/2)*(g ω)^2)) :
    ∫ ω, u ω ∂μ ≤ 8*b*exp (-(0.999*r^2*n/2)*a^2*b/(b+1)) := by
  let z := -0.999*r*a/(b+1)
  let A := -(0.999*r^2*n/2)*a^2*b/(b+1)
  have he (ω : Ω) : u ω ≤ 8*b*exp A*capital T z k ω := by
    refine (h ω).trans ?_
    rw [mul_assoc (8*b),capital,hc,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (pooled_point hn hb hr ha (hg ω)))
      (by positivity)
  have hi := (capital_integrable T z k).const_mul (8*b*exp A)
  refine (integral_mono hu hi he).trans ?_
  rw [integral_const_mul]
  exact mul_le_of_le_one_right (by positivity) (fixed_capital T z k)

end RenewableSelfRevision.Report

