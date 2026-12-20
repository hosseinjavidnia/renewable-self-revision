import RenewableSelfRevision.Family.Clocks
import RenewableSelfRevision.Response.Impact

noncomputable section
namespace RenewableSelfRevision.Family
open Predictor MeasureTheory Filter Set Finset
open scoped Matrix.Norms.Operator Classical
variable {A J : Type*} [Fintype A] [Fintype J] {Q : Matrix A A ℝ} {a L t : ℝ}

theorem tick_density (a t : ℝ) (n : ℕ) :
    HasDerivAt (fun u => 1-Response.cdf (n+1) (a*u)) (a*poisson (a*t) n) t := by
  convert ((Response.cdf_deriv n _).comp t ((hasDerivAt_id' t).const_mul a)).const_sub 1 using 1
  simp [mul_comm]

/-- w records the unnormalized probabilities of individual paid
channels given one clock tick. The remainder includes null events,
unpaid movements and killing. -/
def debit (a : ℝ) (w : J → ℝ) := a * ∑ j, w j
def qualified (w f : J → ℝ) := (∑ j, w j*f j)/(∑ j, w j)

theorem weighted (w f : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hf : ∀ j, f j ∈ Icc (0:ℝ) 1) :
    qualified w f ∈ Icc (0:ℝ) 1 ∧
    ∑ j, w j*f j = (∑ j, w j)*qualified w f := by
  have hh : 0 ≤ ∑ j, w j*f j := sum_nonneg fun j _ => mul_nonneg (hw j) (hf j).1
  have hu : ∑ j, w j*f j ≤ ∑ j, w j :=
    sum_le_sum fun j _ => mul_le_of_le_one_right (hw j) (hf j).2
  rcases (hh.trans hu).eq_or_lt with h|h
  · have hl := le_antisymm (hu.trans h.ge) hh
    simp [qualified,hl]
  exact ⟨⟨div_nonneg hh h.le,(div_le_one h).mpr hu⟩,(mul_div_cancel₀ _ h.ne').symm⟩

theorem mapped (i : A) (M : ℕ → A → ℝ) (h : ∀ j, M 0 j = if i=j then 1 else 0)
    (step : ∀ n j, M (n+1) j = ∑ k, M n k * Step Q a k j)
    (n : ℕ) (j : A) : M n j = (Step Q a^n) i j := by
  induction n generalizing j with
  | zero => rw [h,pow_zero,Matrix.one_apply]
  | succ n ih =>
    rw [step,pow_succ,Matrix.mul_apply]
    exact sum_congr rfl fun k _ => by rw [ih]

theorem density (ha : 0 < a) (n : ℕ) (w f : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hf : ∀ j, f j ∈ Icc (0:ℝ) 1)
    (u : ℝ) (t : ℝ) :
    deriv (fun v => 1-Response.cdf (n+1) (a*v)) t * u * (∑ j, w j*f j) =
      a*poisson (a*t) n*u*(debit a w/a)*qualified w f := by
  rw [(tick_density _ _ _).deriv,(weighted w f hw hf).2,debit]
  field_simp
end RenewableSelfRevision.Family
