import RenewableSelfRevision.RobinPass.Rate

/-! Identify any scalar projected process by its variance. No inverse
covariance or positive definiteness of the joint process is needed. -/
noncomputable section
namespace RenewableSelfRevision.RobinPass
open Markov Markov.Law Wiener MeasureTheory Filter Topology
open scoped NNReal

def coordinate : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()

theorem standard_variance : (energy L (ContinuousLinearMap.id ℝ ℝ) : ℝ) = 1 := by
  have hw : Q.weight () () = 1 := by simpa using Q.weight_sum ()
  have he (i : Unit × Bool) : (L (Pi.single i (1:ℝ)))^2 = 1/2 := by
    have e : L (Pi.single i (1:ℝ)) = Q.vector () Y i := by
      convert Q.driver_single () Y i using 2
      congr 1
      exact Subsingleton.elim _ _
    rw [e,vector,smul_eq_mul,mul_pow,Real.sq_sqrt (mul_nonneg (Q.weight_pos _ _).le (Q.nn _ _))]
    rcases i with ⟨⟨⟩,a⟩
    cases a <;> norm_num [hw,Y,show ∀ a, Q.p () a = 1/2 from fun _ => rfl]
  rw [energy_real]
  norm_num [he,Fintype.card_prod]

theorem standard_price (b : ℝ) : (energy L (price b) : ℝ) = b^2 := by
  have h := standard_variance
  rw [energy_real] at h ⊢
  simp only [price,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,
    smul_eq_mul,mul_pow,← Finset.mul_sum] at h ⊢
  rw [h,mul_one]

theorem standard_drift (b : ℝ) : drift L (price b) = b := by
  have h := standard_variance
  rw [energy_real] at h
  have he := drift_eval L (price b) (ContinuousLinearMap.id ℝ ℝ)
  simp only [price,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,
    smul_eq_mul,mul_assoc,← sq,← Finset.mul_sum] at h he
  rwa [h,mul_one] at he

variable {ι J E : Type*} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (R : E →L[ℝ] (Unit → ℝ)) (D : (ι → ℝ) →L[ℝ] E)

def variance := (energy D (coordinate.comp R) : ℝ)

theorem scalar_variance (σ : ℝ) : variance (σ • X) L = σ^2 := by
  have he : coordinate.comp (σ • X) = price σ := by ext; rfl
  rw [variance,he,standard_price]

theorem scalar_energy (M : (ι → ℝ) →L[ℝ] (Unit → ℝ)) (g : (Unit → ℝ) →L[ℝ] ℝ) :
    (energy M g : ℝ) = g 1 ^ 2 * (energy M coordinate : ℝ) := by
  have he (y : Unit → ℝ) : g y = g 1 * coordinate y := by
    have e : y = coordinate y • (1 : Unit → ℝ) := by ext i; cases i; simp [coordinate]
    exact (congrArg g e).trans (by rw [map_smul,smul_eq_mul,mul_comm])
  rw [energy_real,energy_real,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [he,mul_pow]

theorem law_eq (M : (ι → ℝ) →L[ℝ] (Unit → ℝ)) (K : (J → ℝ) →L[ℝ] (Unit → ℝ))
    (hv : (energy M coordinate:ℝ) = energy K coordinate) : law M = law K := by
  have hstep (δ : ℝ≥0) : stepLaw M δ = stepLaw K δ := by
    apply Measure.ext_of_charFunDual
    funext g
    rw [step_char,step_char,scalar_energy M,scalar_energy K,hv]
  have hid : MeasurePreserving id (law M) (law K) := by
    apply identify K measurable_id (starts_zero M)
    intro t ht n
    rw [Function.comp_id,(joint_law M ht n).map_eq]
    simp_rw [hstep]
  simpa using hid.map_eq

theorem scalar_law (σ : ℝ) (hv : variance R D = σ^2) :
    law (R.comp D) = law ((σ • X).comp L) :=
  law_eq _ _ (hv.trans (scalar_variance σ).symm)

end RenewableSelfRevision.RobinPass
