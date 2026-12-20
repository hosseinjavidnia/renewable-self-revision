import RenewableSelfRevision.Ensemble.Installation
import Mathlib.Probability.Independence.Integration

open Real Set MeasureTheory ProbabilityTheory Finset
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Ensemble.Locks

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ}

def lock (σ : ℕ → ℝ) (ε : Fin d → Ω → ℝ) (i : Fin d) (ω : Ω) :=
  σ i * σ (i.val+1) * ε i ω

omit [MeasurableSpace Ω] in
theorem telescope (σ : ℕ → ℝ) (hσ : ∀ i, σ i ^ 2 = 1) (ε : Fin d → Ω → ℝ) (ω : Ω) :
    ∏ i, lock σ ε i ω = σ 0 * σ d * ∏ i, ε i ω := by
  induction d with
  | zero => simp [←sq,hσ]
  | succ d ih =>
    rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc]
    have hr := ih (fun i => ε i.castSucc)
    unfold lock at *
    simp only [Fin.coe_castSucc,Fin.val_last] at *
    rw [hr]
    linear_combination σ 0 * σ (d+1) * (∏ i : Fin d, ε i.castSucc ω) *
      ε (Fin.last d) ω * hσ d

/-- μ is the conditional law on completed locks. Independence of errors
is only imposed on that law. -/
theorem correct (σ : ℕ → ℝ) (hσ : ∀ i, σ i ^ 2 = 1) (ε : Fin d → Ω → ℝ)
    (he : ∀ i ω, ε i ω ^ 2 = 1) (hm : ∀ i, Measurable (ε i)) (hi : iIndepFun ε μ) :
    μ.real {ω | ∏ i, lock σ ε i ω = σ 0 * σ d} =
      (1+∏ i, ∫ ω, ε i ω ∂μ)/2 := by
  let A := {ω | ∏ i, lock σ ε i ω = σ 0 * σ d}
  have ha : MeasurableSet A := by
    unfold A lock
    exact measurableSet_eq_fun
      (Finset.measurable_fun_prod _ fun i _ => measurable_const.mul (hm i)) measurable_const
  have hw : (fun ω => ∏ i, ε i ω) = (fun ω => A.indicator (fun _ => (2:ℝ)) ω - 1) := by
    funext ω
    have hu : (∏ i, ε i ω)^2 = 1 := by rw [←Finset.prod_pow];simp [he]
    have hg : ω ∈ A ↔ ∏ i, ε i ω = 1 := by
      have ht : ∀ i, σ i ≠ 0 := fun i h => by simpa [h] using hσ i
      simp only [A,mem_setOf_eq,telescope σ hσ, mul_eq_left₀ (mul_ne_zero (ht 0) (ht d))]
    by_cases h : ω ∈ A
    · rw [indicator_of_mem h,hg.mp h];norm_num
    rw [indicator_of_notMem h,zero_sub]
    exact (sq_eq_one_iff.mp hu).resolve_left (mt hg.mpr h)
  rw [←hi.integral_fun_prod_eq_prod_integral (fun i => (hm i).aestronglyMeasurable),
    hw,integral_sub ((integrable_const _).indicator ha) (integrable_const _),
    integral_indicator_const _ ha,integral_const,measureReal_univ_eq_one,one_smul,
    smul_eq_mul]
  change μ.real A = _
  ring

end RenewableSelfRevision.Ensemble.Locks
