import RenewableSelfRevision.Order.Maximal
import RenewableSelfRevision.Markov.Driver
import RenewableSelfRevision.Levy.Convergence
import RenewableSelfRevision.Wiener.Support
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# A single-time limit on the finite history tree

Only the endpoint distribution enters. Tightness follows from its second
moment. The scalar Poisson and characteristic-function estimates of the
finite law give convergence by the separating-dual version of Lévy's lemma.
-/

noncomputable section
namespace RenewableSelfRevision.Order
open Markov Markov.Law MeasureTheory Filter Set Topology
open scoped NNReal Classical

variable {S A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (Q : Law S A) {M : S → A → E} {K : ℝ}

def finalScale (M : S → A → E) (i : S) (B : ℝ) (w : List A) :=
  B⁻¹ • Q.accumulated M i w

def finalLaw (M : S → A → E) (i : S) (B : ℝ) :=
  Q.distribution (horizon 1 B) i (finalScale Q M i B)

theorem final_probability (M : S → A → E) (i : S) (B : ℝ) {U : Set E}
    (hu : MeasurableSet U) :
    (finalLaw Q M i B : Measure E).real U =
      Q.probability (horizon 1 B) i (fun w => finalScale Q M i B w ∈ U) := by
  rw [← integral_indicator_one hu, finalLaw, distribution_integral, probability]
  refine Q.expect_congr fun w _ _ => ?_
  by_cases hw : finalScale Q M i B w ∈ U <;> simp [hw]

theorem final_tail (hm : ∀ i, Q.row M i = 0) (hk : ∀ i a, ‖M i a‖ ≤ K)
    (i : S) (B : ℝ) {r : ℝ} (hr : 0 < r) :
    (finalLaw Q M i B : Measure E).real (Metric.closedBall 0 r)ᶜ * r^2 ≤ K^2 := by
  rw [final_probability Q M i B Metric.isClosed_closedBall.measurableSet.compl]
  have he := Q.second_total hm hk (horizon 1 B) i
  calc
    _ ≤ Q.expect (horizon 1 B) i (fun w => ‖Q.accumulated M i w‖^2) * |B⁻¹|^2 := by
      unfold probability expect
      rw [Finset.sum_mul,Finset.sum_mul]
      refine Finset.sum_le_sum fun w _ => ?_
      simp only [smul_eq_mul, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Q.weightPath_nn _ _)
      split_ifs with h
      · simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, finalScale,
          norm_smul,Real.norm_eq_abs] at h
        rw [one_mul,mul_comm,← mul_pow]
        exact pow_le_pow_left₀ hr.le h.le 2
      · rw [zero_mul]; positivity
    _ ≤ (horizon 1 B:ℝ) * K^2 * |B⁻¹|^2 :=
      mul_le_mul_of_nonneg_right he (sq_nonneg _)
    _ ≤ _ := by
      have hh : (horizon 1 B:ℝ) ≤ B^2 := by
        simpa [horizon] using Nat.floor_le (sq_nonneg B)
      refine le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hh (sq_nonneg K)) (sq_nonneg _)) ?_
      by_cases h : B = 0
      · simp [h]; positivity
      · rw [sq_abs,inv_pow]
        field_simp
        exact le_rfl

variable [FiniteDimensional ℝ E]

theorem final_tight (hm : ∀ i, Q.row M i = 0) (hk : ∀ i a, ‖M i a‖ ≤ K) (i : S) :
    IsTightMeasureSet (range fun B => (finalLaw Q M i B : Measure E)) := by
  rw [IsTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε he
  by_cases h : ε = ⊤
  · exact ⟨∅,isCompact_empty,fun _ _ => h.symm ▸ le_top⟩
  have he' := ENNReal.toReal_pos he.ne' h
  let r := Real.sqrt (K^2 / ε.toReal) + 1
  have hr : 0 < r := by unfold r; positivity
  refine ⟨Metric.closedBall 0 r,isCompact_closedBall _ _,?_⟩
  rintro _ ⟨B,rfl⟩
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) h).mp
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
  refine (final_tail Q hm hk i B hr).trans ?_
  rw [mul_comm, ← div_le_iff₀ he']
  have hh := Real.sq_sqrt (div_nonneg (sq_nonneg K) he'.le)
  unfold r
  nlinarith [Real.sqrt_nonneg (K^2/ε.toReal)]

variable [Fintype S] (o : S)

theorem final_convergence (hm : ∀ i, Q.row M i = 0) (hk : ∀ i a, ‖M i a‖ ≤ K) (i : S) :
    Tendsto (finalLaw Q M i) atTop
      (𝓝 (⟨Wiener.stepLaw (Q.driver o M) 1,inferInstance⟩ : ProbabilityMeasure E)) := by
  refine Levy.weak_of_charFunDual (final_tight Q hm hk i) (fun g => ?_)
  have ht : Tendsto (fun B => (horizon 1 B:ℝ)*B⁻¹^2) atTop (𝓝 1) :=
    tick_limit (fun _ => 1) 0
  have hh := Q.single_limit o _ (Q.project_zero hm (dir g)) tendsto_inv_atTop_nhdsGT_zero ht i
  have he (B : ℝ) : charFunDual (finalLaw Q M i B : Measure E) g =
      (Q.twist (project M (dir g)) B⁻¹)^[horizon 1 B] (fun _ => 1) i := by
    rw [charFunDual_apply, finalLaw, distribution_integral, ← expect_phase]
    refine Q.expect_congr fun _ _ _ => ?_
    simp [phase,dir_eval,finalScale,mul_assoc]
  simp only [he,ProbabilityMeasure.coe_mk,Wiener.step_char,NNReal.coe_one,driver_energy]
  rw [project_variance] at hh
  simpa using hh

end RenewableSelfRevision.Order
