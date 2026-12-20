import RenewableSelfRevision.Markov.Interpolation
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
namespace RenewableSelfRevision.Markov.Law
open Finset MeasureTheory
open scoped ENNReal
variable {S A : Type*} [Fintype A] (Q : Law S A)

section Finite
variable {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F]

def distribution (n : ℕ) (i : S) (f : List A → Ω) : ProbabilityMeasure Ω :=
  ⟨∑ w ∈ histories A n, ENNReal.ofReal (Q.weightPath i w) • Measure.dirac (f w), by
    constructor
    rw [Measure.finset_sum_apply]
    simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => Q.weightPath_nn i w),Q.totalPath,
      ENNReal.ofReal_one]⟩

theorem distribution_integral [MeasurableSingletonClass Ω] (n : ℕ) (i : S)
    (f : List A → Ω) (g : Ω → F) :
    (∫ x, g x ∂(Q.distribution n i f : Measure Ω)) = Q.expect n i (fun w => g (f w)) := by
  rw [distribution, ProbabilityMeasure.coe_mk, integral_finset_sum_measure]
  · unfold expect
    refine sum_congr rfl fun w _ => ?_
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (Q.weightPath_nn i w)]
  · exact fun _ _ => (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

omit [NormedSpace ℝ F] [CompleteSpace F] in
theorem distribution_integrable [MeasurableSingletonClass Ω] (n : ℕ) (i : S)
    (f : List A → Ω) (g : Ω → F) :
    Integrable g (Q.distribution n i f : Measure Ω) := by
  rw [distribution,ProbabilityMeasure.coe_mk,integrable_finset_sum_measure]
  exact fun _ _ => (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

end Finite

abbrev Time (T : ℝ) := Set.Icc (0:ℝ) T

def horizon (T B : ℝ) := ⌊B^2*T⌋₊

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : S → A → E} {K : ℝ} {T B : ℝ}

def scaledPath (M : S → A → E) (i : S) (T B : ℝ) (w : List A) : C(Time T,E) where
  toFun t := B⁻¹ • Q.line M i w (B^2*(t:ℝ))
  continuous_toFun := continuous_const.smul ((Q.line_continuous M i w).comp
    (continuous_const.mul continuous_subtype_val))

theorem scaledPath_zero (M : S → A → E) (i : S) (ht : 0 ≤ T) (B : ℝ) (w : List A) :
    Q.scaledPath M i T B w ⟨0,le_refl _,ht⟩ = 0 := by
  simp [scaledPath,line_start]

variable [MeasurableSpace C(Time T,E)] [BorelSpace C(Time T,E)]

def sequenceLaw (M : S → A → E) (i : S) (B : ℝ) : ProbabilityMeasure C(Time T,E) :=
  Q.distribution (horizon T B) i (Q.scaledPath M i T B)

theorem initial_zero (M : S → A → E) (i : S) (ht : 0 ≤ T) (B : ℝ) :
    ∀ᵐ f ∂(Q.sequenceLaw (T := T) M i B : Measure C(Time T,E)), f ⟨0,le_refl _,ht⟩ = 0 := by
  rw [ae_iff,sequenceLaw,distribution,ProbabilityMeasure.coe_mk,Measure.finset_sum_apply]
  apply sum_eq_zero
  intro w _
  rw [Measure.smul_apply,Measure.dirac_apply]
  simp; exact Or.inr (Q.scaledPath_zero M i ht B w)

theorem scaled_fourth_ordered (hm : ∀ i, Q.row M i = 0) (hk : ∀ i a, ‖M i a‖ ≤ K)
    (hK : 0 ≤ K) (i : S) (hB : 0 < B) (s t : Time T) (h : s ≤ t) :
    (∫ f, ‖f t - f s‖^4 ∂(Q.sequenceLaw (T := T) M i B : Measure C(Time T,E))) ≤
      288*K^4*((t:ℝ)-s)^2 := by
  have hn := Nat.floor_mono (mul_le_mul_of_nonneg_left t.property.2 (sq_nonneg B))
  have hs := mul_nonneg (sq_nonneg B) s.property.1
  have hst := mul_le_mul_of_nonneg_left (show (s:ℝ) ≤ t from h) (sq_nonneg B)
  have he := Q.line_fourth hm hk hK i _ hs hst hn
  rw [sequenceLaw,distribution_integral]
  simp only [scaledPath,ContinuousMap.coe_mk,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hB),mul_pow]
  unfold expect at *
  simp only [smul_eq_mul,mul_left_comm (Q.weightPath _ _) (B⁻¹^4),← mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ B⁻¹ ^4)) ?_
  exact le_of_eq (by field_simp)

theorem scaled_fourth (hm : ∀ i, Q.row M i = 0) (hk : ∀ i a, ‖M i a‖ ≤ K)
    (hK : 0 ≤ K) (i : S) (hB : 0 < B) (s t : Time T) :
    (∫ f, ‖f t - f s‖^4 ∂(Q.sequenceLaw (T := T) M i B : Measure C(Time T,E))) ≤
      288*K^4*dist t s ^2 := by
  rw [Subtype.dist_eq,Real.dist_eq,sq_abs]
  rcases le_total s t with h|h
  · exact Q.scaled_fourth_ordered hm hk hK i hB s t h
  · simp_rw [show ∀ f : C(Time T,E), ‖f t - f s‖ = ‖f s - f t‖ by intro f; rw [norm_sub_rev], ← neg_sub (s:ℝ) (t:ℝ), neg_sq]
    exact Q.scaled_fourth_ordered hm hk hK i hB t s h

end RenewableSelfRevision.Markov.Law
