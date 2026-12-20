import RenewableSelfRevision.Markov.PathMeasure
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
namespace RenewableSelfRevision.Markov.Law
open Finset MeasureTheory Real
open scoped InnerProductSpace

variable {S A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : Law S A) {M : S → A → E} {K : ℝ}

theorem tilt_row (hm : ∀ i, Q.row M i = 0)
    (g : E →L[ℝ] ℝ) (i : S) (hK : K ≤ 1) (hk : ∀ a, |g (M i a)| ≤ K) :
    (∑ a, Q.p i a * exp (g (M i a))) ≤ exp (K^2) := by
  have hz : ∑ a, Q.p i a * g (M i a) = 0 := by
    have hh := congrArg g (hm i)
    simpa [row,map_sum] using hh
  calc
    _ ≤ ∑ a, Q.p i a * ((K^2+1) + g (M i a)) := by
      refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (Q.nn _ _)
      have he := (abs_le.mp (abs_exp_sub_one_sub_id_le ((hk a).trans hK))).2
      have hb := pow_le_pow_left₀ (abs_nonneg _) (hk a) 2
      rw [sq_abs] at hb
      linarith
    _ = K^2+1 := by rw [show (∑ a, Q.p i a * (K^2+1 + g (M i a))) =
      (∑ a, Q.p i a * (K^2+1)) + ∑ a, Q.p i a * g (M i a) by
        simp only [mul_add,sum_add_distrib],hz,add_zero,← sum_mul,Q.total,one_mul]
    _ ≤ _ := add_one_le_exp _

theorem tilt_paths (hm : ∀ i, Q.row M i = 0)
    (g : E →L[ℝ] ℝ) (hK : K ≤ 1) (hk : ∀ i a, |g (M i a)| ≤ K)
    (n : ℕ) (i : S) :
    Q.expect n i (fun v => exp (g (Q.accumulated M i v))) ≤ exp (n*K^2) := by
  induction n generalizing i with
  | zero => simp [expect_zero,accumulated]
  | succ n ih =>
    rw [expect_succ]
    calc
      _ ≤ ∑ a, Q.p i a * (exp (g (M i a)) * exp (n*K^2)) := by
        refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (Q.nn _ _)
        have h := mul_le_mul_of_nonneg_left (ih (Q.dest i a)) (exp_pos (g (M i a))).le
        simp only [accumulated,map_add,exp_add,expect,smul_eq_mul,mul_sum] at h ⊢
        simpa only [mul_left_comm (Q.weightPath _ _) (exp (g (M i a)))] using h
      _ = (∑ a, Q.p i a * exp (g (M i a))) * exp (n*K^2) := by
        rw [sum_mul]
        simp only [mul_assoc]
      _ ≤ exp (K^2)*exp (n*K^2) := mul_le_mul_of_nonneg_right
        (Q.tilt_row hm g i hK (hk i)) (exp_pos _).le
      _ = _ := by rw [← exp_add]; push_cast; ring_nf

theorem line_after (M : S → A → E) (i : S) (v : List A) {t : ℝ}
    (ht : (v.length:ℝ) ≤ t) : Q.line M i v t = Q.accumulated M i v := by
  induction v generalizing i t with
  | nil => rfl
  | cons a v ih =>
    simp only [List.length_cons,Nat.cast_succ] at ht
    have h : 1 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) v.length]
    rw [line,accumulated,show ramp t = 1 by rw [ramp,min_eq_left (h.trans (le_max_right ..))],
      one_smul,ih _ (by linarith : (v.length:ℝ) ≤ t-1)]

theorem full_endpoint (M : S → A → E) (i : S) {T : ℝ} (hT : 0 ≤ T) (B : ℝ)
    {v : List A} (h : v.length = horizon T B) :
    Q.scaledPath M i T B v ⟨T,hT,le_refl _⟩ = B⁻¹ • Q.accumulated M i v := by
  change B⁻¹ • Q.line M i v (B^2*T) = _
  rw [line_after Q M i v (by rw [h]; exact Nat.floor_le (by positivity))]

variable {T : ℝ} [MeasurableSpace C(Time T,E)] [BorelSpace C(Time T,E)]

theorem endpoint_bound (hm : ∀ i, Q.row M i = 0) (g : E →L[ℝ] ℝ)
    (hT : 0 ≤ T) {B : ℝ} (hB : 0 < B) (hK : K ≤ B) (hk : ∀ i a, |g (M i a)| ≤ K)
    (i : S) :
    (∫ w, exp (g (w ⟨T,hT,le_refl _⟩))
      ∂(Q.sequenceLaw (T := T) M i B : Measure C(Time T,E))) ≤ exp (T*K^2) := by
  let z := B⁻¹ • g
  have h (s a) : |z (M s a)| ≤ B⁻¹*K := by
    simp only [z,ContinuousLinearMap.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hB)]
    exact mul_le_mul_of_nonneg_left (hk s a) (by positivity)
  have he := Q.tilt_paths hm z (by rw [inv_mul_le_iff₀ hB, mul_one]; exact hK)
    h (horizon T B) i
  rw [sequenceLaw,distribution_integral]
  refine le_trans (le_of_eq (Q.expect_congr (g := fun w => exp (z (Q.accumulated M i w)))
    (fun w hw _ => ?_))) (he.trans ?_)
  · rw [full_endpoint Q M i hT B hw,map_smul]
    rfl
  · apply exp_le_exp.mpr
    have hn : (horizon T B:ℝ) ≤ B^2*T := Nat.floor_le (by positivity)
    refine (mul_le_mul_of_nonneg_right hn (sq_nonneg _)).trans_eq ?_
    field_simp

end RenewableSelfRevision.Markov.Law
