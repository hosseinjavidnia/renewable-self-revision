import RenewableSelfRevision.Markov.History

noncomputable section
namespace RenewableSelfRevision.Markov.Law
open Finset
open scoped InnerProductSpace
variable {S A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : Law S A) {M : S → A → E} {K : ℝ}

theorem fourth_local (x y : E) (hk : ‖y‖ ≤ K) :
    ‖x+y‖^4 ≤ ‖x‖^4 + 4*‖x‖^2 * ⟪x,y⟫_ℝ + (10*‖x‖^2*K^2 + 2*K^4) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) x y) 2
  rw [Real.norm_eq_abs,sq_abs,mul_pow] at h
  have hk2 := pow_le_pow_left₀ (norm_nonneg _) hk 2
  have hk4 := pow_le_pow_left₀ (norm_nonneg _) hk 4
  have hxy := mul_le_mul_of_nonneg_left hk2 (sq_nonneg ‖x‖)
  rw [show ‖x+y‖^4 = (‖x+y‖^2)^2 by ring,norm_add_sq_real]
  nlinarith only [h,hk4,hxy,sq_nonneg (2*⟪x,y⟫_ℝ-‖y‖^2)]

theorem affine_bound (hm : ∀ i, Q.row M i = 0)
    (i : S) (x : E) {f : A → ℝ} (c d : ℝ)
    (h : ∀ a, f a ≤ c + d * ⟪x,M i a⟫_ℝ) : ∑ a, Q.p i a * f a ≤ c := by
  have he := Q.row_inner M x i
  rw [hm,inner_zero_right] at he
  refine le_trans (sum_le_sum (s := univ) (fun a _ => mul_le_mul_of_nonneg_left (h a)
    (Q.nn i a))) ?_
  simp_rw [mul_add,mul_left_comm (Q.p i _) d,sum_add_distrib,← sum_mul,← mul_sum,
    Q.total,← he]
  simp

theorem affine_expect (f : List A → ℝ) (n : ℕ) (i : S) (c d : ℝ) :
    Q.expect n i (fun w => f w * c + d) = Q.expect n i f * c + d := by
  rw [expect_add, expect_const]
  unfold expect
  simp only [smul_eq_mul,sum_mul,mul_assoc]

theorem second_total (hm : ∀ i, Q.row M i = 0) (hk : ∀ i a, ‖M i a‖ ≤ K)
    (n : ℕ) (i : S) :
    Q.expect n i (fun w => ‖Q.accumulated M i w‖^2) ≤ n * K^2 := by
  induction n with
  | zero => simp [expect_zero,accumulated]
  | succ n ih =>
    rw [expect_end]
    calc
      _ ≤ Q.expect n i (fun w => ‖Q.accumulated M i w‖^2 * 1 + K^2) := by
        apply Q.expect_mono
        intro w _
        simp only [accumulated_append,accumulated,add_zero,smul_eq_mul]
        apply Q.affine_bound hm _ (Q.accumulated M i w) _ 2
        intro a
        rw [norm_add_sq_real]
        linarith [pow_le_pow_left₀ (norm_nonneg _) (hk (Q.last i w) a) 2]
      _ ≤ _ := by
        rw [affine_expect]
        push_cast
        linarith only [ih]

theorem fourth_total (hm : ∀ i, Q.row M i = 0) (hk : ∀ i a, ‖M i a‖ ≤ K)
    (n : ℕ) (i : S) :
    Q.expect n i (fun w => ‖Q.accumulated M i w‖^4) ≤ 5 * n^2 * K^4 := by
  induction n with
  | zero => simp [expect_zero,accumulated]
  | succ n ih =>
    rw [expect_end]
    calc
      _ ≤ Q.expect n i (fun w => ‖Q.accumulated M i w‖^4 +
          (‖Q.accumulated M i w‖^2 * (10*K^2) + 2*K^4)) := by
        apply Q.expect_mono
        intro w _
        simp only [accumulated_append,accumulated,add_zero,smul_eq_mul]
        apply Q.affine_bound hm _ (Q.accumulated M i w) _ (4*‖Q.accumulated M i w‖^2)
        intro a
        linarith only [fourth_local (Q.accumulated M i w) _ (hk (Q.last i w) a)]
      _ ≤ _ := by
        rw [expect_add,affine_expect]
        push_cast
        linarith only [ih,mul_le_mul_of_nonneg_right (Q.second_total hm hk n i)
          (by positivity : 0 ≤ 10*K^2), show 0 ≤ K^4 by positivity]

def partialSum (M : S → A → E) (i : S) (w : List A) (m : ℕ) :=
  Q.accumulated M i (w.take m)

theorem fourth_segment (hm : ∀ i, Q.row M i = 0) (hk : ∀ i a, ‖M i a‖ ≤ K)
    (m n k : ℕ) (i : S) :
    Q.expect (m+n+k) i (fun w => ‖Q.partialSum M i w (m+n) - Q.partialSum M i w m‖^4)
      ≤ 5 * n^2 * K^4 := by
  let f := fun w => ‖Q.accumulated M i w - Q.partialSum M i w m‖^4
  have h (w : List A) :
      ‖Q.partialSum M i w (m+n) - Q.partialSum M i w m‖^4 = f (w.take (m+n)) := by
    simp [f,partialSum,List.take_take]
  simp_rw [h]
  rw [expect_prefix,expect_split]
  refine le_trans ?_ (Q.expect_const m i (5*(n:ℝ)^2*K^4)).le
  apply Q.expect_mono
  intro v hv
  refine le_trans ?_ (Q.fourth_total hm hk n (Q.last i v))
  exact le_of_eq (Q.expect_congr fun w _ _ => by
    simp [f,partialSum,accumulated_append,← hv])

end RenewableSelfRevision.Markov.Law
