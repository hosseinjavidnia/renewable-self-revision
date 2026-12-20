import RenewableSelfRevision.Markov.Moments
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section
namespace RenewableSelfRevision.Markov.Law
open Finset
variable {S A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : Law S A) {M : S → A → E} {K : ℝ}

def ramp (t : ℝ) := min 1 (max 0 t)

def line (M : S → A → E) (i : S) : List A → ℝ → E
  | [], _ => 0
  | a::w, t => ramp t • M i a + line M (Q.dest i a) w (t-1)

theorem line_continuous (M : S → A → E) (i : S) (w : List A) :
    Continuous (Q.line M i w) := by
  induction w generalizing i with
  | nil => exact continuous_const
  | cons a w ih =>
    have hc : Continuous ramp := continuous_const.min (continuous_const.max continuous_id)
    exact (hc.smul continuous_const).add ((ih _).comp (continuous_id.sub continuous_const))

theorem line_start (M : S → A → E) (i : S) (w : List A) {t : ℝ} (ht : t ≤ 0) :
    Q.line M i w t = 0 := by
  induction w generalizing i t with
  | nil => rfl
  | cons a w ih =>
    rw [line,ih _ (by linarith : t-1 ≤ 0)]
    simp [ramp,ht]

theorem line_at_nat (M : S → A → E) (i : S) (w : List A) (m : ℕ) :
    Q.line M i w m = Q.partialSum M i w m := by
  induction w generalizing i m with
  | nil => simp [line,partialSum,accumulated]
  | cons a w ih =>
    cases m with
    | zero => simp [line_start,partialSum,accumulated]
    | succ m =>
      rw [line,show ramp ((m+1:ℕ):ℝ) = 1 by
        unfold ramp; push_cast; simp [show (1:ℝ) ≤ m+1 by linarith [Nat.cast_nonneg (α := ℝ) m]]]
      rw [Nat.cast_succ,add_sub_cancel_right,ih,one_smul]
      rfl

theorem line_bound (hk : ∀ i a, ‖M i a‖ ≤ K) (hK : 0 ≤ K) (i : S) (w : List A)
    {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) :
    ‖Q.line M i w t - Q.line M i w s‖ ≤ K*(t-s) := by
  induction w generalizing i s t with
  | nil => simpa [line] using mul_nonneg hK (sub_nonneg.mpr h)
  | cons a w ih =>
    rw [line,line]
    have hr (x : ℝ) (hx : 0 ≤ x) : ramp x = min 1 x := by rw [ramp,max_eq_right hx]
    have ht := hs.trans h
    rw [hr s hs,hr t ht]
    rcases le_total t 1 with h1|h1
    · rw [min_eq_right h1,min_eq_right (h.trans h1),
        line_start _ _ _ _ (by linarith : t-1 ≤ 0),
        line_start _ _ _ _ (by linarith : s-1 ≤ 0),
        add_zero,add_zero,← sub_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h),
        mul_comm]
      exact mul_le_mul_of_nonneg_right (hk _ _) (sub_nonneg.mpr h)
    · rw [min_eq_left h1]
      rcases le_total 1 s with h2|h2
      · rw [min_eq_left h2, add_sub_add_left_eq_sub]
        simpa using ih (Q.dest i a) (sub_nonneg.mpr h2) (sub_le_sub_right h 1)
      · rw [min_eq_right h2,line_start _ _ _ _ (by linarith : s-1 ≤ 0),
          add_sub_add_comm,← sub_smul,sub_zero]
        have hv : ‖Q.line M (Q.dest i a) w (t-1)‖ ≤ K*(t-1) := by
          simpa [Q.line_start M (Q.dest i a) w (le_refl 0)] using
            ih (Q.dest i a) (le_refl 0) (sub_nonneg.mpr h1)
        refine le_trans (norm_add_le _ _) ?_
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h2)]
        linarith [mul_le_mul_of_nonneg_left (hk i a) (sub_nonneg.mpr h2)]

theorem line_floor (hk : ∀ i a, ‖M i a‖ ≤ K) (hK : 0 ≤ K) (i : S) (w : List A)
    {t : ℝ} (ht : 0 ≤ t) : ‖Q.line M i w t - Q.partialSum M i w ⌊t⌋₊‖ ≤ K := by
  rw [← line_at_nat]
  refine (Q.line_bound hk hK i w (Nat.cast_nonneg _) (Nat.floor_le ht)).trans ?_
  exact mul_le_of_le_one_right hK (by linarith [Nat.lt_floor_add_one t])

theorem fourth_sum (a b : ℝ) : (a+b)^4 ≤ 8*(a^4+b^4) := by
  nlinarith only [sq_nonneg ((a-b)*(a+b)),sq_nonneg ((a-b)^2)]

theorem line_fourth (hm : ∀ i, Q.row M i = 0) (hk : ∀ i a, ‖M i a‖ ≤ K) (hK : 0 ≤ K)
    (i : S) (N : ℕ) {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) (hn : ⌊t⌋₊ ≤ N) :
    Q.expect N i (fun w => ‖Q.line M i w t - Q.line M i w s‖^4) ≤ 288*K^4*(t-s)^2 := by
  have hd := sub_nonneg.mpr h
  rcases le_total (t-s) 1 with hv|hv
  · refine le_trans (Q.expect_mono (g := fun _ => (K*(t-s))^4) fun w _ =>
      pow_le_pow_left₀ (norm_nonneg _) (Q.line_bound hk hK i w hs h) 4) ?_
    rw [expect_const,mul_pow]
    have h2 := pow_le_one₀ hd hv (n := 2)
    nlinarith only [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ K^4*(t-s)^2),
      show 0 ≤ K^4*(t-s)^2 by positivity]
  let m := ⌊s⌋₊
  let n := ⌊t⌋₊ - m
  have he : m+n = ⌊t⌋₊ := Nat.add_sub_of_le (Nat.floor_mono h)
  have he' : m+n+(N-⌊t⌋₊) = N := by omega
  have h4 := Q.fourth_segment hm hk m n (N-⌊t⌋₊) i
  rw [he',he] at h4
  let F := fun w => ‖Q.partialSum M i w ⌊t⌋₊ - Q.partialSum M i w m‖
  have hbd (w) : ‖Q.line M i w t - Q.line M i w s‖ ≤ F w + 2*K := by
    have hu := Q.line_floor hk hK i w hs
    have ht := Q.line_floor hk hK i w (hs.trans h)
    rw [norm_sub_rev] at hu
    unfold F m
    linarith only [ht,hu,norm_sub_le_norm_sub_add_norm_sub (Q.line M i w t)
      (Q.partialSum M i w ⌊t⌋₊) (Q.line M i w s),
      norm_sub_le_norm_sub_add_norm_sub (Q.partialSum M i w ⌊t⌋₊)
      (Q.partialSum M i w ⌊s⌋₊) (Q.line M i w s)]
  refine le_trans (Q.expect_mono (g := fun w => F w ^ 4 * 8 + 128*K^4)
    (fun w _ => (pow_le_pow_left₀ (norm_nonneg _) (hbd w) 4).trans
      ((fourth_sum (F w) (2*K)).trans_eq (by ring)))) ?_
  rw [affine_expect]
  have hcast : (m:ℝ)+n = ⌊t⌋₊ := by exact_mod_cast he
  have hdn : (n:ℝ) ≤ 2*(t-s) := by
    have hms : s < m+1 := Nat.lt_floor_add_one s
    linarith [Nat.floor_le (hs.trans h)]
  have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hdn 2
  have h1 := pow_le_pow_left₀ zero_le_one hv 2
  unfold F
  linarith only [h4,mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ K^4),
    mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ K^4)]

end RenewableSelfRevision.Markov.Law
