import RenewableSelfRevision.Learning.Gradient

open Set Real

noncomputable section

namespace RenewableSelfRevision.Learning

theorem conditional_error {a b x y c d : ℝ} (hb : |b| ≤ y)
    (hc : |a-b| ≤ c) (hd : |x-y| ≤ c) (hx : d ≤ x) (h : 0 < d) (hy : 0 < y) :
    |a/x-b/y| ≤ 2*c/d := by
  have hp := h.trans_le hx
  have h0 := (abs_nonneg _).trans hc
  have hi : |b/y| ≤ 1 := by rw [abs_div,abs_of_pos hy, div_le_one hy]; exact hb
  have hh : |a-b + b/y * (y-x)| ≤ 2*c := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_sub_comm y x, two_mul]
    exact add_le_add hc ((mul_le_mul_of_nonneg_right hi (abs_nonneg _)).trans (by simpa))
  rw [show a/x-b/y = (a-b+b/y*(y-x))/x by field_simp; ring, abs_div, abs_of_pos hp]
  exact div_le_div₀ (by positivity) hh h hx

variable {I : Type*} [Fintype I]

theorem sum_quotient (f : I → ℝ) (a : ℝ) : (∑ i, f i/a) = (∑ i, f i)/a := by
  simp only [div_eq_mul_inv,Finset.sum_mul]

theorem sum_weights (u : ℝ) (q : I → ℝ) (hq : 0 < ∑ i,q i) :
    (∑ i, weights u q i) = u := by
  rw [show (∑ i, weights u q i) = (u*∑ i,q i)/∑ i,q i by
    simp [weights, sum_quotient, ← Finset.mul_sum]]
  exact mul_div_cancel_right₀ _ hq.ne'

theorem normalized_error {a b : I → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hA : 0 < ∑ i, a i) (hB : 0 < ∑ i, b i)
    {u v e d : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (h : |u-v| ≤ e) (hδ : (∑ i, |a i-b i|) ≤ d) :
    (∑ i, |weights u a i - weights v b i|) ≤ e + 2*d/(∑ i, a i) := by
  let A := ∑ i,a i
  let B := ∑ i,b i
  have h1 : |A-B| ≤ d := by
    unfold A B
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans hδ
  have h2 : ∀ i, |weights u a i - weights v b i| ≤
      |a i - b i|/A + b i/B * (d/A + e) := by
    intro i
    have hc : |u*(a i-b i)/A| ≤ |a i-b i|/A := by
      rw [abs_div, abs_mul, abs_of_nonneg hu, abs_of_pos hA]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) hu') hA.le
    have ht : |u*(B-A)/A| ≤ d/A := by
      rw [abs_div, abs_mul, abs_of_nonneg hu, abs_of_pos hA, abs_sub_comm B A]
      exact div_le_div_of_nonneg_right
        ((mul_le_of_le_one_left (abs_nonneg _) hu').trans h1) hA.le
    have hi : weights u a i - weights v b i =
        u*(a i-b i)/A + b i/B * (u*(B-A)/A+(u-v)) := by
      unfold weights A B
      field_simp
      ring
    rw [hi]
    refine (abs_add_le _ _).trans (add_le_add hc ?_)
    rw [abs_mul, abs_of_nonneg (div_nonneg (hb i) hB.le)]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ht h))
      (div_nonneg (hb i) hB.le)
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => h2 i).trans ?_
  rw [Finset.sum_add_distrib, sum_quotient, ← Finset.sum_mul, sum_quotient,
      div_self hB.ne',one_mul]
  have hi := div_le_div_of_nonneg_right hδ hA.le
  unfold A
  rw [mul_div_assoc 2 d]
  linarith



theorem recomputed_gradient {a b J K : I → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hA : 0 < ∑ i,a i) (hB : 0 < ∑ i,b i)
    {u v e d D M : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (h : |u-v| ≤ e)
    (hδ : (∑ i, |a i-b i|) ≤ d) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hK : ∀ i, |K i-J i| ≤ D) (hJ : ∀ i, |J i| ≤ M) :
    |gradient (weights u a) K - gradient (weights v b) J| ≤ D + M*(e+2*d/(∑ i,a i)) := by
  refine (abs_sub_le _ (gradient (weights u a) J) _).trans (add_le_add ?_ ?_)
  · refine (weighted_error (weights u a) J K (fun _ => D)
      (fun i => div_nonneg (mul_nonneg hu (ha i)) hA.le) hK).trans ?_
    rw [← Finset.sum_mul,sum_weights _ _ hA]
    exact mul_le_of_le_one_left hD hu'
  rw [gradient,gradient,neg_sub_neg,abs_sub_comm,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (normalized_error hb hA hB hu hu' h hδ) hM))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sub_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hJ i) (abs_nonneg _)

theorem detent_move {s q a b : ℝ} (hs : |s| = 1) (hb : 0 < s*b) (ha : |a/b| < 1/10)
    (hq : 0 < q) :
    let α := 2*q/max |a| |b|
    0 < α ∧ s*q-α*b = -s*q ∧ (α*a)^2+(α*b)^2 < ((9/4)*q)^2 ∧
    99/100*(a^2+b^2) < b^2 := by
  have hn : b ≠ 0 := by intro h; rw [h,mul_zero] at hb; exact lt_irrefl _ hb
  have hp := abs_pos.mpr hn
  rw [abs_div,div_lt_iff₀ hp] at ha
  dsimp only
  rw [max_eq_right (by linarith : |a| ≤ |b|)]
  have he : |b| = s*b := by simpa [abs_mul,hs] using abs_of_pos hb
  have hsq : a^2 < b^2/100 := by
    have hh := pow_lt_pow_left₀ ha (abs_nonneg a) (by decide : 2 ≠ 0)
    rw [sq_abs,mul_pow,sq_abs] at hh
    linarith
  refine ⟨by positivity,?_,?_,by linarith [sq_pos_of_ne_zero hn]⟩
  · have hs' : s^2=1 := by rw [← sq_abs,hs,one_pow]
    have hsn : s ≠ 0 := by intro h; simp [h] at hs
    rw [he]
    field_simp
    nlinarith
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_pow,div_pow,← add_div,sq_abs,
    div_lt_iff₀ (sq_pos_of_ne_zero hn)]
  nlinarith only [mul_lt_mul_of_pos_left hsq (sq_pos_of_pos hq),
    mul_pos (sq_pos_of_pos hq) (sq_pos_of_ne_zero hn)]


end RenewableSelfRevision.Learning

