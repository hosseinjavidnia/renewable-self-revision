import RenewableSelfRevision.Airy.Root

/-! Termwise geometric bounds and a certificate that the auxiliary
solution V has no zero between the target bracket and zero. -/
noncomputable section
namespace RenewableSelfRevision.Airy
open Filter Set Topology Real Finset

theorem remainder (k N : ℕ) (x : ℝ)
    (h : 2*|x|^3 ≤ (3*(N:ℝ)+k+2)*(3*N+k+3)) :
    |curve k x - ∑ i ∈ range N, term k x i| ≤ 2*|term k x N| := by
  let f (n : ℕ) := ‖term k x (n+N)‖
  have hf : Summable f := by
    simpa [f] using ((summable_nat_add_iff N).mpr (term_sum k x)).abs
  have he (n : ℕ) : f (n+1) ≤ 1/2 * f n := by
    unfold f
    rw [show n+1+N = n+N+1 by omega,term_next,norm_mul,mul_comm (1/2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [norm_div,norm_pow,Real.norm_eq_abs,Real.norm_of_nonneg (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    rw [one_mul,mul_comm _ (2:ℝ)]
    exact h.trans (mul_le_mul (by linarith [Nat.cast_nonneg (α:=ℝ) n])
      (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (by positivity) (by positivity))
  have hs := Summable.tsum_le_tsum he ((summable_nat_add_iff 1).mpr hf) (hf.mul_left _)
  rw [tsum_mul_left] at hs
  have hu : ∑' i, f i ≤ 2*f 0 := by linarith [hf.tsum_eq_zero_add]
  rw [curve,← (term_sum k x).sum_add_tsum_nat_add N,add_sub_cancel_left,←Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hf).trans (by simpa [f] using hu)

theorem polynomial_margin {t : ℝ} (ht' : t ≤ 13) :
    0 < 1-t/12 + t^2/504*(1-t/45) := by
  have hh : 3/5 ≤ 1-t/45 := by linarith
  have hu := mul_le_mul_of_nonneg_left hh (show 0 ≤ t^2/504 by positivity)
  have he : 0 < 1-t/12 + t^2/504*(3/5) := by
    nlinarith [sq_nonneg (t-13)]
  linarith

theorem V_negative {r : ℝ} (hr : 0 < r) (hr' : r ≤ 234/100) : V (-r) < 0 := by
  have hh : r^3 ≤ 13 := by
    exact (pow_le_pow_left₀ hr.le hr' 3).trans (by norm_num)
  have he := (abs_le.mp (remainder 1 3 (-r) (by
    rw [abs_neg,abs_of_pos hr]
    norm_num
    linarith))).2
  have hv : term 1 (-r) 3 = r^10/45360 := by norm_num [term,coef]; ring
  rw [hv,abs_of_nonneg (by positivity)] at he
  norm_num [sum_range_succ,term,coef] at he
  have hp := mul_pos hr (polynomial_margin hh)
  unfold V
  linarith

theorem negative_ratio : StrictAntiOn (fun t => U t/V t) (Ioo (-(234/100:ℝ)) 0) := by
  have hv (t : ℝ) (ht : t ∈ Ioo (-(234/100:ℝ)) 0) : V t < 0 := by
    simpa using V_negative (r:=-t) (neg_pos.mpr ht.2) (by linarith [ht.1])
  have hd (t : ℝ) (ht : t ∈ Ioo (-(234/100:ℝ)) 0) :
      HasDerivAt (fun s => U s/V s) (-1/(V t)^2) t := by
    refine ((dU t).div (dV t) (hv t ht).ne).congr_deriv ?_
    congr 1
    linarith [wronskian t]
  refine strictAntiOn_of_hasDerivWithinAt_neg (f':=fun t => -1/(V t)^2)
    (convex_Ioo _ _) (fun _ ht => (hd _ ht).continuousAt.continuousWithinAt)
    (fun _ ht => (hd _ (interior_subset ht)).hasDerivWithinAt) ?_
  intro t ht
  exact div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero (hv t (interior_subset ht)).ne)

end RenewableSelfRevision.Airy
