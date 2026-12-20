import RenewableSelfRevision.Robin.Recurrence
import RenewableSelfRevision.Robin.Barrier

/-! A single comparison handles the upper estimate and the negative of
the lower estimate. A function for the second estimate may change sign. -/
noncomputable section
namespace RenewableSelfRevision.Robin
open Filter Real Topology Set RobinPass

theorem clip {f : ℝ → ℝ} {d : ℝ} (hc : Continuous f)
    (hf : HasDerivAt f d 0) (hd : d < 0) (hk : 0 < f 1) :
    ∀ᶠ N : ℝ in atTop,
      (∀ y ∈ Ico (-(1/N)) 0, f 0 ≤ f y) ∧ (∀ y ∈ Ioc 1 (1+1/N), 0 ≤ f y) := by
  have he : ∀ᶠ y in 𝓝[<] (0:ℝ), f 0 ≤ f y := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp hf).eventually_lt_const hd
    filter_upwards [h.filter_mono (nhdsLT_le_nhdsNE _), self_mem_nhdsWithin] with y hy hy'
    simp only [zero_add,smul_eq_mul] at hy
    exact le_of_not_gt (fun hn => hy.not_ge (mul_nonneg_of_nonpos_of_nonpos
      (inv_nonpos.mpr (le_of_lt hy')) (sub_nonpos.mpr hn.le)))
  obtain ⟨l,hl,hl'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp he
  obtain ⟨r,hr,hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (((hc.tendsto 1).eventually_const_lt hk).filter_mono (nhdsWithin_le_nhds (s := Ioi 1)))
  have ht := tendsto_id.const_div_atTop (1:ℝ)
  filter_upwards [ht.neg.eventually_const_lt (show l < -0 by simpa using (show l < 0 from hl)),
      (ht.const_add 1).eventually_lt_const (show 1+0 < r by simpa using (show 1 < r from hr))]
    with N hn hn'
  exact ⟨fun _ h => hl' ⟨hn.trans_le h.1,h.2⟩,
    fun _ h => le_of_lt (hr' ⟨h.1,h.2.trans_lt hn'⟩)⟩

theorem compare {b N d v : ℝ} {f : ℝ → ℝ} (hN : 0 < N) (hd : 0 < d)
    (hf : ∀ x ∈ Icc 0 1, v ≤ f x)
    (hl : ∀ y ∈ Ico (-(1/N)) 0, f 0 ≤ f y) (hr : ∀ y ∈ Ioc 1 (1+1/N), 0 ≤ f y)
    (he : ∀ x, exp (b/N)*f (x+1/N) + exp (-b/N)*f (x-1/N) = 2*d*f x)
    (n : ℕ) (x : ℝ) (hx : x ∈ Icc 0 1) :
    v * massAt b N n x ≤ d^n * f x := by
  induction n generalizing x with
  | zero => simpa [massAt_zero hN hx.2] using hf x hx
  | succ n ih =>
    have step (y : ℝ) (hy : y ∈ Icc (-(1/N)) (1+1/N)) :
        v * massAt b N n (max 0 y) ≤ d^n * f y := by
      by_cases h : y < 0
      · rw [max_eq_left h.le]
        exact (ih 0 ⟨le_rfl, zero_le_one⟩).trans
          (mul_le_mul_of_nonneg_left (hl y ⟨hy.1,h⟩) (pow_pos hd _).le)
      rw [max_eq_right (not_lt.mp h)]
      rcases le_or_gt y 1 with hy1|hy1
      · exact ih y ⟨not_lt.mp h,hy1⟩
      rw [massAt_fail hN hy1,mul_zero]
      exact mul_nonneg (pow_pos hd _).le (hr y ⟨hy1,hy.2⟩)
    have h : 0 < 1/N := by positivity
    have hu := step (x+1/N) ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hlw := step (x-1/N) ⟨by linarith [hx.1],by linarith [hx.2]⟩
    rw [massAt_succ hN hx.2,pow_succ]
    have e := he x
    linear_combination exp (b/N)/2 * hu + exp (-b/N)/2 * hlw + d^n/2 * e

end RenewableSelfRevision.Robin
