import RenewableSelfRevision.Boundary.Kernel

noncomputable section
namespace RenewableSelfRevision.Boundary
open MeasureTheory Finset

variable {I S A O : Type*} [Fintype I] [MeasurableSpace S] [Fintype O]
    {F : Set S} {θ : I → ℝ} {g : S → I → ℝ} {z : ℝ} {Q : S → ℕ} {h : S → ℝ}

theorem measurable_price (hf : MeasurableSet F) (hg : ∀ i, Measurable (fun x => g x i))
    (hq : Measurable Q) (hh : Measurable h) :
    Measurable (weighted F θ g z Q h) :=
  (((Finset.measurable_sum _ fun i _ => measurable_const.mul (hg i)).exp.mul
    ((measurable_of_countable (fun n : ℕ => z^n)).comp hq)).mul hh).indicator hf

omit [MeasurableSpace S] in
theorem bounded_price {K : I → ℝ} {H : ℝ} (ht : 0 ≤ θ)
    (hg : ∀ x ∈ F, g x ≤ K) (hz : 0 < z) (hu : z ≤ 1) (hh : ∀ x ∈ F, h x ≤ H)
    (hn : ∀ x, 0 < h x) (hH : 0 ≤ H) (x : S) :
    ‖weighted F θ g z Q h x‖ ≤ Real.exp (∑ i, θ i * K i) * H := by
  rw [Real.norm_eq_abs,abs_of_nonneg (weighted_nonneg F θ g hz Q hn x)]
  by_cases hx : x ∈ F
  · rw [weighted,Set.indicator_of_mem hx]
    refine mul_le_mul ?_ (hh x hx) (hn x).le (Real.exp_pos _).le
    exact (mul_le_of_le_one_right (Real.exp_pos _).le
      (pow_le_one₀ hz.le hu)).trans (Real.exp_le_exp.mpr
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg x hx i) (ht i)))
  rw [weighted,Set.indicator_of_notMem hx]
  exact mul_nonneg (Real.exp_pos _).le hH

theorem price (E : Experiment A O S) (hf : MeasurableSet F) (hg : ∀ i, Measurable (fun x => g x i))
    (hq : Measurable Q) (hh : Measurable h) {K : I → ℝ} {H : ℝ} (ht : 0 ≤ θ)
    (hc : ∀ x ∈ F, g x ≤ K) (hz : 0 < z) (hu : z ≤ 1) (hr : ∀ x ∈ F, h x ≤ H)
    (hn : ∀ x, 0 < h x) (hH : 0 ≤ H)
    (n : ℕ) (y : History A O) (μ : Measure S) [IsFiniteMeasure μ] :
    let W := weighted F θ g z Q h
    IsGreatest {v | ∃ t : Tree A O n, (E.objective W).legal t y ∧
        (∫ x, W x ∂E.stopped t y μ) = v} ((E.objective W).relaxed n y μ) :=
  E.optimize _ (measurable_price hf hg hq hh) (bounded_price ht hc hz hu hr hn hH) n y μ

end RenewableSelfRevision.Boundary
