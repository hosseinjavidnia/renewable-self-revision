import RenewableSelfRevision.HistoricalGradientAudit.Conditioning

/- The second comparison in Proposition 20.16 orders the two bounds
themselves, in addition to either bound on survival. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalGradientAudit
open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped Classical
variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ m}
    {S : ℕ → Set Ω} {a : ℕ → ℝ}

theorem productAfterSum (ha : ∀ i, a i ∈ Icc (0:ℝ) 1) (n : ℕ) :
    1 - ∑ i ∈ range n, a i ≤ product a n := by
  induction n with
  | zero => simp [product]
  | succ n ih =>
    rw [sum_range_succ,product,prod_range_succ]
    have hn := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (ha n).2)
    have hp := mul_nonneg (sum_nonneg (s:=range n) (fun i _ => (ha i).1)) (ha n).1
    unfold product at hn
    linarith

theorem History.survivalChain (h : History F S) (hh : Bounded μ F S a)
    (ha : ∀ i, a i ∈ Icc (0:ℝ) 1) :
    (⨅ n, product a n) ≤ μ.real (⋂ n, S n) ∧
    (if Summable a then max 0 (1-∑' i, a i) else 0) ≤ ⨅ n, product a n := by
  refine ⟨h.infinite hh ha,le_ciInf fun n => ?_⟩
  have hp : 0 ≤ product a n := prod_nonneg fun i _ => sub_nonneg.mpr (ha i).2
  split
  next hs =>
    exact max_le hp ((sub_le_sub_left (hs.sum_le_tsum (range n) (fun i _ => (ha i).1)) 1).trans
      (productAfterSum ha n))
  next => exact hp
end RenewableSelfRevision.HistoricalGradientAudit
