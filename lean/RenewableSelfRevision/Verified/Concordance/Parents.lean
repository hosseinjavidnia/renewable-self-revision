import RenewableSelfRevision.HistoricalTransitionAudit.Alternating

noncomputable section
namespace RenewableSelfRevision.ProcessConcordance
open Predictor MeasureTheory Set
open scoped ENNReal

/-- N counts completed daughters. The index j tags a parent at its
   generation. A nonexistent parent has zero daughters. Only the
   marginal count law on existence is needed for this calculation. -/
theorem parent_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 ≤ a)
    (N : Ω → ℕ) (Y : ℕ → Ω → ℕ)
    (mn : Measurable N) (my : ∀ j, Measurable (Y j))
    (off : ∀ j w, N w ≤ j → Y j w = 0)
    (law : ∀ j k, μ ({w | j < N w} ∩ {w | Y j w = k}) =
       μ {w | j < N w} * ENNReal.ofReal (poisson a k)) :
    (∫⁻ w, ∑' j, (Y j w : ℝ≥0∞) ∂μ) =
      (∫⁻ w, (N w : ℝ≥0∞) ∂μ) * ENNReal.ofReal a := by
  let S (j : ℕ) := {w | j < N w}
  have ms (j) : MeasurableSet (S j) := measurableSet_lt measurable_const mn
  have sm (w) : (N w : ℝ≥0∞) = ∑' j, (S j).indicator (fun _ => (1 : ℝ≥0∞)) w := by
    rw [tsum_eq_sum (s:=Finset.range (N w)) (fun j hj => indicator_of_notMem
      (show w ∉ S j from fun h => hj (Finset.mem_range.mpr h)) _)]
    rw [Finset.sum_congr rfl (g:=fun _ => (1:ℝ≥0∞)) (fun j hj =>
      indicator_of_mem (show w ∈ S j from Finset.mem_range.mp hj) _)]
    simp
  have one (j) : (∫⁻ w, (Y j w : ℝ≥0∞) ∂μ) = μ (S j) * ENNReal.ofReal a := by
    have split (w) : (Y j w : ℝ≥0∞) = ∑' k : ℕ,
        (S j ∩ {z | Y j z = k}).indicator (fun _ => (k : ℝ≥0∞)) w := by
      rw [tsum_eq_single (Y j w) (fun k hk =>
        indicator_of_notMem (fun h => hk h.2.symm) _)]
      by_cases hw : j < N w
      · exact (indicator_of_mem (show w ∈ S j ∩ {z | Y j z = Y j w} from ⟨hw,rfl⟩) (fun _ => (Y j w : ℝ≥0∞))).symm
      rw [indicator_of_notMem (fun h => hw h.1),off j w (le_of_not_gt hw),Nat.cast_zero]
    have hm (k) : MeasurableSet (S j ∩ {z | Y j z = k}) :=
      (ms j).inter ((my j) (measurableSet_singleton k))
    simp_rw [split]
    rw [lintegral_tsum (fun k => (measurable_const.indicator (hm k)).aemeasurable)]
    simp_rw [lintegral_indicator_const (hm _)]
    unfold S
    simp_rw [law]
    conv_rhs => rw [←(poisson_mean a).tsum_eq]
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun i => mul_nonneg (poisson_nn ha i) (Nat.cast_nonneg _)) (poisson_mean a).summable,
      ←ENNReal.tsum_mul_left]
    apply tsum_congr
    intro k
    rw [ENNReal.ofReal_mul (poisson_nn ha _),ENNReal.ofReal_natCast]
    ac_rfl
  rw [lintegral_tsum (f:=fun j w => (Y j w : ℝ≥0∞)) (fun j => (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞)) |>.comp (my j)).aemeasurable)]
  simp_rw [one,sm]
  rw [lintegral_tsum (fun j => (measurable_const.indicator (ms j)).aemeasurable)]
  simp_rw [lintegral_indicator_const (ms _),one_mul]
  rw [ENNReal.tsum_mul_right]

end RenewableSelfRevision.ProcessConcordance
