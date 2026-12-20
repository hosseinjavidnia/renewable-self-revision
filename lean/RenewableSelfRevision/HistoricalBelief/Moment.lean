import RenewableSelfRevision.HistoricalBelief.Exit

noncomputable section
namespace RenewableSelfRevision.HistoricalBelief
open MeasureTheory Filter Topology
open scoped ENNReal Classical

namespace Hit
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : ℕ → Set Ω) (f : ℕ → ℝ)

def charged (ω : Ω) : ℝ≥0∞ :=
  ∑' i : ℕ,(H i).indicator (fun _ => ((i:ℝ≥0∞)+1)) ω

theorem cdf (hd : Pairwise (Function.onFun Disjoint H)) (hm : ∀ i, MeasurableSet (H i))
    (hf : ∀ i, μ.real (H i) = f i) (n : ℕ) :
    μ.real (⋃ i ∈ Finset.range n,H i) = ∑ i ∈ Finset.range n,f i := by
  rw [measureReal_biUnion_finset (fun _ _ _ _ h => hd h) (fun i _ => hm i)]
  simp [hf]

omit [IsProbabilityMeasure μ] in
theorem conditional (hd : Pairwise (Function.onFun Disjoint H)) (hm : ∀ i, MeasurableSet (H i))
    (hf : ∀ i, μ (H i) = ENNReal.ofReal (f i)) {p : ℝ} (hp : 0 < p)
    (ht : HasSum f p) (hn : ∀ i,0 ≤ f i) :
    μ (⋃ i,H i) = ENNReal.ofReal p ∧ 0 < μ (⋃ i,H i) ∧
    (∫⁻ ω,charged H ω ∂μ) / μ (⋃ i,H i) =
      (∑' i : ℕ,((i:ℝ≥0∞)+1)*ENNReal.ofReal (f i))/ENNReal.ofReal p := by
  have he : μ (⋃ i,H i) = ENNReal.ofReal p := by
    rw [measure_iUnion hd hm,←ht.tsum_eq,ENNReal.ofReal_tsum_of_nonneg hn ht.summable]
    exact tsum_congr hf
  refine ⟨he,by rw [he];exact ENNReal.ofReal_pos.mpr hp,?_⟩
  rw [he]
  unfold charged
  rw [lintegral_tsum (f:=fun i => (H i).indicator (fun _ => (i:ℝ≥0∞)+1))
    (fun n => (measurable_const.indicator (hm n)).aemeasurable)]
  apply congrArg (· / ENNReal.ofReal p)
  apply tsum_congr
  intro i
  rw [lintegral_indicator (hm i),setLIntegral_const,hf]

end Hit

theorem blocks {m : ℕ} (hm : 0 < m) {p : ℕ → ℝ} {β : ℝ}
    (hb : 0 < β) (hu : β ≤ 1) (ha : Antitone p)
    (hz : p 0=1) (hn : ∀ i,0 ≤ p i)
    (h : ∀ i,p ((i+1)*m) ≤ p (i*m)*(1-β)) :
    (∀ i,p (i*m) ≤ (1-β)^i) ∧ Summable p ∧ ∑' i,p i ≤ m/β := by
  obtain ⟨hg,_,hs,ht⟩ := HistoricalDynamics.conditionalWindows (p:=fun i => p (i*m))
    hb hu (by simpa) (fun _ => hn _) h
  have hi (n : ℕ) : ∑ j ∈ Finset.range (n*m),p j ≤
      m*∑ i ∈ Finset.range n,p (i*m) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul,Finset.sum_range_add,Finset.sum_range_succ,mul_add]
      apply add_le_add ih
      apply (Finset.sum_le_sum (g:=fun _ => p (n*m))
        (fun i _ => ha (Nat.le_add_right (n*m) i))).trans_eq
      simp
  have hc (n : ℕ) : ∑ j ∈ Finset.range n,p j ≤ m/β := by
    have hh := Nat.le_mul_of_pos_right n hm
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hh)
      (fun i _ _ => hn i)).trans
    apply (hi n).trans
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left ((hs.sum_le_tsum _ (fun i _ => hn _)).trans ht)
      (Nat.cast_nonneg _)
  have he := summable_of_sum_range_le hn hc
  exact ⟨hg,he,le_of_tendsto' he.hasSum.tendsto_sum_nat hc⟩

end RenewableSelfRevision.HistoricalBelief
