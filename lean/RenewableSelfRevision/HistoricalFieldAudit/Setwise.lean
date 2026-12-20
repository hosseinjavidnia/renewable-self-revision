import RenewableSelfRevision.HistoricalDynamics.Feedback
import Mathlib.MeasureTheory.Integral.Layercake

/-! Uniform setwise convergence produces an actual probability on an arbitrary measurable space. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldAudit
open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {E : Type*} [MeasurableSpace E]
  {p : ℕ → Measure E} [∀ n, IsProbabilityMeasure (p n)]

theorem probability_limit {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (h : ∀ s, MeasurableSet s → ∀ n k : ℕ, n ≤ k →
      |(p n).real s - (p k).real s| ≤ d n) :
    ∃ π : Measure E, IsProbabilityMeasure π ∧
      ∀ s, MeasurableSet s → Tendsto (fun n => (p n).real s) atTop (𝓝 (π.real s)) := by
  let L (s : Set E) := limUnder atTop (fun n => (p n).real s)
  have hc (s : Set E) (hs : MeasurableSet s) :
      Tendsto (fun n => (p n).real s) atTop (𝓝 (L s)) := by
    have H : CauchySeq (fun n => (p n).real s) := by
      refine Metric.cauchySeq_iff.mpr fun ε he => ?_
      obtain ⟨N,hN⟩ := eventually_atTop.1 (hd.eventually (gt_mem_nhds he))
      refine ⟨N,fun n hn k hk => ?_⟩
      rw [Real.dist_eq]
      rcases le_total n k with hh | hh
      · exact lt_of_le_of_lt (h s hs n k hh) (hN n hn)
      rw [abs_sub_comm]
      exact lt_of_le_of_lt (h s hs k n hh) (hN k hk)
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete H)
  have hL (s : Set E) (hs : MeasurableSet s) : 0 ≤ L s :=
    ge_of_tendsto (hc s hs) (Eventually.of_forall fun _ => measureReal_nonneg)
  have hu (s : Set E) (hs : MeasurableSet s) (n : ℕ) :
      |(p n).real s - L s| ≤ d n := by
    apply le_of_tendsto ((tendsto_const_nhds.sub (hc s hs)).abs)
    exact (eventually_ge_atTop n).mono fun k hh => h s hs n k hh
  have hz : L ∅ = 0 := tendsto_nhds_unique (hc _ .empty) (by simp)
  have h1 : L Set.univ = 1 := tendsto_nhds_unique (hc _ .univ) (by simp)
  have ha (s : ℕ → Set E) (hs : ∀ i, MeasurableSet (s i))
      (hsd : Pairwise (Function.onFun Disjoint s)) :
      ENNReal.ofReal (L (⋃ i, s i)) = ∑' i, ENNReal.ofReal (L (s i)) := by
    let B (I : Finset ℕ) := ⋃ i ∈ I, s i
    have hm (I) : MeasurableSet (B I) :=
      MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hs i
    have hb (I) : L (B I) = ∑ i ∈ I, L (s i) := by
      apply tendsto_nhds_unique (hc _ (hm I))
      have ht := tendsto_finset_sum I (fun i _ => hc (s i) (hs i))
      refine ht.congr' (Eventually.of_forall fun n => ?_)
      exact (measureReal_biUnion_finset (μ:=p n) (s:=I)
        (fun _ _ _ _ hij => hsd hij) (fun i _ => hs i)).symm
    have hlim : Tendsto (fun I => L (B I)) atTop (𝓝 (L (⋃ i, s i))) := by
      refine Metric.tendsto_nhds.mpr fun ε he => ?_
      obtain ⟨n,hn⟩ := (hd.eventually (gt_mem_nhds (show (0:ℝ) < ε/3 by positivity))).exists
      have hB : Monotone B := fun _ _ hIJ => Set.biUnion_subset_biUnion_left hIJ
      have heq : ⋃ I, B I = ⋃ i, s i := by
        ext x
        simp only [B,mem_iUnion]
        exact ⟨fun ⟨_,i,_,hx⟩ => ⟨i,hx⟩,fun ⟨i,hx⟩ => ⟨{i},i,by simp,hx⟩⟩
      have ht := tendsto_measure_iUnion_atTop (μ:=p n) hB
      rw [heq] at ht
      have hr := ENNReal.tendsto_toReal (measure_ne_top (p n) (⋃ i, s i)) |>.comp ht
      filter_upwards [Metric.tendsto_nhds.mp hr (ε/3) (by positivity)] with I hI
      change dist ((p n).real (B I)) ((p n).real (⋃ i, s i)) < ε/3 at hI
      rw [Real.dist_eq,abs_lt] at hI ⊢
      have h0 := abs_le.mp (hu (B I) (hm I) n)
      have h2 := abs_le.mp (hu (⋃ i, s i) (MeasurableSet.iUnion hs) n)
      constructor <;> linarith
    apply tendsto_nhds_unique (ENNReal.tendsto_ofReal hlim)
    refine (ENNReal.summable.hasSum (f:=fun i => ENNReal.ofReal (L (s i)))).congr' ?_
    exact Eventually.of_forall fun I => by
      simp only [hb,ENNReal.ofReal_sum_of_nonneg (fun i _ => hL (s i) (hs i))]
  let π := Measure.ofMeasurable (fun s _ => ENNReal.ofReal (L s)) (by simp [hz]) ha
  have hπ (s) (hs : MeasurableSet s) : π s = ENNReal.ofReal (L s) :=
    Measure.ofMeasurable_apply s hs
  refine ⟨π,⟨by rw [hπ _ .univ,h1,ENNReal.ofReal_one]⟩,fun s hs => ?_⟩
  rw [measureReal_def,hπ s hs,ENNReal.toReal_ofReal (hL s hs)]
  exact hc s hs

end RenewableSelfRevision.HistoricalFieldAudit
