import RenewableSelfRevision.TraceWalk.Strip
import RenewableSelfRevision.Markov.Excursions

/-! Portmanteau probability bounds with moving tolerances and arbitrary
countably based families of windows. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open Markov Markov.Law MeasureTheory Coefficient Filter Topology
open scoped Classical

variable {α Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
  {l : Filter α} [l.IsCountablyGenerated]
  {μ : ProbabilityMeasure Ω} {μn : α → ProbabilityMeasure Ω}
  {δ : α → ℝ} {J : Set (ℝ × Ω)} {c : ℝ}

theorem moving_lower (hμ : Tendsto μn l (𝓝 μ)) (hδ : Tendsto δ l (𝓝 0)) (hJ : IsOpen J)
    (hc : c < (μ : Measure Ω).real {w | (0,w) ∈ J}) :
    ∀ᶠ n in l, c < (μn n : Measure Ω).real {w | (δ n,w) ∈ J} := by
  by_cases hn : c < 0
  · exact Eventually.of_forall fun _ => hn.trans_le measureReal_nonneg
  apply eventually_iff_seq_eventually.mpr
  intro b hb
  have he := moving_open_lower (hμ.comp hb) (hδ.comp hb) hJ
  have hh : ENNReal.ofReal c < (μ : Measure Ω) {w | (0,w) ∈ J} :=
    (ENNReal.ofReal_lt_iff_lt_toReal (le_of_not_gt hn) (measure_ne_top _ _)).mpr hc
  filter_upwards [eventually_lt_of_lt_liminf (hh.trans_le he)] with k hk
  exact (ENNReal.ofReal_lt_iff_lt_toReal (le_of_not_gt hn) (measure_ne_top _ _)).mp hk

theorem moving_upper (hμ : Tendsto μn l (𝓝 μ)) (hδ : Tendsto δ l (𝓝 0)) (hJ : IsClosed J)
    (hc : (μ : Measure Ω).real {w | (0,w) ∈ J} < c) :
    ∀ᶠ n in l, (μn n : Measure Ω).real {w | (δ n,w) ∈ J} < c := by
  have he (ν : ProbabilityMeasure Ω) (r : ℝ) :
      (ν : Measure Ω).real {w | (r,w) ∈ Jᶜ} =
        1 - (ν : Measure Ω).real {w | (r,w) ∈ J} := by
    have hm : MeasurableSet {w | (r,w) ∈ J} :=
      hJ.measurableSet.preimage (measurable_const.prodMk measurable_id)
    exact (measureReal_compl (μ:=(ν : Measure Ω)) hm).trans (by rw [measureReal_univ_eq_one])
  have hh := moving_lower hμ hδ hJ.isOpen_compl (c:=1-c) (by rw [he]; linarith)
  filter_upwards [hh] with k hk
  rw [he] at hk
  linarith

variable {S A : Type*} [Fintype A] (Q : Law S A) (s : S) (n : ℕ) (P : List A → Prop)

theorem probability_bounds : Q.probability n s P ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · rw [← Q.expect_const n s (0:ℝ)]
    exact Q.expect_mono fun _ _ => by split <;> norm_num
  · rw [← Q.expect_const n s (1:ℝ)]
    exact Q.expect_mono fun _ _ => by split <;> norm_num

end RenewableSelfRevision.TraceWalk
