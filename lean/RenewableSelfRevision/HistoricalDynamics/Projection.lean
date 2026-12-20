import RenewableSelfRevision.HistoricalDynamics.Entrance
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

noncomputable section
namespace RenewableSelfRevision.HistoricalDynamics
open Set Filter Topology MeasureTheory
open scoped ENNReal

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {b : ℝ≥0∞}

omit [MetricSpace X] [BorelSpace X] [IsFiniteMeasure μ] in
/-- Truncate one Baire coordinate while preserving a strict outer-mass lower bound. -/
theorem pruneOne (f : (ℕ → ℕ) → X) (s : Set (ℕ → ℕ)) (n : ℕ)
    (h : b < μ (f '' s)) : ∃ k : ℕ, b < μ (f '' (s ∩ {x | x n ≤ k})) := by
  let A (k : ℕ) := f '' (s ∩ {x | x n ≤ k})
  have hm : Monotone A := by
    intro k j hk
    exact image_mono (fun x hx => ⟨hx.1, le_trans hx.2 hk⟩)
  have he : f '' s = ⋃ k, A k := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact mem_iUnion.mpr ⟨x n,x,⟨hx,le_refl (x n)⟩,rfl⟩
    · intro hy
      obtain ⟨k,x,hx,rfl⟩ := mem_iUnion.mp hy
      exact ⟨x,hx.1,rfl⟩
  rw [he,hm.measure_iUnion,lt_iSup_iff] at h
  exact h

theorem compactCodes (f : (ℕ → ℕ) → X) (hf : Continuous f)
    (h : b < μ (Set.range f)) : ∃ C : Set (ℕ → ℕ), IsCompact C ∧ b ≤ μ (f '' C) := by
  let Good := {s : Set (ℕ → ℕ) // b < μ (f '' s)}
  let k (i : ℕ) (s : Good) := Classical.choose (pruneOne f s.val i s.property)
  let step (i : ℕ) (s : Good) : Good := ⟨s.val ∩ {x | x i ≤ k i s},
    Classical.choose_spec (pruneOne f s.val i s.property)⟩
  let s : ℕ → Good := Nat.rec (motive := fun _ => Good)
    ⟨Set.univ,by simpa using h⟩ step
  let u (i : ℕ) := k i (s i)
  have hd : Antitone (fun i => (s i).val) :=
    antitone_nat_of_succ_le (fun _ _ hx => hx.1)
  have hlim (i n : ℕ) (hn : i < n) (x : ℕ → ℕ) (hx : x ∈ (s n).val) : x i ≤ u i :=
    (hd (show i + 1 ≤ n from hn) hx).2
  let C := Set.univ.pi (fun i => Iic (u i))
  have hc : IsCompact C := isCompact_univ_pi (fun i => (finite_Iic _).isCompact)
  refine ⟨C,hc,?_⟩
  let F (i : ℕ) := closure (f '' (s i).val)
  have hm : Antitone F := fun _ _ hle => closure_mono (image_mono (hd hle))
  have hmass : b ≤ μ (⋂ i, F i) :=
    ge_of_tendsto (tendsto_measure_iInter_atTop
      (fun i => isClosed_closure.measurableSet.nullMeasurableSet) hm
      ⟨0,measure_ne_top _ _⟩) (Eventually.of_forall fun i =>
        (s i).property.le.trans (measure_mono subset_closure))
  refine hmass.trans (measure_mono ?_)
  intro x hx
  have hw (i : ℕ) : ∃ a ∈ (s i).val, dist (f a) x < 1 / ((i:ℝ)+1) := by
    obtain ⟨_,⟨a,ha,rfl⟩,hdist⟩ := Metric.mem_closure_iff.mp
      (mem_iInter.mp hx i) (1 / ((i:ℝ)+1)) (by positivity)
    exact ⟨a,ha,by rw [dist_comm]; exact hdist⟩
  choose a ha ht using hw
  have hv : Tendsto (f ∘ a) atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun i => (ht i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  let a' (n i : ℕ) := min (a n i) (u i)
  obtain ⟨z,hz,φ,hφ,hz'⟩ := hc.tendsto_subseq
    (x := a') (fun n i _ => min_le_right (a n i) (u i))
  have hz'' : Tendsto (a ∘ φ) atTop (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro i
    refine (tendsto_pi_nhds.mp hz' i).congr' ?_
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop i)] with n hn
    exact min_eq_left (hlim i (φ n) hn _ (ha _))
  exact ⟨z,hz,tendsto_nhds_unique ((hf.tendsto z).comp hz'') (hv.comp hφ.tendsto_atTop)⟩

/-- Borel visit graph in a Polish history space. Project onto the path
coordinate. This only uses the ordinary finite Borel law of paths. -/
theorem compactProjection [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (p : Y → X) (hp : Continuous p)
    {A : Set Y} (hA : MeasurableSet A) (h : b < μ (p '' A)) :
    ∃ C ⊆ A, IsCompact C ∧ b ≤ μ (p '' C) := by
  have hg := hA.analyticSet
  rw [AnalyticSet] at hg
  rcases hg with rfl | ⟨f,hf,rfl⟩
  · simp at h
  rw [← Set.range_comp] at h
  obtain ⟨K,hK,hm⟩ := compactCodes _ (hp.comp hf) h
  exact ⟨f '' K, image_subset_range _ _,hK.image hf,by rw [image_image]; exact hm⟩

/-- The projection needed in a history filtration is measurable after
completion under each starting law, including a nonstationary law. -/
theorem projectionMeasurable [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (p : Y → X) (hp : Continuous p)
    {A : Set Y} (hA : MeasurableSet A) : NullMeasurableSet (p '' A) μ := by
  let U := p '' A
  let M := toMeasurable μ U
  have hU : U ⊆ M := subset_toMeasurable μ U
  have hM : μ M = μ U := measure_toMeasurable U
  refine ⟨M, measurableSet_toMeasurable _ _,ae_eq_set.mpr
    ⟨by rw [Set.diff_eq_empty.mpr hU,measure_empty],?_⟩⟩
  let d := μ (M \ U)
  have he : d ≤ μ M := measure_mono diff_subset
  have hh : μ M ≤ μ M - d := by
    refine le_of_forall_lt_imp_le_of_dense (fun b hb => ?_)
    rw [hM] at hb
    obtain ⟨K,hk,hc,hm⟩ := compactProjection p hp hA hb
    have hu : p '' K ⊆ U := image_mono hk
    have hv : p '' K ⊆ M := hu.trans hU
    have hn : d ≤ μ (M \ p '' K) := measure_mono (diff_subset_diff_right hu)
    rw [measure_diff hv (hc.image hp).measurableSet.nullMeasurableSet (measure_ne_top _ _)] at hn
    exact hm.trans (ENNReal.le_sub_of_add_le_left (measure_ne_top μ _)
      ((add_le_add_right hn _).trans (tsub_add_cancel_of_le (measure_mono hv)).le))
  by_contra hd
  have hm : μ M ≠ 0 := fun h => hd (le_bot_iff.mp (he.trans h.le))
  exact (ENNReal.sub_lt_self (measure_ne_top _ _) hm hd).not_ge hh

end RenewableSelfRevision.HistoricalDynamics
