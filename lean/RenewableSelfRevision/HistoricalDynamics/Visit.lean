import RenewableSelfRevision.HistoricalDynamics.Projection

noncomputable section
namespace RenewableSelfRevision.HistoricalDynamics
open Set Filter Topology MeasureTheory
open scoped ENNReal

/-- Borel visit graph, with the time and the state both retained.
Only the projected compact state set will become a stopping target. -/
theorem compactVisit {X Y : Type*} [MetricSpace X] [PolishSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X} [IsFiniteMeasure μ]
    {A : Set (X × ℝ × Y)} (hA : MeasurableSet A) {U : Set Y}
    (hu : ∀ a ∈ A, a.2.2 ∈ U) {b : ℝ≥0∞}
    (h : b < μ (Prod.fst '' A)) :
    ∃ C ⊆ U, IsCompact C ∧ b ≤ μ (Prod.fst '' {a ∈ A | a.2.2 ∈ C}) := by
  obtain ⟨K,hk,hc,hm⟩ := compactProjection Prod.fst continuous_fst hA h
  refine ⟨(fun a => a.2.2) '' K, ?_, hc.image (continuous_snd.comp continuous_snd),
    hm.trans (measure_mono (image_mono ?_))⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact hu a (hk ha)
  · intro a ha
    exact ⟨hk ha, a,ha,rfl⟩

theorem attained {Y : Type*} [TopologicalSpace Y]
    {Z : ℝ → Y} (hz : ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt Z (Ici t) t)
    {C : Set Y} (hc : IsClosed C) (A : Set ℝ)
    (ha : A.Nonempty) (hp : ∀ u ∈ A, 0 ≤ u ∧ Z u ∈ C) :
    0 ≤ sInf A ∧ Z (sInf A) ∈ C ∧ ∀ u ∈ A, sInf A ≤ u := by
  have hb : ∀ u ∈ A, 0 ≤ u := fun u h => (hp u h).1
  have h0 := le_csInf ha hb
  have hi (u : ℝ) (hu : u ∈ A) := csInf_le (show BddBelow A from ⟨0,hb⟩) hu
  refine ⟨h0,?_,hi⟩
  have he (n : ℕ) : ∃ t ∈ A, t < sInf A + 1 / ((n:ℝ)+1) :=
    exists_lt_of_csInf_lt ha (by exact lt_add_of_pos_right _ (by positivity))
  choose t ht hl using he
  have hu : Tendsto (fun n : ℕ => sInf A + 1 / ((n:ℝ)+1)) atTop (𝓝 (sInf A)) :=
    by simpa using (tendsto_const_nhds (x := sInf A)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hh : Tendsto t atTop (𝓝 (sInf A)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun i => hi _ (ht i)) (fun i => (hl i).le)
  exact hc.mem_of_tendsto ((hz _ h0).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hh,Eventually.of_forall (fun i => hi _ (ht i))⟩))
    (Eventually.of_forall (fun i => (hp _ (ht i)).2))

end RenewableSelfRevision.HistoricalDynamics
