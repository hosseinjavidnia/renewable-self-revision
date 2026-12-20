import RenewableSelfRevision.EntranceAudit.Deadline
noncomputable section
namespace RenewableSelfRevision.EntranceAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical
variable {Y : Type*} [MetricSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : ℝ} {Z : Ω → ℝ → Y} {D : Ω → ℝ} {U : Set Y}


omit [MeasurableSpace Ω] [MeasurableSpace Y] [BorelSpace Y] [PolishSpace Y] in
theorem exact_closed {r : Ω → ℝ≥0∞}
    (hu : IsClosed U) (hT : 0 ≤ T)
    (hz : ∀ w t, 0 ≤ t → ContinuousWithinAt (Z w) (Ici t) t) :
    visit T Z (fun w => censor T (r w)) U = wins T Z r U := by
  rw [closed_visit hu hT hz]
  ext w
  simp only [wins,mem_setOf_eq]
  refine and_congr_right (fun ht => ?_)
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht
  rw [censor_iff ⟨ENNReal.toReal_nonneg,
    (ENNReal.le_ofReal_iff_toReal_le hf hT).mp ht⟩, ENNReal.ofReal_toReal hf]

theorem inner [IsFiniteMeasure μ] {r : Ω → ℝ≥0∞}
    (hu : MeasurableSet U) (hr : NullMeasurable r μ)
    (hm : ∀ t, 0 ≤ t → Measurable (fun w => Z w t))
    (hz : ∀ w t, 0 ≤ t → ContinuousWithinAt (Z w) (Ici t) t)
    {T' : ℝ} (ht : 0 ≤ T) (he : T < T') {b : ℝ≥0∞} (hb : b < μ (wins T Z r U)) :
    ∃ C ⊆ U, IsCompact C ∧ b ≤ μ (wins T' Z r C) := by
  let V := fun w => censor T' (r w)
  have hv : NullMeasurable V μ :=
    ((measurable_id.min (measurable_const (a:=ENNReal.ofReal (T'+1)))).ennreal_toReal
      ).comp_nullMeasurable hr
  let F := hv.aemeasurable.mk V
  have heq (A : Set Y) : μ (visit T' Z V A) = μ (visit T' Z F A) := by
    refine measure_congr ?_
    filter_upwards [hv.aemeasurable.ae_eq_mk] with w hw
    change V w = F w at hw
    change (∃ t ∈ Icc 0 T', t < V w ∧ Z w t ∈ A) = (∃ t ∈ Icc 0 T', t < F w ∧ Z w t ∈ A)
    rw [hw]
  have hb' := hb.trans_le (measure_mono (enlarge ht he))
  change b < μ (visit T' Z V U) at hb'
  rw [heq] at hb'
  obtain ⟨C,hc,hk,hb''⟩ := compact_target (ht.trans he.le) (fun t h => hm t h.1)
    hv.aemeasurable.measurable_mk hz hu hb'
  refine ⟨C,hc,hk,?_⟩
  rw [← exact_closed hk.isClosed (ht.trans he.le) hz]
  exact hb''.trans (heq C).ge

omit [MeasurableSpace Ω] [MeasurableSpace Y] [BorelSpace Y] [PolishSpace Y] [MetricSpace Y] in
theorem wins_right {r : Ω → ℝ≥0∞} :
    wins T Z r U = ⋂ n : ℕ, wins (T + 1/((n:ℝ)+1)) Z r U := by
  ext w
  simp only [mem_iInter,wins,mem_setOf_eq]
  constructor
  · intro h n
    exact ⟨h.1.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))),h.2⟩
  intro h
  have hl : Tendsto (fun n : ℕ => T + 1/((n:ℝ)+1)) atTop (𝓝 T) := by
    simpa using (tendsto_const_nhds (x:=T)).add tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨ge_of_tendsto (ENNReal.tendsto_ofReal hl) (Eventually.of_forall fun n => (h n).1),(h 0).2⟩

theorem deadline [IsFiniteMeasure μ] {r : Ω → ℝ≥0∞}
    (hu : MeasurableSet U) (hr : NullMeasurable r μ)
    (hm : ∀ t, 0 ≤ t → Measurable (fun w => Z w t))
    (hz : ∀ w t, 0 ≤ t → ContinuousWithinAt (Z w) (Ici t) t)
    {p : ℝ≥0∞} (h : ∀ t > T, p ≤ μ (wins t Z r U)) : p ≤ μ (wins T Z r U) := by
  let V (n : ℕ) := wins (T+1/((n:ℝ)+1)) Z r U
  have ha : Antitone V := by
    intro m n hmn w hw
    refine ⟨hw.1.trans (ENNReal.ofReal_le_ofReal (add_le_add_left ?_ _)),hw.2⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  rw [wins_right]
  exact ge_of_tendsto (tendsto_measure_iInter_atTop
    (s:=V) (fun _ => win_seen hu hr hm hz) ha ⟨0,measure_ne_top _ _⟩)
    (Eventually.of_forall fun _ => h _ (lt_add_of_pos_right _ (by positivity)))
end RenewableSelfRevision.EntranceAudit
