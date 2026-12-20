import RenewableSelfRevision.EntranceAudit.First
noncomputable section
namespace RenewableSelfRevision.EntranceAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical

def censor (T : ℝ) (r : ℝ≥0∞) := (min r (ENNReal.ofReal (T+1))).toReal

theorem censor_iff {t T : ℝ} (ht : t ∈ Icc 0 T) (r : ℝ≥0∞) :
    t < censor T r ↔ ENNReal.ofReal t < r := by
  have hn := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (min_le_right r (ENNReal.ofReal (T+1)))
  rw [censor,← ENNReal.ofReal_lt_iff_lt_toReal ht.1 hn,lt_min_iff,
    and_iff_left ((ENNReal.ofReal_lt_ofReal_iff (by linarith [ht.1,ht.2] : 0 < T+1)).mpr
      (by linarith [ht.2]))]

theorem exists_before {Y : Type*} {z : ℝ → Y} {U : Set Y} {a : ℝ≥0∞} :
    first z U < a ↔ ∃ t, 0 ≤ t ∧ z t ∈ U ∧ ENNReal.ofReal t < a := by
  constructor
  · intro hs
    have hf := ne_top_of_lt hs
    by_cases h : a = ⊤
    · obtain ⟨t,ht⟩ := (finite_time hf).1
      exact ⟨t,ht.1,ht.2,h.symm ▸ ENNReal.ofReal_lt_top⟩
    rw [← ENNReal.ofReal_toReal hf,ENNReal.ofReal_lt_iff_lt_toReal
      ENNReal.toReal_nonneg h] at hs
    obtain ⟨t,ht,hu,hl⟩ := near hs hf
    exact ⟨t,ht,hu,(ENNReal.ofReal_lt_iff_lt_toReal ht h).mpr hl⟩
  rintro ⟨t,ht,hu,hl⟩
  exact lt_of_le_of_lt (before ht hu) hl

variable {Y : Type*} [MetricSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : ℝ} {Z : Ω → ℝ → Y} {D : Ω → ℝ} {U : Set Y}

theorem measurable_first [IsFiniteMeasure μ] (hu : MeasurableSet U)
    (hm : ∀ t, 0 ≤ t → Measurable (fun w => Z w t))
    (hz : ∀ w t, 0 ≤ t → ContinuousWithinAt (Z w) (Ici t) t) :
    NullMeasurable (fun w => first (Z w) U) μ := by
  change Measurable (fun w : NullMeasurableSpace Ω μ => first (Z w) U)
  apply measurable_of_Iio
  intro a
  change NullMeasurableSet {w | first (Z w) U < a} μ
  have he : {w | first (Z w) U < a} =
      ⋃ n : ℕ, visit (n : ℝ) Z (fun _ => censor n a) U := by
    ext w
    rw [mem_setOf_eq,exists_before, mem_iUnion]
    constructor
    · rintro ⟨t,ht,hx,hl⟩
      obtain ⟨n,hn⟩ := exists_nat_ge t
      exact ⟨n,t,⟨ht,hn⟩,(censor_iff ⟨ht,hn⟩ a).mpr hl,hx⟩
    rintro ⟨n,t,ht,hl,hx⟩
    exact ⟨t,ht.1,hx,(censor_iff ht a).mp hl⟩
  rw [he]
  exact NullMeasurableSet.iUnion (fun n => visible (Nat.cast_nonneg n)
    (fun t ht => hm t ht.1) measurable_const hz hu)

def wins (T : ℝ) (Z : Ω → ℝ → Y) (r : Ω → ℝ≥0∞) (U : Set Y) :=
  {w | first (Z w) U ≤ ENNReal.ofReal T ∧ first (Z w) U < r w}

theorem win_seen [IsFiniteMeasure μ] {r : Ω → ℝ≥0∞}
    (hu : MeasurableSet U) (hr : NullMeasurable r μ)
    (hm : ∀ t, 0 ≤ t → Measurable (fun w => Z w t))
    (hz : ∀ w t, 0 ≤ t → ContinuousWithinAt (Z w) (Ici t) t) :
    NullMeasurableSet (wins T Z r U) μ := by
  have hf := (measurable_first (μ:=μ) hu hm hz).aemeasurable
  exact (nullMeasurableSet_le hf aemeasurable_const).inter
    (nullMeasurableSet_lt hf hr.aemeasurable)

omit [MetricSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace Ω] in
theorem enlarge {r : Ω → ℝ≥0∞} {T' : ℝ} (ht : 0 ≤ T) (he : T < T') :
    wins T Z r U ⊆ visit T' Z (fun w => censor T' (r w)) U := by
  rintro w ⟨hw,hl⟩
  obtain ⟨t,h0,hx,hu⟩ := exists_before.mp (lt_min hl (lt_of_le_of_lt hw
    ((ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt he)).mpr he)))
  obtain ⟨hs,hb⟩ := lt_min_iff.mp hu
  have h : t ∈ Icc 0 T' := ⟨h0,((ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt he)).mp hb).le⟩
  exact ⟨t,h,(censor_iff h _).mpr hs,hx⟩

end RenewableSelfRevision.EntranceAudit
