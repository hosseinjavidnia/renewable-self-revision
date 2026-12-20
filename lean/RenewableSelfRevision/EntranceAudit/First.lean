import RenewableSelfRevision.EntranceAudit.Graph
noncomputable section
namespace RenewableSelfRevision.EntranceAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical

section
variable {Y : Type*} {z : ℝ → Y} {U : Set Y} {T : ℝ}

def times (z : ℝ → Y) (U : Set Y) : Set ℝ := {t | 0 ≤ t ∧ z t ∈ U}

def first (z : ℝ → Y) (U : Set Y) : ℝ≥0∞ :=
  if (times z U).Nonempty then ENNReal.ofReal (sInf (times z U)) else ⊤

theorem before {t : ℝ} (ht : 0 ≤ t) (hx : z t ∈ U) :
    first z U ≤ ENNReal.ofReal t := by
  have hh : t ∈ times z U := ⟨ht,hx⟩
  rw [first, if_pos (show (times z U).Nonempty from ⟨t,hh⟩)]
  exact ENNReal.ofReal_le_ofReal (csInf_le ⟨0,fun _ h => h.1⟩ hh)

theorem finite_time (h : first z U ≠ ⊤) :
    (times z U).Nonempty ∧ (first z U).toReal = sInf (times z U) := by
  unfold first at *
  split at h
  · rename_i hn
    exact ⟨hn,by rw [if_pos hn,ENNReal.toReal_ofReal (le_csInf hn (fun _ hx => hx.1))]⟩
  exact False.elim (h rfl)

theorem reached [TopologicalSpace Y] (hu : IsClosed U)
    (hz : ∀ t, 0 ≤ t → ContinuousWithinAt z (Ici t) t)
    (h : first z U ≠ ⊤) : z (first z U).toReal ∈ U := by
  obtain ⟨hn,he⟩ := finite_time h
  rw [he]
  exact (attained hz hu _ hn (fun _ ha => ha)).2.1

theorem near {d : ℝ} (hd : (first z U).toReal < d)
    (hf : first z U ≠ ⊤) : ∃ t, 0 ≤ t ∧ z t ∈ U ∧ t < d := by
  obtain ⟨hn,he⟩ := finite_time hf
  rw [he] at hd
  obtain ⟨t,ht,hl⟩ := exists_lt_of_csInf_lt hn hd
  exact ⟨t,ht.1,ht.2,hl⟩
end

variable {Y : Type*} [MetricSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : ℝ} {Z : Ω → ℝ → Y} {D : Ω → ℝ} {U : Set Y}

omit [MeasurableSpace Ω] [MeasurableSpace Y] [BorelSpace Y] [PolishSpace Y] in
theorem closed_visit (hu : IsClosed U) (hT : 0 ≤ T)
    (hz : ∀ w t, 0 ≤ t → ContinuousWithinAt (Z w) (Ici t) t) :
    visit T Z D U =
    {w | first (Z w) U ≤ ENNReal.ofReal T ∧ (first (Z w) U).toReal < D w} := by
  ext w
  constructor
  · rintro ⟨t,ht,hd,hx⟩
    have hu' := before ht.1 hx
    exact ⟨hu'.trans (ENNReal.ofReal_le_ofReal ht.2),
      lt_of_le_of_lt ((ENNReal.le_ofReal_iff_toReal_le
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu') ht.1).mp hu') hd⟩
  rintro ⟨ht,hd⟩
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht
  exact ⟨_,⟨ENNReal.toReal_nonneg,(ENNReal.le_ofReal_iff_toReal_le hf hT).mp ht⟩,
    hd,reached hu (hz w) hf⟩

theorem stopped [IsFiniteMeasure μ] [μ.IsComplete] (hu : IsClosed U) (hT : 0 ≤ T)
    (hm : ∀ t ∈ Icc 0 T, Measurable (fun w => Z w t))
    (hz : ∀ w t, 0 ≤ t → ContinuousWithinAt (Z w) (Ici t) t) :
    MeasurableSet {w | first (Z w) U ≤ ENNReal.ofReal T} := by
  have h := (visible (μ:=μ) hT hm (D:=fun _ => T+1) measurable_const hz
    hu.measurableSet).measurable_of_complete
  rw [closed_visit hu hT hz] at h
  refine h.congr (Set.ext fun w => ?_)
  exact ⟨fun h => h.1,fun ht => ⟨ht,lt_of_le_of_lt
    ((ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht) hT).mp ht)
    (by linarith)⟩⟩
end RenewableSelfRevision.EntranceAudit
