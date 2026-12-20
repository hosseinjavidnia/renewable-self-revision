import RenewableSelfRevision.EntranceAudit.Code
noncomputable section
namespace RenewableSelfRevision.EntranceAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical
variable {Y : Type*} [MetricSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : ℝ} {Z : Ω → ℝ → Y} {D : Ω → ℝ} {U : Set Y}

abbrev History (Y : Type*) := Record Y × ℝ

def save (T : ℝ) (Z : Ω → ℝ → Y) (D : Ω → ℝ) (w : Ω) : History Y :=
  (encode (Z w) T,D w)

def graph (T : ℝ) (U : Set Y) : Set (History Y × ℝ × Y) :=
  {z | z.2.1 ∈ Icc 0 T ∧ z.2.1 < z.1.2 ∧ z.2.2 ∈ U ∧ z.2.2 = read (z.1.1,z.2.1)}

def visit (T : ℝ) (Z : Ω → ℝ → Y) (D : Ω → ℝ) (U : Set Y) :=
  {w | ∃ t ∈ Icc 0 T, t < D w ∧ Z w t ∈ U}

omit [MetricSpace Y] [PolishSpace Y] [BorelSpace Y] in
theorem saved (hT : 0 ≤ T) (hm : ∀ t ∈ Icc 0 T, Measurable (fun w => Z w t))
    (hd : Measurable D) :
    Measurable (save T Z D) :=
  (measurable_pi_lambda _ (fun i : ℕ × ℕ => hm (min T ((i.2:ℝ)/(i.1+1)))
    ⟨le_min hT (by positivity), min_le_left _ _⟩)).prodMk hd

theorem graph_seen (T : ℝ) (hu : MeasurableSet U) : MeasurableSet (graph T U) :=
  (measurableSet_Icc.preimage measurable_snd.fst).inter
    ((measurableSet_lt measurable_snd.fst measurable_fst.snd).inter
      ((hu.preimage measurable_snd.snd).inter
        (isClosed_eq continuous_fst continuous_snd |>.measurableSet |>.preimage
          (measurable_snd.snd.prodMk (decoded.comp (measurable_fst.fst.prodMk measurable_snd.fst))))))

omit [MeasurableSpace Ω] [MeasurableSpace Y] [BorelSpace Y] in
theorem projection (hz : ∀ w t, 0 ≤ t → ContinuousWithinAt (Z w) (Ici t) t) :
    visit T Z D U = save T Z D ⁻¹' (Prod.fst '' graph T U) := by
  ext w
  constructor
  · rintro ⟨t,ht,hd,hu⟩
    exact ⟨(save T Z D w,t,Z w t),⟨ht,hd,hu,(right ht (hz w t ht.1)).symm⟩,rfl⟩
  rintro ⟨⟨s,t,y⟩,⟨ht,hd,hu,hy⟩,he⟩
  change s = save T Z D w at he
  subst s
  change y = read (encode (Z w) T,t) at hy
  rw [right ht (hz w t ht.1)] at hy
  exact ⟨t,ht,hd,hy ▸ hu⟩

theorem visible [IsFiniteMeasure μ] (hT : 0 ≤ T)
    (hm : ∀ t ∈ Icc 0 T, Measurable (fun w => Z w t)) (hd : Measurable D)
    (hz : ∀ w t, 0 ≤ t → ContinuousWithinAt (Z w) (Ici t) t)
    (hu : MeasurableSet U) :
    NullMeasurableSet (visit T Z D U) μ := by
  letI := TopologicalSpace.metrizableSpaceMetric (History Y)
  rw [projection hz]
  exact (projectionMeasurable (μ:=μ.map (save T Z D)) Prod.fst continuous_fst
    (graph_seen T hu)).preimage ⟨saved hT hm hd,Measure.AbsolutelyContinuous.rfl⟩

theorem compact_target [IsFiniteMeasure μ] (hT : 0 ≤ T)
    (hm : ∀ t ∈ Icc 0 T, Measurable (fun w => Z w t)) (hd : Measurable D)
    (hz : ∀ w t, 0 ≤ t → ContinuousWithinAt (Z w) (Ici t) t)
    (hu : MeasurableSet U) {b : ℝ≥0∞} (h : b < μ (visit T Z D U)) :
    ∃ C ⊆ U, IsCompact C ∧ b ≤ μ (visit T Z D C) := by
  letI := TopologicalSpace.metrizableSpaceMetric (History Y)
  have he (V : Set Y) (hv : MeasurableSet V) :
      μ (visit T Z D V) = μ.map (save T Z D) (Prod.fst '' graph T V) := by
    rw [projection hz, Measure.map_apply₀ (saved hT hm hd).aemeasurable
      (projectionMeasurable Prod.fst continuous_fst (graph_seen T hv))]
  rw [he _ hu] at h
  obtain ⟨C,hc,hk,hb⟩ := compactVisit (graph_seen T hu) (U:=U)
    (fun _ hx => hx.2.2.1) h
  refine ⟨C,hc,hk,?_⟩
  rw [he _ hk.measurableSet]
  exact hb.trans (measure_mono (image_mono fun _ hx =>
    ⟨hx.1.1,hx.1.2.1,hx.2,hx.1.2.2.2⟩))

end RenewableSelfRevision.EntranceAudit
