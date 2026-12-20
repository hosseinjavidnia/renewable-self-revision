import RenewableSelfRevision.EntranceAudit.Offset
noncomputable section
namespace RenewableSelfRevision.EntranceAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical

structure Window (Ω : Type*) where
  F : ℝ → MeasurableSpace Ω
  inc : Monotone F
  finish : ∀ t, 0 ≤ t → ∃ μ : @Measure Ω (F t), IsFiniteMeasure μ ∧ μ.IsComplete

namespace Window
variable {Ω : Type*} (𝓕 : Window Ω)

def Down (τ : Ω → ℝ≥0∞) := ∀ t, 0 ≤ t → MeasurableSet[𝓕.F t] {w | τ w ≤ ENNReal.ofReal t}

def Known (τ : Ω → ℝ≥0∞) (A : Set Ω) :=
  ∀ t, 0 ≤ t → MeasurableSet[𝓕.F t] {w | τ w ≤ ENNReal.ofReal t ∧ w ∈ A}

def Usual := ∀ t, 0 ≤ t → ∀ A : Set Ω,
  (∀ T, t < T → MeasurableSet[𝓕.F T] A) → MeasurableSet[𝓕.F t] A

def Adapted {Y : Type*} [MeasurableSpace Y] (Z : Ω → ℝ → Y) :=
  ∀ t, 0 ≤ t → Measurable[𝓕.F t] (fun w => Z w t)

variable {𝓕} {Y : Type*} [MetricSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {Z : Ω → ℝ → Y} {U : Set Y}

theorem closed (hu : IsClosed U) (hm : 𝓕.Adapted Z)
    (hz : ∀ w t, 0 ≤ t → ContinuousWithinAt (Z w) (Ici t) t) :
    𝓕.Down (fun w => first (Z w) U) := by
  intro t ht
  letI := 𝓕.F t
  obtain ⟨μ,h,h'⟩ := 𝓕.finish t ht
  exact stopped (μ:=μ) hu ht (fun u hu => (hm u hu.1).mono (𝓕.inc hu.2) le_rfl) hz

theorem debut (hf : 𝓕.Usual) (hu : MeasurableSet U) (hm : 𝓕.Adapted Z)
    (hz : ∀ w t, 0 ≤ t → ContinuousWithinAt (Z w) (Ici t) t) :
    𝓕.Down (fun w => first (Z w) U) := by
  intro t ht
  refine hf t ht _ (fun T hT => ?_)
  letI := 𝓕.F T
  obtain ⟨μ,h,h'⟩ := 𝓕.finish T (ht.trans hT.le)
  let d (n : ℕ) := min T (t + 1/((n:ℝ)+1))
  have hd (n : ℕ) : t < d n := lt_min hT (lt_add_of_pos_right _ (by positivity))
  have he : {w | first (Z w) U ≤ ENNReal.ofReal t} =
      ⋂ n : ℕ, visit T Z (fun _ => d n) U := by
    ext w
    rw [mem_setOf_eq,mem_iInter]
    constructor
    · intro hw n
      obtain ⟨u,hu,hx,hl⟩ := exists_before.mp (hw.trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt (hd n))).mpr (hd n)))
      have hb := (ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt (hd n))).mp hl
      exact ⟨u,⟨hu,hb.le.trans (min_le_left _ _)⟩,hb,hx⟩
    intro hw
    have hl : Tendsto (fun n : ℕ => t+1/((n:ℝ)+1)) atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds (x:=t)).add tendsto_one_div_add_atTop_nhds_zero_nat
    refine ge_of_tendsto (ENNReal.tendsto_ofReal hl) (Eventually.of_forall fun n => ?_)
    obtain ⟨u,hu,hd,hx⟩ := hw n
    exact (before hu.1 hx).trans (ENNReal.ofReal_le_ofReal (hd.le.trans (min_le_right _ _)))
  rw [he]
  exact MeasurableSet.iInter fun _ => (visible (μ:=μ) (ht.trans hT.le)
    (fun u hu => (hm u hu.1).mono (𝓕.inc hu.2) le_rfl) measurable_const hz hu).measurable_of_complete

variable {τ σ : Ω → ℝ≥0∞}

theorem Down.earlier (h : 𝓕.Down τ) (g : 𝓕.Down σ) :
    𝓕.Down (fun w => min (τ w) (σ w)) := by
  intro t ht
  letI := 𝓕.F t
  simp only [min_le_iff]
  exact (h t ht).union (g t ht)

def clip (τ : Ω → ℝ≥0∞) (t : ℝ) (w : Ω) :=
  if τ w ≤ ENNReal.ofReal t then τ w else ⊤

theorem Down.clip_seen (h : 𝓕.Down τ) {t : ℝ} (ht : 0 ≤ t) :
    Measurable[𝓕.F t] (clip τ t) := by
  letI := 𝓕.F t
  apply measurable_of_Iic
  intro a
  by_cases ha : a = ⊤
  · simp [ha]
  let b := min (ENNReal.ofReal t) a
  have hb : b ≠ ⊤ := ne_top_of_le_ne_top ha (min_le_right _ _)
  have he : clip τ t ⁻¹' Iic a = {w | τ w ≤ ENNReal.ofReal b.toReal} := by
    ext w
    rw [ENNReal.ofReal_toReal hb,mem_preimage,mem_Iic,mem_setOf_eq,clip]
    unfold b
    rw [le_min_iff]
    split <;> simp_all [top_le_iff]
  rw [he]
  exact 𝓕.inc ((ENNReal.le_ofReal_iff_toReal_le hb ht).mp (min_le_left _ _))
      _ (h b.toReal ENNReal.toReal_nonneg)


theorem Down.qualified (h : 𝓕.Down τ) (g : 𝓕.Down σ) {T : ℝ} :
    𝓕.Known τ {w | τ w ≤ ENNReal.ofReal T ∧ τ w < σ w} := by
  intro t ht
  letI := 𝓕.F t
  have he : {w | τ w ≤ ENNReal.ofReal t ∧ w ∈ {w | τ w ≤ ENNReal.ofReal T ∧ τ w < σ w}} =
      {w | τ w ≤ ENNReal.ofReal t} ∩ {w | clip τ t w ≤ ENNReal.ofReal T} ∩
        {w | clip τ t w < clip σ t w} := by
    ext w
    simp only [mem_setOf_eq,mem_inter_iff,clip]
    by_cases hw : τ w ≤ ENNReal.ofReal t
    · by_cases gs : σ w ≤ ENNReal.ofReal t
      · simp [hw,gs]
      · simp [hw,gs,hw.trans_lt (lt_of_not_ge gs),hw.trans_lt ENNReal.ofReal_lt_top]
    · simp [hw]
  rw [he]
  exact ((h t ht).inter (measurableSet_le (h.clip_seen ht) measurable_const)).inter
    (measurableSet_lt (h.clip_seen ht) (g.clip_seen ht))

end Window
end RenewableSelfRevision.EntranceAudit
