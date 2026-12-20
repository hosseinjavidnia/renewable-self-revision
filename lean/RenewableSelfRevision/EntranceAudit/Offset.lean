import RenewableSelfRevision.EntranceAudit.Inner
noncomputable section
namespace RenewableSelfRevision.EntranceAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical

section
variable {Y : Type*} {z z' : ℝ → Y} {B D : Set Y} {s : ℝ}

theorem shift_lower (hs : 0 ≤ s) (hD : ENNReal.ofReal s < first z D)
    (he : ∀ t, 0 ≤ t → z' t = z (s+t)) :
    ENNReal.ofReal s + first z' D ≤ first z D := by
  by_contra! h
  obtain ⟨t,ht,hd,hl⟩ := exists_before.mp h
  have ht' : s < t := lt_of_not_ge fun hst =>
    (hD.trans_le (before ht hd)).not_ge (ENNReal.ofReal_le_ofReal hst)
  have hr : 0 ≤ t-s := sub_nonneg.mpr ht'.le
  have hv : z' (t-s) ∈ D := by rw [he _ hr,add_sub_cancel];exact hd
  refine hl.not_ge ((add_le_add_left (before hr hv) _).trans ?_)
  rw [← ENNReal.ofReal_add hs hr,add_sub_cancel]

theorem shift_goal [TopologicalSpace Y] {T u : ℝ}
    (hs : 0 ≤ s) (ht : s ≤ T) (hu : 0 ≤ u) (hb : IsClosed B)
    (hr : ∀ t, 0 ≤ t → ContinuousWithinAt z' (Ici t) t)
    (hD : ENNReal.ofReal s < first z D)
    (he : ∀ t, 0 ≤ t → z' t = z (s+t))
    (hw : first z' B ≤ ENNReal.ofReal u) (hv : first z' B < first z' D) :
    first z B ≤ ENNReal.ofReal (T+u) ∧ first z B < first z D := by
  have hf := ne_top_of_lt hv
  have hx := reached hb hr hf
  rw [he _ ENNReal.toReal_nonneg] at hx
  have hy := before (add_nonneg hs ENNReal.toReal_nonneg) hx
  rw [ENNReal.ofReal_add hs ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hf] at hy
  rw [ENNReal.ofReal_add (hs.trans ht) hu]
  exact ⟨hy.trans (add_le_add (ENNReal.ofReal_le_ofReal ht) hw),
    lt_of_le_of_lt hy (((ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mpr hv).trans_le
      (shift_lower hs hD he))⟩
end

section
variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} {ν : Measure Y} {K : Y → Measure Ω}
    {A W : Set Ω} {shift : Ω → Ω}

theorem mix (h : AEMeasurable K ν) (hw : NullMeasurableSet W (ν.bind K)) :
    ν.bind K W = ∫⁻ y, K y W ∂ν := by
  obtain ⟨S,_,hs,he⟩ := hw.exists_measurable_superset_ae_eq
  rw [← measure_congr he,Measure.bind_apply hs h]
  exact lintegral_congr_ae ((Measure.ae_ae_of_ae_bind (p := fun w => S w = W w) h he).mono
    fun _ hy => measure_congr hy)

theorem restart (h : AEMeasurable K ν)
    (hs : AEMeasurable shift (μ.restrict A))
    (he : (μ.restrict A).map shift = ν.bind K)
    (hw : NullMeasurableSet W ((μ.restrict A).map shift))
    {a b : ℝ≥0∞} (ha : a ≤ ν univ)
    (hb : ∀ᵐ y ∂ν, b ≤ K y W) {H : Set Ω} (hh : ∀ w ∈ A, shift w ∈ W → w ∈ H) :
    a * b ≤ μ H := by
  have hu := sublaw hb ha
  have ht := hw.preimage (show Measure.QuasiMeasurePreserving _ _ _ from
    ⟨hs.measurable_mk, by rw [← Measure.map_congr hs.ae_eq_mk]⟩)
  rw [← mix h (he ▸ hw),← he,Measure.map_apply₀ hs hw] at hu
  have hv : NullMeasurableSet (shift ⁻¹' W) (μ.restrict A) := by
    refine ht.congr ?_
    filter_upwards [hs.ae_eq_mk] with w heq
    change W (hs.mk shift w) = W (shift w)
    rw [heq]
  rw [Measure.restrict_apply₀ hv] at hu
  exact hu.trans (measure_mono (fun w h => hh w h.2 h.1))
end
end RenewableSelfRevision.EntranceAudit
