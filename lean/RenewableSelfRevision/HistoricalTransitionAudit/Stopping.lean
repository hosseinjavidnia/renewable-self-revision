import RenewableSelfRevision.EntranceAudit.Process
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit
open EntranceAudit MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical ProbabilityTheory

variable {S Ω : Type*}
    {Z : Ω → ℝ → S} {τ σ : Ω → ℝ≥0∞}

theorem order {z : ℝ → S} {A R : Set S} (ha : A ⊆ R) : first z R ≤ first z A := by
  by_contra! h
  obtain ⟨t,ht,hx,he⟩ := exists_before.mp h
  exact he.not_ge (before ht (ha hx))

theorem offset {z z' : ℝ → S} {A : Set S} {s : ℝ}
    (hs : 0 ≤ s) (h : ENNReal.ofReal s ≤ first z A)
    (he : ∀ t,0 ≤ t → z' t=z (s+t)) :
    first z A = ENNReal.ofReal s + first z' A := by
  apply le_antisymm
  · by_contra! hh
    obtain ⟨t,ht,hx,hl⟩ := exists_before.mp ((ENNReal.add_lt_add_iff_left
      ENNReal.ofReal_ne_top).mp (show ENNReal.ofReal s + first z' A <
        ENNReal.ofReal s + (first z A - ENNReal.ofReal s) by rw [add_tsub_cancel_of_le h];exact hh))
    have hu := before (add_nonneg hs ht) (show z (s+t) ∈ A by rw [←he _ ht];exact hx)
    rw [ENNReal.ofReal_add hs ht] at hu
    have hv := (ENNReal.add_lt_add_iff_left (a:=ENNReal.ofReal s) ENNReal.ofReal_ne_top).mpr hl
    rw [add_tsub_cancel_of_le h] at hv
    exact hv.not_ge hu
  by_contra! hh
  obtain ⟨t,ht,hx,hl⟩ := exists_before.mp hh
  have ht' : s ≤ t := (ENNReal.ofReal_le_ofReal_iff ht).mp (h.trans (before ht hx))
  have hr := sub_nonneg.mpr ht'
  have hv : z' (t-s) ∈ A := by rw [he _ hr,add_sub_cancel];exact hx
  refine hl.not_ge ((add_le_add_left (before hr hv) _).trans ?_)
  rw [←ENNReal.ofReal_add hs hr,add_sub_cancel]

def stamp (Z : Ω → ℝ → S) (τ : Ω → ℝ≥0∞) (w : Ω) : ℝ≥0∞ × S :=
  (τ w, Z w (τ w).toReal)

variable [MetricSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
theorem stopped [MeasurableSpace Ω] (ht : Measurable τ)
    (hz : ∀ t,0 ≤ t → Measurable (fun w => Z w t))
    (hr : ∀ w t,0 ≤ t → ContinuousWithinAt (Z w) (Ici t) t) :
    Measurable (stamp Z τ) := by
  apply ht.prodMk
  intro A ha
  have he : {w | Z w (τ w).toReal ∈ A} =
      ⋃ n : ℕ, {w | (τ w).toReal ≤ n} ∩ ((read ∘ save (n:ℝ) Z
        (fun x => (τ x).toReal)) ⁻¹' A) := by
    ext w
    simp only [mem_iUnion,mem_inter_iff,mem_preimage,mem_setOf_eq,Function.comp_apply,save]
    constructor
    · intro h
      obtain ⟨n,hn⟩ := exists_nat_gt (τ w).toReal
      exact ⟨n,hn.le,by rw [right ⟨ENNReal.toReal_nonneg,hn.le⟩
        (hr w _ ENNReal.toReal_nonneg)];exact h⟩
    rintro ⟨n,hn,hh⟩
    rwa [right ⟨ENNReal.toReal_nonneg,hn⟩ (hr w _ ENNReal.toReal_nonneg)] at hh
  change MeasurableSet {w | Z w (τ w).toReal ∈ A}
  rw [he]
  exact MeasurableSet.iUnion (fun n =>
    (measurableSet_le ht.ennreal_toReal measurable_const).inter
      ((decoded.comp (saved (by positivity) (fun t h => hz t h.1) ht.ennreal_toReal)) ha))

theorem knows {F : Window Ω} (ht : F.Down τ) (hd : F.Down σ) (hz : F.Adapted Z)
    (hr : ∀ w t,0 ≤ t → ContinuousWithinAt (Z w) (Ici t) t)
    {A : Set (ℝ≥0∞ × S)} (ha : MeasurableSet A) :
    F.Known τ ((stamp Z τ ⁻¹' A) ∩ {w | τ w < σ w}) := by
  intro t h
  letI := F.F t
  let c := Window.clip τ t
  have hc : Measurable c := ht.clip_seen h
  have hh : Measurable (fun w => (c w,read (save t Z (fun x => (c x).toReal) w))) :=
    hc.prodMk (decoded.comp (saved h (fun u hu => (hz u hu.1).mono (F.inc hu.2) le_rfl)
      hc.ennreal_toReal))
  refine ((ht t h).inter ((hh ha).inter (measurableSet_lt hc (hd.clip_seen h)))).congr ?_
  ext w
  simp only [mem_setOf_eq,mem_inter_iff,mem_preimage,stamp]
  by_cases hu : τ w ≤ ENNReal.ofReal t
  · have hn := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
    have hs := (ENNReal.le_ofReal_iff_toReal_le hn h).mp hu
    by_cases hv : σ w ≤ ENNReal.ofReal t
    · simp [c,Window.clip,hu,hv,save,right ⟨ENNReal.toReal_nonneg,hs⟩ (hr w _
        ENNReal.toReal_nonneg)]
    simp [c,Window.clip,hu,hv,save,right ⟨ENNReal.toReal_nonneg,hs⟩
      (hr w _ ENNReal.toReal_nonneg),lt_of_le_of_lt hu (lt_of_not_ge hv),lt_top_iff_ne_top,hn]
  simp [hu]

end RenewableSelfRevision.HistoricalTransitionAudit
