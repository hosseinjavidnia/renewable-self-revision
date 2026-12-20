import RenewableSelfRevision.FluidAudit.Probability
noncomputable section
namespace RenewableSelfRevision.FluidAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped Classical

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {T e : ℝ} {Y : ℝ → E} {X : ℕ → Ω → ℝ → E}

theorem seen (ht : 0 ≤ T)
    (hm : ∀ n, ∀ t ∈ Icc 0 T, Measurable (fun u => error (X n u) Y t))
    (hr : ∀ n u, ∀ t ∈ Ico 0 T, ContinuousWithinAt (error (X n u) Y) (Ici t) t)
    (n : ℕ) : MeasurableSet (exceed T e X Y n) := by
  let B := fun t => {u | e < error (X n u) Y t}
  have hB (t : ℝ) (h : t ∈ Icc 0 T) : MeasurableSet (B t) :=
    measurableSet_lt measurable_const (hm _ _ h)
  have he : exceed T e X Y n = B T ∪ ⋃ q : ℚ, ⋃ _ : (q:ℝ) ∈ Icc 0 T, B q := by
    ext u
    constructor
    · rintro ⟨t,hs,h⟩
      rcases hs.2.eq_or_lt with h'|h'
      · subst t;exact .inl h
      right
      have hh := (hr n u t ⟨hs.1,h'⟩).tendsto.eventually_const_lt h
      have hg := hh.filter_mono (nhdsWithin_mono t Ioi_subset_Ici_self)
      obtain ⟨b,hb,hx⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hg
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min hb h')
      rw [lt_min_iff] at hq'
      exact mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨⟨hs.1.trans hq.le,hq'.2.le⟩,hx ⟨hq,hq'.1⟩⟩⟩
    rintro (h|h)
    · exact ⟨T,⟨ht,le_rfl⟩,h⟩
    obtain ⟨q,hq⟩ := mem_iUnion.mp h
    obtain ⟨h0,h1⟩ := mem_iUnion.mp hq
    exact ⟨q,h0,h1⟩
  rw [he]
  exact (hB T ⟨ht,le_rfl⟩).union (.iUnion fun _ => .iUnion fun h => hB _ h)

end RenewableSelfRevision.FluidAudit
