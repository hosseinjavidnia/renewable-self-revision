import RenewableSelfRevision.Ensemble.Policies

open Real Set MeasureTheory Finset
open RenewableSelfRevision.Hardware RenewableSelfRevision.Hardware.Bearing
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Ensemble.Sites

variable {V Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (C : Collar V) (M : Marks V μ) {x z a : ℝ} {d m n : ℕ}

def enabled (e : Need) := {ω | C.permits (retained C M ω) e}

theorem upper (e : Need) (h : C.gap d) (hm : C.sites.card ≤ m)
    (hx : 0 ≤ x) (hh : ∀ j ∈ C.sites, μ.real (M.hit j) ≤ x) :
    μ.real (enabled C M e) ≤ (m.choose (grains d e):ℝ)*x^(grains d e) := by
  refine le_trans (measureReal_mono ?_) (M.upper_cells hm _ hx hh)
  intro ω hω
  obtain ⟨s,hs,hj⟩ := Finset.exists_subset_card_eq
    (C.count h (S:=retained C M ω) e hω)
  refine mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨Finset.mem_powersetCard.mpr
    ⟨fun _ hv => (mem_filter.mp (hs hv)).1,hj⟩,?_⟩⟩
  exact mem_iInter.mpr fun _ => mem_iInter.mpr fun hv => (mem_filter.mp (hs hv)).2

theorem lower (e : Need) (h : C.gap d) (hm : C.sites.card ≤ m)
    (p : C.graph.Walk C.outer C.port) (hp : p.length = d)
    (hx : 0 < x) (ha : 0 < a) (hz : z ∈ Set.Ioc (0:ℝ) 1)
    (hr : ∀ j ∈ C.sites, a*x ≤ μ.real (M.hit j) ∧ z ≤ 1-μ.real (M.hit j)) :
    a^(grains d e)*z^m*x^(grains d e) ≤ μ.real (M.pattern C.sites (C.sitesFor p e)) := by
  obtain ⟨_,hs,hc,_⟩ := C.enough h p hp e
  exact M.lower_pattern ha.le ⟨hz.1.le,hz.2⟩ hx.le hm hs hc hr

omit [IsProbabilityMeasure μ] in
theorem active (ω : Ω) (b : Bool) (w : List Dry)
    (h : physical C (retained C M ω) b w)
    (hmark : ∃ t ∈ w, t.live ∧ t.refill) :
    ω ∈ enabled C M .renew := by
  induction w generalizing b with
  | nil => simp at hmark
  | cons t w ih =>
    obtain ⟨r,hr,h₁,h₂⟩ := hmark
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ⟨(h.2.1 h₁).2,h.2.2.1 h₂⟩
    exact ih _ h.2.2.2 ⟨r,hr,h₁,h₂⟩

omit [IsProbabilityMeasure μ] in
theorem limited (ω : Ω) (b : Bool) (w : List Dry)
    (h : physical C (retained C M ω) b w)
    (hx : ω ∉ enabled C M .renew) : tally w ≤ 1 := by
  by_contra! h'
  have ht : 1 ≤ tally w := by omega
  obtain ⟨t,hh⟩ := List.length_pos_iff_exists_mem.mp ht
  have hu : ∀ r ∈ w, r.live → C.link (retained C M ω) := by
    clear h' ht hh
    induction w generalizing b with
    | nil => simp
    | cons r w ih =>
      intro j hj h₁
      rcases List.mem_cons.mp hj with rfl|hr
      · exact (h.2.1 h₁).2
      exact ih _ h.2.2.2 _ hr h₁
  have hy := List.mem_filter.mp hh
  have hs := no_feed _ _ h (fun hz => hx ⟨hu t hy.1 hy.2,hz⟩)
  cases b <;> simp at hs <;> omega
end RenewableSelfRevision.Ensemble.Sites
