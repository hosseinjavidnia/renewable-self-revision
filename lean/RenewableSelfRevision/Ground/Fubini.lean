import RenewableSelfRevision.Ground.Segment

noncomputable section
namespace RenewableSelfRevision.Ground
open RenewableSelfRevision.Energy Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace Classical

variable {ι : Type*} [Fintype ι] {v : ι → ℝ} {G : Set (ι → ℝ)} {γ : ℝ}
  {f g : Trial G} {x y : Space ι} {d e : ι → Space ι}

private theorem meas_imp {α : Type*} [MeasurableSpace α] {p q : α → Prop}
    (hp : MeasurableSet {a | p a}) (hq : MeasurableSet {a | q a}) :
    MeasurableSet {a | p a → q a} := by
  simp only [imp_iff_not_or]
  exact hp.compl.union hq

private theorem meas_iff {α : Type*} [MeasurableSpace α] {p q : α → Prop}
    (hp : MeasurableSet {a | p a}) (hq : MeasurableSet {a | q a}) :
    MeasurableSet {a | p a ↔ q a} := by
  simp only [iff_iff_implies_and_implies]
  exact (meas_imp hp hq).inter (meas_imp hq hp)

theorem predecessors (f : Trial G) (h : ∀ z : ι → ℝ, 0 ≤ z →
    ∀ᵐ a ∂volume, a ∈ interior G → a+z ∈ interior G → (f.amp a = 0 ↔ f.amp (a+z) = 0)) :
    ∀ᵐ y ∂volume, ∀ᵐ a ∂volume, a ≤ y → a ∈ interior G → y ∈ interior G →
        (f.amp a = 0 ↔ f.amp y = 0) := by
  have he : ∀ᵐ a ∂volume, ∀ᵐ z ∂volume, 0 ≤ z → a ∈ interior G → a+z ∈ interior G →
        (f.amp a = 0 ↔ f.amp (a+z) = 0) := by
    refine (Measure.ae_ae_comm ?_).mp (Eventually.of_forall fun z => ?_)
    swap
    · by_cases hz : 0 ≤ z
      · filter_upwards [h z hz] with a ha _
        exact ha
      · exact Eventually.of_forall fun _ h' => (hz h').elim
    · exact meas_imp (measurableSet_Ici.preimage measurable_fst)
        (meas_imp (isOpen_interior.measurableSet.preimage measurable_snd)
          (meas_imp (isOpen_interior.measurableSet.preimage (measurable_snd.add measurable_fst))
            (meas_iff ((null_meas f).preimage measurable_snd)
              ((null_meas f).preimage (measurable_snd.add measurable_fst)))))
  refine (Measure.ae_ae_comm ?_).mp ?_
  swap
  · filter_upwards [he] with a ha
    filter_upwards [ae_add (-a) ha] with y hy hay
    simpa only [← sub_eq_add_neg,add_sub_cancel] using hy (by
      rw [← sub_eq_add_neg]
      exact sub_nonneg.mpr hay)
  · exact meas_imp (measurableSet_le measurable_fst measurable_snd)
      (meas_imp (isOpen_interior.measurableSet.preimage measurable_fst)
        (meas_imp (isOpen_interior.measurableSet.preimage measurable_snd)
          (meas_iff ((null_meas f).preimage measurable_fst)
            ((null_meas f).preimage measurable_snd))))



theorem box_interior {r : ι → ℝ} (hr : ∀ i, 0 < r i) :
    (interior (Icc 0 r)).Nonempty := by
  refine ⟨fun i => r i/2,?_⟩
  rw [← pi_univ_Icc,interior_pi_set (finite_univ : (univ : Set ι).Finite),mem_univ_pi]
  intro i
  rw [interior_Icc]
  exact ⟨half_pos (hr i),half_lt_self (hr i)⟩

theorem interior_pos (hq : ∀ a ∈ G, 0 ≤ a) {a : ι → ℝ} (ha : a ∈ interior G) :
    ∀ i, 0 < a i := by
  have he := interior_mono (show G ⊆ Ici 0 from fun b hb => hq b hb) ha
  rw [← pi_univ_Ici,interior_pi_set (finite_univ : (univ : Set ι).Finite),mem_univ_pi] at he
  intro i
  simpa only [interior_Ici,mem_Ioi] using he i

theorem predecessor_point (hq : ∀ a ∈ G, 0 ≤ a) (hc : cube ι γ ⊆ G) (hp : 0 < γ)
    {a b : ι → ℝ} (ha : a ∈ interior G) (hb : b ∈ interior G)
    {P : (ι → ℝ) → Prop} (he : ∀ᵐ u ∂volume, P u) :
    ∃ u ∈ interior G, u ≤ a ∧ u ≤ b ∧ P u := by
  let r : ι → ℝ := fun i => min γ (min (a i) (b i))
  have hr : ∀ i, 0 < r i := fun i => lt_min hp
    (lt_min (interior_pos hq ha i) (interior_pos hq hb i))
  have hs : Icc 0 r ⊆ G := fun u hu => hc
    ⟨hu.1,fun i => (hu.2 i).trans (min_le_left _ _)⟩
  obtain ⟨u,hu,hu'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_interior.measure_pos volume (box_interior hr)).ne' (ae_restrict_of_ae he)
  have he' := (interior_subset hu).2
  exact ⟨u,interior_mono hs hu,fun i =>
    (he' i).trans ((min_le_right _ _).trans (min_le_left _ _)),fun i =>
    (he' i).trans ((min_le_right _ _).trans (min_le_right _ _)),hu'⟩

theorem test_point (hc : Convex ℝ G) (f : Trial G) {P : (ι → ℝ) → Prop}
    (h : ∀ᵐ a ∂volume, P a) : ∃ a ∈ interior G, f.amp a ≠ 0 ∧ P a := by
  by_contra! hh
  have hb : ∀ᵐ a ∂volume, a ∉ frontier G := by
    rw [ae_iff]
    simpa only [not_not,setOf_mem_eq] using hc.addHaar_frontier volume
  have he : f.amp = 0 := by
    apply Lp.ext
    filter_upwards [h,hb,f.support,Lp.coeFn_zero ℝ 2 (volume : Measure (ι → ℝ))]
      with a ha hd hs hz
    rw [hz,Pi.zero_apply]
    by_cases hag : a ∈ G
    · have hia : a ∈ interior G := by_contra fun hp => hd ⟨subset_closure hag,hp⟩
      exact not_ne_iff.mp fun hn => hh a hia hn ha
    exact hs hag
  have hu := f.unit
  rw [he,norm_zero] at hu
  exact zero_ne_one hu


theorem full_support_of_test (hv : ∀ i, 0 < v i) (hf : Lowest v f)
    (hc : Convex ℝ G) (hq : ∀ a ∈ G, 0 ≤ a)
    (hb : cube ι γ ⊆ G) (hγ : 0 < γ)
    {U : (ι → ℝ) → ℝ} (hg : ⇑g.amp =ᵐ[volume] U) (hu : Continuous U)
    (hp : ∀ a ∈ interior G, 0 < U a) :
    ∀ᵐ a ∂volume, a ∈ interior G → f.amp a ≠ 0 := by
  have he := predecessors f (invariant hv hf hc hq hg hu hp)
  obtain ⟨b,hb',hb₀,he'⟩ := test_point hc f he
  filter_upwards [he] with a ha hi
  obtain ⟨u,hu',hua,hub,hua',hub'⟩ := predecessor_point hq hb hγ hi hb' (ha.and he')
  exact fun ha₀ => hb₀ ((hub' hub hu' hb').mp ((hua' hua hu' hi).mpr ha₀))

end RenewableSelfRevision.Ground
