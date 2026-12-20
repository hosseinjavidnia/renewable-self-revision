import RenewableSelfRevision.Heat.Shape

/-! The threshold is defined directly from feasible deficits. The
subcritical theorem gives both the exact interval and its unique endpoint. -/
noncomputable section
namespace RenewableSelfRevision.Heat
open Real Filter Topology Set
variable {v t x θ : ℝ}

def width (v t θ : ℝ) := sSup {x ∈ Icc (0:ℝ) 1 | θ ≤ u v t x}

theorem feasible (hv : 0 < v) (ht : 0 < t) (hx : x ∈ Icc 0 1) :
    {y ∈ Icc (0:ℝ) 1 | u v t x ≤ u v t y} = Icc 0 x := by
  ext y
  constructor
  · intro h
    exact ⟨h.1.1,le_of_not_gt (fun h' => h.2.not_gt (u_strictAnti hv ht hx h.1 h'))⟩
  · intro h
    have hy : y ∈ Icc 0 1 := ⟨h.1,h.2.trans hx.2⟩
    exact ⟨hy,(u_strictAnti hv ht).antitoneOn hy hx h.2⟩

theorem width_of_value (hv : 0 < v) (ht : 0 < t) (hx : x ∈ Icc 0 1) :
    width v t (u v t x) = x := by
  rw [width,feasible hv ht hx,csSup_Icc hx.1]

theorem width_spec (hv : 0 < v) (ht : 0 < t) (hθ : 0 < θ) (hθ' : θ < u v t 0) :
    width v t θ ∈ Ioo 0 1 ∧ u v t (width v t θ) = θ := by
  have he : θ ∈ Icc (u v t 1) (u v t 0) := ⟨(u_wall v t).trans_le hθ.le,hθ'.le⟩
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc' zero_le_one (u_continuous hv ht).continuousOn he
  rw [← h,width_of_value hv ht hx]
  refine ⟨⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩,rfl⟩
  · intro e
    rw [e,h] at hθ'
    exact lt_irrefl _ hθ'
  · intro e
    rw [e,u_wall] at h
    exact hθ.ne h

theorem width_iff (hv : 0 < v) (ht : 0 < t) (hθ : 0 < θ) (hθ' : θ < u v t 0)
    (hx : x ∈ Icc 0 1) : θ ≤ u v t x ↔ x ≤ width v t θ := by
  obtain ⟨hy,he⟩ := width_spec hv ht hθ hθ'
  have hy' : width v t θ ∈ Icc 0 1 := Ioo_subset_Icc_self hy
  have h := feasible hv ht hy'
  rw [he] at h
  exact ⟨fun h' => (show x ∈ Icc 0 (width v t θ) from h ▸ (show
    x ∈ {y ∈ Icc (0:ℝ) 1 | θ ≤ u v t y} from ⟨hx,h'⟩)).2,fun h' =>
    he.symm.trans_le ((u_strictAnti hv ht).antitoneOn hx hy' h')⟩

theorem width_unique (hv : 0 < v) (ht : 0 < t) (hθ : 0 < θ) (hθ' : θ < u v t 0) :
    ∃! y, y ∈ Ioo 0 1 ∧ u v t y = θ := by
  refine ⟨_,width_spec hv ht hθ hθ',?_⟩
  rintro y ⟨hy,rfl⟩
  exact (width_of_value hv ht (Ioo_subset_Icc_self hy)).symm

theorem ceiling_iff (hv : 0 < v) (ht : 0 < t) (hx : x ∈ Icc 0 1) :
    u v t 0 ≤ u v t x ↔ x = 0 := by
  constructor
  · intro h
    exact le_antisymm (le_of_not_gt fun h' =>
      h.not_gt (u_strictAnti hv ht (left_mem_Icc.mpr zero_le_one) hx h')) hx.1
  · rintro rfl
    exact le_rfl

theorem width_limit (hv : 0 < v) (ht : 0 < t) :
    Tendsto (width v t) (𝓝[<] (u v t 0)) (𝓝[>] 0) := by
  have he : ∀ᶠ θ in 𝓝[<] (u v t 0), width v t θ ∈ Ioo 0 1 ∧ u v t (width v t θ) = θ := by
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds (u_pos hv ht))] with θ h h'
    exact width_spec hv ht h' h
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_,?_⟩,he.mono fun _ h => h.1.1⟩
  · exact fun _ h => he.mono fun _ h' => h.trans h'.1.1
  · intro ε hε
    let a := min ε 1
    have ha : a ∈ Ioc 0 1 := ⟨lt_min hε zero_lt_one,min_le_right ..⟩
    have hu := u_strictAnti hv ht (left_mem_Icc.mpr zero_le_one)
      (Ioc_subset_Icc_self ha) ha.1
    filter_upwards [he,eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hu)]
      with θ h hθ
    refine lt_of_lt_of_le ?_ (min_le_left ε 1)
    by_contra! h'
    have hw := (u_strictAnti hv ht).antitoneOn (Ioc_subset_Icc_self ha)
      (Ioo_subset_Icc_self h.1) h'
    exact (show u v t a < θ from hθ).not_ge (h.2.symm.trans_le hw)

end RenewableSelfRevision.Heat
