import RenewableSelfRevision.Energy.Compact

noncomputable section
namespace RenewableSelfRevision.Energy
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical
variable {ι I : Type*} [Fintype ι] {D : Set (ι → ℝ)}
  {g : I → Space ι} {f : Space ι} {M K : ℝ} {l : Filter I}

omit [Fintype ι] in
theorem cube_mono {a b : ℝ} (h : a ≤ b) : cube ι a ⊆ cube ι b :=
  fun _ hx => ⟨hx.1,fun j => (hx.2 j).trans h⟩

theorem cube_norm {v : ι → ℝ} {a : ℝ} (ha : 0 ≤ a) (hv : v ∈ cube ι a) : ‖v‖ ≤ a :=
  (pi_norm_le_iff_of_nonneg ha).mpr fun j => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hv.1 j)]
    exact hv.2 j

theorem Controlled.center (hc : Controlled g l) (f : Space ι) :
    Controlled (fun i => g i-f) l := by
  intro ε hp
  obtain ⟨a,ha,ha'⟩ := hc _ (half_pos hp)
  obtain ⟨r,hr,hr'⟩ := Metric.continuousAt_iff.mp
    ((ahead_cont f).continuousAt (x:=(0:ι → ℝ))) _ (half_pos hp)
  refine ⟨min a (r/2),lt_min ha (half_pos hr),?_⟩
  filter_upwards [ha'] with i hi v hv
  have he := hr' (x:=v) (by
    rw [dist_zero_right]
    exact (cube_norm (half_pos hr).le (cube_mono (min_le_right ..) hv)).trans_lt
      (half_lt_self hr))
  rw [ahead_zero,dist_eq_norm] at he
  rw [map_sub,sub_sub_sub_comm]
  exact (norm_sub_le ..).trans ((add_le_add (hi v (cube_mono (min_le_left ..) hv))
    he.le).trans_eq (add_halves ε))

theorem weak_strong [l.NeBot] (hD : IsCompact D) (ho : D ⊆ quadrant ι)
    (hs : ∀ᶠ i in l, supported D (g i))
    (hw : Weak g l f) (hb : ∀ᶠ i in l, ‖g i‖ ≤ M) (hc : Controlled g l) :
    supported D f ∧ Tendsto g l (𝓝 f) := by
  have hf : supported D f := by
    rw [← mask_iff hD.measurableSet]
    apply ext_inner_right ℝ
    intro x
    refine tendsto_nhds_unique ((hw.map (mask hD.measurableSet)) x) ?_
    refine Tendsto.congr' ?_ (hw x)
    exact hs.mono fun _ h => by dsimp; rw [(mask_iff hD.measurableSet _).mpr h]
  refine ⟨hf,?_⟩
  have hs' : ∀ᶠ i in l, supported D (g i - f) := by
    filter_upwards [hs] with i hi
    rw [← mask_iff hD.measurableSet,map_sub,(mask_iff _ _).mpr hi,(mask_iff _ _).mpr hf]
  have hw' : Weak (fun i => g i - f) l 0 := by
    intro x
    simp only [inner_sub_left,inner_zero_left]
    simpa using (hw x).sub_const ⟪f,x⟫
  have hb' : ∀ᶠ i in l, ‖g i-f‖ ≤ M+‖f‖ :=
    hb.mono fun i hi => (norm_sub_le ..).trans (add_le_add_right hi _)
  have he := compact_zero hD ho hs' hw' hb' (hc.center f)
  simpa only [sub_add_cancel,zero_add] using he.add_const f

theorem ahead_sum {v : ι → ℝ} (hv : 0 ≤ v) (f : Space ι) :
    ‖ahead v f - f‖ ≤ ∑ j, ‖(coord j).S (v j) f - f‖ := by
  have hh (s : Finset ι) :
      ‖ahead (∑ j ∈ s, Pi.single j (v j)) f - f‖ ≤ ∑ j ∈ s, ‖(coord j).S (v j) f - f‖ := by
    induction s using Finset.induction_on with
    | empty => simp [ahead_zero]
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj,Finset.sum_insert hj,← ahead_add _ _ _ (axis_nn j (hv j))]
      let A := ahead (Pi.single j (v j))
      have he : (coord j).S (v j) = A := by simp only [A,coord,max_eq_right (show 0 ≤ v j from hv j)]
      rw [he,add_comm ‖A f-f‖]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (A f) _).trans (add_le_add_right ?_ _)
      rw [← map_sub]
      exact (ahead_norm _ _ (axis_nn j (hv j))).trans ih
  have hs : (∑ j, Pi.single j (v j) : ι → ℝ) = v := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro k _ h
      rw [Pi.single_eq_of_ne h.symm]
    · simp
  simpa only [hs] using hh Finset.univ

theorem controlled_of_bounds (h :
    ∀ᶠ i in l, ∀ j, ∃ d, (coord j).Grad (g i) d ∧ ‖d‖ ≤ K) : Controlled g l := by
  intro ε hp
  let c := (Fintype.card ι:ℝ) * |K|
  obtain ⟨δ,hd,hd'⟩ := (((show Tendsto (fun r : ℝ => r*c) (𝓝[>] 0) (𝓝 0) by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))).mul_const c).eventually_lt_const hp).and self_mem_nhdsWithin).exists
  refine ⟨δ,hd',?_⟩
  filter_upwards [h] with i hi v hv
  refine (ahead_sum hv.1 _).trans ?_
  calc
    _ ≤ ∑ _j : ι, δ*|K| := by
      refine Finset.sum_le_sum fun j _ => ?_
      obtain ⟨d,hg,hk⟩ := hi j
      exact ((coord j).bound hg (hv.1 j)).trans (mul_le_mul (hv.2 j)
        (hk.trans (le_abs_self K)) (norm_nonneg _) (le_of_lt hd'))
    _ = δ*c := by simp [c]; ring
    _ ≤ _ := hd.le

end RenewableSelfRevision.Energy
