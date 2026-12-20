import RenewableSelfRevision.Service.Width

/-! No boundary mass, even for dependent or degenerate resources.
Interpolate between ceiling one and ceiling one half in a mixed section. -/
noncomputable section
namespace RenewableSelfRevision.Service
open Markov.Law MeasureTheory Coefficient LogConcave Upper Filter Topology
variable {ι κ E : Type*} [Fintype κ] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  (X : E →L[ℝ] (κ → ℝ)) (L : (ι → ℝ) →L[ℝ] E)
  {T : ℝ} {a : ℝ}

theorem width_concave (ht : 0 ≤ T) :
    ConcaveOn ℝ (Set.Icc (0 : Unit → ℝ) (fun _ => 1/2)) fun y =>
      Real.log (sectionMass (widthUse X) 0 L (widths κ) T y) := by
  refine wiener_log_concave (widthUse X) 0 L ht width_convex width_closed width_down
    (fun _ hv => hv.1) ((width_mem _).mpr ⟨le_rfl,by simp⟩) (convex_Icc ..) ?_
  intro y hy
  have hb : y () < 1 := (hy.2 ()).trans_lt (by norm_num)
  rw [width_mass X L (hy.1 ()) hb]
  exact small_pos X L ht (sub_pos.mpr hb)

theorem strict_lower (ht : 0 ≤ T) (ha : 0 < a) (ha' : a < 1) :
    a * Real.log (fullMass X (dilate (1-1/2) (box κ)) L 0 T) +
      (1-a) * Real.log (fullMass X (box κ) L 0 T) ≤ Real.log (strictMass X L T) := by
  have hp : (0 : Unit → ℝ) ≤ fun _ => 1/2 := fun _ => by norm_num
  have h := (width_concave X L ht).2 (Set.right_mem_Icc.mpr hp)
    (Set.left_mem_Icc.mpr hp) ha.le (sub_nonneg.mpr ha'.le) (by ring)
  have he : dilate 1 (box κ) = box κ := by ext; simp [dilate]
  simp only [smul_zero,add_zero,smul_eq_mul] at h
  have hu : (a • (fun _ : Unit => (1:ℝ)/2)) () = a/2 := by simp; ring
  rw [width_mass X L (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num),
      width_mass X L (by simp : (0:ℝ) ≤ (0 : Unit → ℝ) ()) (by simp),
      width_mass X L (show 0 ≤ (a • (fun _ : Unit => (1:ℝ)/2)) () by rw [hu]; positivity)
        (by rw [hu]; linarith),Pi.zero_apply,sub_zero,he,hu] at h
  have hb : 0 < 1-a/2 := by linarith
  exact h.trans (Real.log_le_log (small_pos X L ht hb)
    (strict_sandwich X L ht hb (by linarith)).1)

theorem strict_eq (ht : 0 ≤ T) : strictMass X L T = fullMass X (box κ) L 0 T := by
  refine le_antisymm (strict_sandwich X L ht (b:=1/2) (by norm_num) (by norm_num)).2 ?_
  let f (a : ℝ) := a * Real.log (fullMass X (dilate (1-1/2) (box κ)) L 0 T) +
      (1-a) * Real.log (fullMass X (box κ) L 0 T)
  have h : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    (show Continuous f by unfold f; fun_prop).continuousWithinAt
  have he : f 0 ≤ Real.log (strictMass X L T) := by
    refine le_of_tendsto h ?_
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))]
      with a ha ha'
    exact strict_lower X L ht ha ha'
  have hb := box_geometry (κ:=κ)
  apply (Real.log_le_log_iff (full_pos X _ L 0 hb.down hb.nn hb.compact.isClosed
    hb.pos hb.box ht) (strict_pos X L ht)).mp
  simpa [f] using he

theorem no_ceiling_mass (ht : 0 ≤ T) :
    (Wiener.window L T).real (strictEvent X T) =
      (Wiener.window L T).real (Wiener.project X T ⁻¹' Wiener.reflectedEvent T (box κ) 0) :=
  (strict_eq X L ht).trans (zero_mass X L box_geometry.compact.isClosed ht)

end RenewableSelfRevision.Service
