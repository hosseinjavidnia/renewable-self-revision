import RenewableSelfRevision.Energy.Move
noncomputable section
namespace RenewableSelfRevision.Energy
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical
variable {ι : Type*} [Fintype ι] (i : ι) {t : ℝ} {f : Space ι}

omit [Fintype ι] in
theorem axis_nn (ht : 0 ≤ t) : (0:ι → ℝ) ≤ Pi.single i t := by
  intro j
  by_cases h : j = i
  · subst j; simpa using ht
  · simp [Pi.single_eq_of_ne h]

omit [Fintype ι] in
theorem axis_sub (ht : 0 ≤ t) (x : ι → ℝ) :
    0 ≤ x - Pi.single i t ↔ 0 ≤ x ∧ t ≤ x i := by
  rw [sub_nonneg]
  constructor
  · intro h
    exact ⟨(axis_nn i ht).trans h,by simpa using h i⟩
  · rintro ⟨h,hh⟩ j
    by_cases hj : j = i
    · subst j; simpa using hh
    · rw [Pi.single_eq_of_ne hj]
      exact h j

omit [Fintype ι] in
theorem single_cont : Continuous fun t : ℝ => (Pi.single i t : ι → ℝ) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · subst j; simpa using (continuous_id : Continuous (fun t : ℝ => t))
  · simp only [Pi.single_eq_of_ne h]
    exact continuous_const

def coord : Orbit (Space ι) where
  S t := ahead (Pi.single i (max 0 t))
  zero f := by simp [ahead_zero]
  add s t hs ht f := by
    rw [max_eq_right hs,max_eq_right ht,max_eq_right (add_nonneg hs ht),
      ahead_add _ _ _ (axis_nn i hs),Pi.single_add]
  contract _ f := ahead_norm _ f (axis_nn i (le_max_left ..))
  cont f := (ahead_cont f).comp ((single_cont i).comp (continuous_const.max continuous_id))

theorem coord_ae (ht : 0 ≤ t) (f : Space ι) :
    ⇑((coord i).S t f) =ᵐ[volume] fun x => if 0 ≤ x then f (x+Pi.single i t) else f x := by
  simp only [coord,max_eq_right ht]
  exact ahead_ae _ _

theorem coord_mask (ht : 0 ≤ t) (hf : supported (quadrant ι) f) :
    (coord i).S t f = mask quadrant_meas (move (Pi.single i t) f) := by
  apply Lp.ext
  filter_upwards [coord_ae i ht f,hf,mask_ae quadrant_meas (move (Pi.single i t) f),
    move_ae (Pi.single i t) f] with x h hh h' he
  rw [h,h']
  by_cases hx : 0 ≤ x
  · rw [if_pos hx,indicator_of_mem (show x ∈ quadrant ι from hx),he]
  · rw [if_neg hx,hh hx,indicator_of_notMem (show x ∉ quadrant ι from hx)]

def wall (i : ι) (t : ℝ) := {x : ι → ℝ | x i < t}
omit [Fintype ι] in
theorem wall_meas (i : ι) (t : ℝ) : MeasurableSet (wall i t) :=
  measurableSet_lt (measurable_pi_apply i) measurable_const

theorem shift_back (ht : 0 ≤ t) (hf : supported (quadrant ι) f) :
    move (-(Pi.single i t)) ((coord i).S t f) = mask (wall_meas i t).compl f := by
  rw [coord_mask i ht hf]
  let a := (Pi.single i t : ι → ℝ)
  apply Lp.ext
  filter_upwards [move_ae (-a) (mask quadrant_meas (move a f)),
    ae_add (-a) (mask_ae quadrant_meas (move a f)),ae_add (-a) (move_ae a f),
    mask_ae (wall_meas i t).compl f,hf] with x hl hr h h' hf'
  rw [hl,hr,h']
  by_cases hx : 0 ≤ x ∧ t ≤ x i
  · have hh : x + -a ∈ quadrant ι := (axis_sub i ht x).mpr hx
    rw [indicator_of_mem hh,h,neg_add_cancel_right,
      indicator_of_mem (show x ∈ (wall i t)ᶜ from not_lt.mpr hx.2)]
  · have hh : x + -a ∉ quadrant ι := mt (axis_sub i ht x).mp hx
    rw [indicator_of_notMem hh]
    by_cases hx' : x i < t
    · exact (indicator_of_notMem (show x ∉ (wall i t)ᶜ from not_not.mpr hx') _).symm
    rw [indicator_of_mem (show x ∈ (wall i t)ᶜ from hx')]
    exact (hf' fun hn => hx ⟨hn,le_of_not_gt hx'⟩).symm

theorem strip_wall (ht : 0 < t) (hf : supported (quadrant ι) f) :
    (coord i).strip t f = ‖mask (wall_meas i t) f‖^2/t := by
  have he := congrArg norm (shift_back i ht.le hf)
  rw [move_norm] at he
  rw [Orbit.strip,he,← split_norm (wall_meas i t) f,add_sub_cancel_right]

theorem mask_sq {G : Set (ι → ℝ)} (hG : MeasurableSet G) (f : Space ι) :
    ‖mask hG f‖^2 = ∫ x in G, (f x)^2 := by
  rw [norm_sq,← integral_indicator hG]
  refine integral_congr_ae ?_
  filter_upwards [mask_ae hG f] with x hx
  by_cases h : x ∈ G <;> simp [hx,h]

theorem strip_limit (hf : supported (quadrant ι) f) {g : Space ι}
    (hg : (coord i).Grad f g) :
    Tendsto (fun h => (∫ x in wall i h, (f x)^2)/h)
      (𝓝[>] (0:ℝ)) (𝓝 (Orbit.face f g)) := by
  refine Tendsto.congr' ?_ ((coord i).face_limit hg)
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [strip_wall i hh hf,mask_sq]

end RenewableSelfRevision.Energy
