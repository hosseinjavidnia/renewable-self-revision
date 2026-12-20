import RenewableSelfRevision.Energy.Mask

noncomputable section
namespace RenewableSelfRevision.Energy
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical
variable {ι : Type*} [Fintype ι] (v w : ι → ℝ) (f g : Space ι)

def move (v : ι → ℝ) : Space ι →L[ℝ] Space ι :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_add_right volume v)).toContinuousLinearMap

theorem move_ae : ⇑(move v f) =ᵐ[volume] fun x => f (x+v) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume v)

theorem ae_add {P : (ι → ℝ) → Prop} (h : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ x ∂volume, P (x+v) :=
  (measurePreserving_add_right volume v).quasiMeasurePreserving.ae h

theorem move_norm : ‖move v f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f (measurePreserving_add_right volume v)

theorem move_cont : Continuous fun v => move v f := by
  have hh : Continuous (fun v : ι → ℝ => ContinuousMap.addRight v) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.add continuous_fst
  exact (continuous_const (y:=f)).compMeasurePreservingLp hh
    (fun v => measurePreserving_add_right volume v) (by norm_num)

theorem move_zero : move 0 f = f := by
  apply Lp.ext
  simpa only [add_zero] using move_ae 0 f

theorem move_add : move v (move w f) = move (v+w) f := by
  apply Lp.ext
  filter_upwards [move_ae v (move w f),ae_add v (move_ae w f),move_ae (v+w) f] with x hl hr h
  rw [hl,hr,h,add_assoc]

theorem move_inner : ⟪move v f,move v g⟫ = ⟪f,g⟫ :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_add_right volume v)).inner_map_map f g

theorem move_adj : ⟪move v f,g⟫ = ⟪f,move (-v) g⟫ := by
  rw [← move_inner v f (move (-v) g),move_add,add_neg_cancel,move_zero]

def quadrant (ι : Type*) := Ici (0:ι → ℝ)
theorem quadrant_meas : MeasurableSet (quadrant ι) := measurableSet_Ici

def ahead (v : ι → ℝ) : Space ι →L[ℝ] Space ι :=
  (mask quadrant_meas).comp (move v) + mask quadrant_meas.compl

theorem ahead_ae : ⇑(ahead v f) =ᵐ[volume] fun x => if 0 ≤ x then f (x+v) else f x := by
  filter_upwards [Lp.coeFn_add (mask quadrant_meas (move v f)) (mask quadrant_meas.compl f),
    mask_ae quadrant_meas (move v f),mask_ae quadrant_meas.compl f,move_ae v f] with x h hl hr hm
  change (mask quadrant_meas (move v f) + mask quadrant_meas.compl f) x = _
  rw [h,Pi.add_apply,hl,hr]
  by_cases hx : 0 ≤ x <;> simp [hx,hm,quadrant]

theorem ahead_zero : ahead 0 f = f := by
  apply Lp.ext
  filter_upwards [ahead_ae 0 f] with x hx
  simpa using hx

theorem ahead_add (hv : 0 ≤ v) : ahead v (ahead w f) = ahead (v+w) f := by
  apply Lp.ext
  filter_upwards [ahead_ae v (ahead w f),ae_add v (ahead_ae w f),ahead_ae w f,
    ahead_ae (v+w) f] with x hx hy hz hu
  by_cases h : 0 ≤ x
  · rw [hx,if_pos h,hy,if_pos (add_nonneg h hv),hu,if_pos h,add_assoc]
  · rw [hx,if_neg h,hz,if_neg h,hu,if_neg h]

theorem ahead_cut (hv : 0 ≤ v) :
    mask quadrant_meas (move v f) = mask quadrant_meas (move v (mask quadrant_meas f)) := by
  apply Lp.ext
  filter_upwards [mask_ae quadrant_meas (move v f),move_ae v f,
    mask_ae quadrant_meas (move v (mask quadrant_meas f)),move_ae v (mask quadrant_meas f),
    ae_add v (mask_ae quadrant_meas f)] with x hl hl' hr hr' hm
  rw [hl,hr]
  by_cases h : 0 ≤ x
  · simp only [quadrant,indicator_of_mem (mem_Ici.mpr h),hl',hr',hm,
      indicator_of_mem (mem_Ici.mpr (add_nonneg h hv))]
  · simp [quadrant,h]

theorem ahead_norm (hv : 0 ≤ v) : ‖ahead v f‖ ≤ ‖f‖ := by
  have hl := mask_norm quadrant_meas (move v (mask quadrant_meas f))
  rw [move_norm,← ahead_cut v f hv] at hl
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change ‖mask quadrant_meas (move v f) + mask quadrant_meas.compl f‖ ^ 2 ≤ _
  rw [norm_add_sq_real,ortho,mul_zero,add_zero,← split_norm quadrant_meas f]
  exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hl 2) _

theorem ahead_cont : Continuous fun v => ahead v f :=
  ((mask quadrant_meas).continuous.comp (move_cont f)).add continuous_const

end RenewableSelfRevision.Energy
