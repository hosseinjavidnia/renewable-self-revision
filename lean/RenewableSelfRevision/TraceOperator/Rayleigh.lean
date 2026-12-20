import RenewableSelfRevision.TraceOperator.Basic

noncomputable section
namespace RenewableSelfRevision.TraceOperator
open RenewableSelfRevision.Energy RenewableSelfRevision.TraceWalk Set MeasureTheory Filter
open scoped RealInnerProductSpace Classical

variable {ι : Type*} [Fintype ι] (v m : ι → ℝ) {G : Set (ι → ℝ)}
  (hG : MeasurableSet G) (B : ℝ)

theorem supported_subset {f : Space ι} {D : Set (ι → ℝ)}
    (h : G ⊆ D) (hf : supported G f) : supported D f := by
  filter_upwards [hf] with x hx
  exact fun h' => hx (fun hx' => h' (h hx'))

theorem coord_inner (i : ι) {t : ℝ} (ht : 0 ≤ t) {f : Space ι}
    (hf : supported (quadrant ι) f) :
    ⟪(coord i).S t f,f⟫ = ⟪move (Pi.single i t) f,f⟫ := by
  rw [coord_mask i ht hf,symmetric_mask,(mask_iff _ _).mpr hf]

theorem negative_inner (a : ι → ℝ) (f : Space ι) :
    ⟪move (-a) f,f⟫ = ⟪move a f,f⟫ := by
  rw [move_adj,neg_neg,real_inner_comm]

theorem slope_sq (i : ι) {t : ℝ} (ht : 0 < t) {f : Space ι}
    (hf : supported (quadrant ι) f) :
    ‖(coord i).slope t f‖^2 =
      (t⁻¹)^2*(‖(coord i).S t f‖^2 - 2*⟪move (Pi.single i t) f,f⟫ + ‖f‖^2) := by
  change ‖t⁻¹ • ((coord i).S t f - f)‖^2 = _
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,norm_sub_sq_real,coord_inner i ht.le hf]

theorem pair_energy {B : ℝ} (hB : 0 < B) (i : ι) {f : Space ι}
    (hf : supported (quadrant ι) f) :
    B^2 * (2*‖f‖^2 - ⟪reflectedPair v m B i f,f⟫) =
      ‖(coord i).slope B⁻¹ f‖^2 +
      B*(1-Real.exp (-(m i/v i)*B⁻¹)) * (coord i).strip B⁻¹ f := by
  have hi := inv_pos.mpr hB
  have hh : ‖mask (wall_meas i B⁻¹) f‖^2 = ‖f‖^2 - ‖(coord i).S B⁻¹ f‖^2 := by
    have hu := strip_wall i hi hf
    rw [Orbit.strip] at hu
    field_simp at hu
    simpa only [one_div] using hu.symm
  rw [pair_apply,inner_add_left,inner_add_left,negative_inner,real_inner_smul_left,
    mask_self,hh,slope_sq i hi hf,inv_inv,Orbit.strip,div_inv_eq_mul]
  ring

theorem rayleigh {B : ℝ} (hB : 0 < B) (hv : ∀ i, 0 < v i)
    (hQ : G ⊆ quadrant ι) {f : Space ι} (hf : supported G f) :
    clock v * B^2 * (‖f‖^2-⟪step v m hG B f,f⟫) =
      ∑ i, v i/2 * (‖(coord i).slope B⁻¹ f‖^2 +
        B * (1-Real.exp (-(m i/v i)*B⁻¹)) * (coord i).strip B⁻¹ f) := by
  have hm := (mask_iff hG f).mpr hf
  have hc := clock_pos v hv
  have hff := supported_subset hQ hf
  rw [step_apply,hm,symmetric_mask,hm,raw_apply,inner_add_left,sum_inner,
    real_inner_smul_left,real_inner_self_eq_norm_sq]
  simp only [real_inner_smul_left,← pair_energy v m hB _ hff]
  rw [sub_add_eq_sub_sub,show ‖f‖^2 - (1 - (∑ i, v i)/clock v)*‖f‖^2 =
      ((∑ i, v i)/clock v)*‖f‖^2 by ring,Finset.sum_div,Finset.sum_mul,← Finset.sum_sub_distrib,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

end RenewableSelfRevision.TraceOperator


