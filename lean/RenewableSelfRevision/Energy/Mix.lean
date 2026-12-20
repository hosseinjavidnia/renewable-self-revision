import RenewableSelfRevision.Energy.Blend
noncomputable section
namespace RenewableSelfRevision.Energy
open Set Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace Classical
variable {ι : Type*} [Fintype ι] {G : Set (ι → ℝ)}
  {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (f g : Trial G) (i : ι)

theorem blend_slope (ht : 0 < t) :
    ‖(coord i).slope t (blend ha hb f.amp g.amp)‖^2 ≤
      a*‖f.diff i‖^2 + b*‖g.diff i‖^2 := by
  refine le_trans (b:=a*‖(coord i).slope t f.amp‖^2 + b*‖(coord i).slope t g.amp‖^2) ?_ ?_
  · simp only [Orbit.slope,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply,norm_smul,mul_pow,coord,max_eq_right ht.le]
    refine le_trans (mul_le_mul_of_nonneg_left
      (blend_ahead ha hb f.amp g.amp (Pi.single i t)) (sq_nonneg ‖t⁻¹‖)) ?_
    exact le_of_eq (by ring)
  · exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((coord i).slope_bound (f.deriv i) ht) _) ha)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((coord i).slope_bound (g.deriv i) ht) _) hb)

theorem blend_diff :
    ∃ d, (coord i).Grad (blend ha hb f.amp g.amp) d ∧
      ‖d‖^2 ≤ a*‖f.diff i‖^2 + b*‖g.diff i‖^2 := by
  let M := a*‖f.diff i‖^2 + b*‖g.diff i‖^2
  have hm : 0 ≤ M := by unfold M; positivity
  obtain ⟨d,h,h'⟩ := (coord i).exists_grad
    (x:=blend ha hb f.amp g.amp) (M:=√M) (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact le_sqrt_of_sq_le (blend_slope ha hb f g i ht))
  exact ⟨d,h,(pow_le_pow_left₀ (norm_nonneg d) h' 2).trans_eq (sq_sqrt hm)⟩

include ha hb in
theorem mix (ho : G ⊆ quadrant ι) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (he : a+b=1) :
    ∃ h : Trial G, surface h = a • surface f+b • surface g ∧
      cost v h ≤ a*cost v f+b*cost v g := by
  let k := blend ha hb f.amp g.amp
  choose d hd hl using blend_diff ha hb f g
  have h1 : ‖k‖ = 1 := by
    have hh : ‖k‖^2 = 1 := by
      unfold k
      rw [blend_norm,f.unit,g.unit,one_pow,mul_one,mul_one,he]
    nlinarith [norm_nonneg k]
  let h : Trial G := ⟨k,d,blend_supported ha hb _ _ f.support g.support,h1,blend_nn ..,hd⟩
  refine ⟨h,?_,?_⟩
  · funext j
    have hw := (coord j).face_limit (h.deriv j)
    have hw' := (((coord j).face_limit (f.deriv j)).const_mul a).add
      (((coord j).face_limit (g.deriv j)).const_mul b)
    refine tendsto_nhds_unique hw (Tendsto.congr' ?_ hw')
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [strip_wall j ht (h.support.mono ho),strip_wall j ht (f.support.mono ho),
      strip_wall j ht (g.support.mono ho)]
    change _ = ‖mask _ (blend ha hb f.amp g.amp)‖^2 / _
    rw [blend_wall]
    ring
  · unfold cost energy
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    exact (mul_le_mul_of_nonneg_left (hl j) (half_pos (hv j)).le).trans_eq (by ring)

end RenewableSelfRevision.Energy
