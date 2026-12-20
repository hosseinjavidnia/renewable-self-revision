import RenewableSelfRevision.Coefficient.Chord
import RenewableSelfRevision.Coefficient.Spill

/-!
# Driver coordinates for projected marks and closing chords
-/

namespace RenewableSelfRevision.Coefficient
open LinearMap
open scoped InnerProductSpace

variable {ι E I F V : Type*} [Fintype I] [Fintype F] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : I ⊕ F → E →L[ℝ] ℝ) (L : (ι → ℝ) →L[ℝ] E) (H : E →L[ℝ] V)

noncomputable def forcedObs := ContinuousLinearMap.pi (fun i : I => R (.inl i))
noncomputable def freeObs := ContinuousLinearMap.pi (fun j : F => R (.inr j))

noncomputable def driverForced := ((forcedObs R).comp L).toLinearMap
noncomputable def driverFree := ((freeObs R).comp L).toLinearMap
noncomputable def driverMark := (H.comp L).toLinearMap

def driverSplit [DecidableEq I] [DecidableEq F] : Prop :=
  IsSupportSplit (driverForced R L) (driverFree R L) (driverMark L H)

noncomputable def residual : Submodule ℝ V :=
  (N₀ (driverForced R L) (driverMark L H))ᗮ

variable [FiniteDimensional ℝ V]

noncomputable def projectedMark : E →L[ℝ] residual R L H :=
  (residual R L H).orthogonalProjection.comp H

theorem projected_chords [DecidableEq I] [DecidableEq F] (h : driverSplit R L H) :
    ∃ C : ℝ, ∀ η ∈ range (driverForced R L), ‖η‖ ≤ 2 → ∀ z : residual R L H,
      ∃ v, forcedObs R (L v) = η ∧ (∀ j, R (.inr j) (L v) < -3) ∧ ‖v‖ ≤ C ∧
        ∀ u, ‖u - projectedMark R L H (L v)‖ ≤ 1 / 2 → ‖z‖ / 2 ≤ ⟪z,u⟫_ℝ := by
  obtain ⟨C,hC⟩ := closing_displacements h 3 2
  refine ⟨C, fun η hη hη' z => ?_⟩
  let e := ‖z‖⁻¹ • z
  have he : ‖e‖ ≤ 2 := by
    by_cases h0 : z = 0
    · simp [e, h0]
    · simp [e, norm_smul, h0]
  have hze : ⟪z, e⟫_ℝ = ‖z‖ := by
    by_cases h0 : z = 0
    · simp [h0]
    · rw [show e = ‖z‖⁻¹ • z from rfl, real_inner_smul_right,
        real_inner_self_eq_norm_sq, sq, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0),
        one_mul]
  obtain ⟨v,hv,hz,hf,hb⟩ := hC η hη hη' e.val e.property he
  have heq : projectedMark R L H (L v) = e := Subtype.ext hz
  refine ⟨v,hv,hf,hb, fun u hu => ?_⟩
  rw [heq] at hu
  have hbound := (abs_real_inner_le_norm z (u-e)).trans
    (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
  rw [inner_sub_right, hze] at hbound
  linarith [(abs_le.mp hbound).1]

end RenewableSelfRevision.Coefficient
