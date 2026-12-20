import RenewableSelfRevision.Latches.Curvature
noncomputable section
namespace RenewableSelfRevision.Latches
open Filter Set Topology RenewableSelfRevision.Learning
open NormedSpace
open scoped ENNReal Classical

namespace Tank
variable (B : Tank)

theorem readAtMost (i : Fin 4) : ‖B.values i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  rintro (_|⟨l,r,w⟩)
  · simp [values]
  rw [Real.norm_eq_abs]
  have hw : (w.val:ℝ) ≤ B.W := by exact_mod_cast Nat.le_of_lt_succ w.isLt
  have hh : |((w.val:ℝ)+1)/(B.W+2)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity),div_le_one (by positivity)]; linarith
  fin_cases i
  · exact hh
  · norm_num [values]
  · cases l <;> norm_num [values]
  · cases r <;> norm_num [values]

theorem jumpBound (x y : B.State) (f : B.State → ℝ) :
    ‖B.jump x y f‖ ≤ 2*‖f‖ :=
  (norm_sub_le (f y) (f x)).trans (by linarith [norm_le_pi_norm f y,norm_le_pi_norm f x])

def ceiling (r k h d g : ℝ) := 2*(|r|+|k|+(|d|+|h|+|h|)+|g|)

theorem op (r k h d g : ℝ) : ‖B.dynamics r k h d g‖ ≤ ceiling r k h d g := by
  have hc : 0 ≤ ceiling r k h d g := by unfold ceiling; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro f
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc (norm_nonneg _))).mpr
  rintro (_|⟨l,u,w⟩)
  · change ‖(0:ℝ)‖ ≤ _
    rw [norm_zero]; exact mul_nonneg hc (norm_nonneg _)
  let x := some (l,u,w)
  have pay (y : B.State) (a : ℝ) : ‖(a • B.jump x y) f‖ ≤ |a| *(2*‖f‖) := by
    rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (B.jumpBound _ _ _) (abs_nonneg _)
  have cond (y : B.State) (a : ℝ) (P : Prop) [Decidable P] :
      ‖(if P then a • B.jump x y else 0) f‖ ≤ |a| *(2*‖f‖) := by
    split
    · exact pay y a
    simp; positivity
  have hh (a : Bool) : |if a then h else 0| ≤ |h| := by cases a <;> simp
  have hh' : |d+(if l then h else 0)+(if u then h else 0)| ≤ |d|+|h|+|h| :=
    (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
      (add_le_add le_rfl (hh l))) (hh u))
  change ‖B.row r k h d g x f‖ ≤ _
  simp only [x,row,ContinuousLinearMap.add_apply]
  refine (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans
    (add_le_add ((norm_add_le ..).trans (add_le_add (cond _ r _) (cond _ k _)))
      ((pay _ _).trans (mul_le_mul_of_nonneg_right hh' (by positivity))))) (cond _ g _)).trans_eq ?_)
  unfold ceiling; ring

def majorant (r k h d g α β : ℝ) :=
  max 1 (max (ceiling r k h d g) (ceiling α β 0 0 0))

theorem bounded (r k h d g α β : ℝ) :
    fits (B.model r k h d g α β) (majorant r k h d g α β) :=
  ⟨(B.op _ _ _ _ _).trans (le_max_of_le_right (le_max_left _ _)),
   (B.op _ _ _ _ _).trans (le_max_of_le_right (le_max_right _ _)),
    fun i => (B.readAtMost i).trans (le_max_left _ _)⟩

end Tank
end RenewableSelfRevision.Latches
