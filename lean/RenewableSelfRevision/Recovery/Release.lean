import RenewableSelfRevision.Recovery.Actuator
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open RenewableSelfRevision.Commit RenewableSelfRevision.JointLearning

theorem mixed_release {w v a b c : ℝ} (ha : 0 < a) (hc : c ≠ 0) (hw : 0 < w) (hv : 0 < v)
    {G M N : V →L[ℝ] V}
    (hG : ∀ x : V, ⟪G x,x⟫ = w*(a*x false)^2 + v*(b*x false+c*x true)^2)
    (hm : Projector M) (hn : Projector N)
    (hM : ∀ x, (∃ y, M y = x) ↔ ∃ y, G y = x)
    (hN : ∀ x, (∃ y, N y = x) ↔ ∃ y, covariance (w*a^2) 0 y = x) :
    A - M = 0 ∧ A - N = P := by
  have hh (x : V) (hx : G x = 0) : x = 0 := by
    have hg := hG x
    rw [hx,inner_zero_left] at hg
    have hx₀ : a*x false = 0 := by
      by_contra he
      linarith [mul_pos hw (sq_pos_of_ne_zero he),mul_nonneg hv.le (sq_nonneg (b*x false+c*x true))]
    have h₀ := (mul_eq_zero.mp hx₀).resolve_left ha.ne'
    have h₁ : x true = 0 := by
      rw [h₀,mul_zero,mul_zero,zero_add,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at hg
      by_contra he
      exact (mul_pos hv (sq_pos_of_ne_zero (mul_ne_zero hc he))).ne hg
    ext j;cases j <;>simp [h₀,h₁]
  have hi : Function.Injective G.toLinearMap := by
    intro x y he
    exact sub_eq_zero.mp (hh _ (by rw [map_sub];exact sub_eq_zero.mpr he))
  have hs : Function.Surjective G.toLinearMap := LinearMap.injective_iff_surjective.mp hi
  refine turnover ha hc hw hv hm hn (fun x => ?_) hN
  exact iff_of_true ((hM x).mpr (hs x))
    (full_rank (mul_pos hw (sq_pos_of_pos ha)) (mul_pos hv (sq_pos_of_ne_zero hc)) x)

def gram (w v a b c : ℝ) : V →L[ℝ] V :=
  (w*a^2+v*b^2) • Q + (v*c^2) • P +
    (v*b*c) • (LinearMap.toContinuousLinearMap {
      toFun := fun x => pair (x true) (x false)
      map_add' := by intro x y;ext i;cases i <;>simp
      map_smul' := by intro r x;ext i;cases i <;>simp })

theorem gram_exact (w v a b c : ℝ) (x : V) :
    ⟪gram w v a b c x,x⟫ = w*(a*x false)^2 + v*(b*x false+c*x true)^2 := by
  rw [euclid];simp [gram];ring

end RenewableSelfRevision.Recovery
